module

public import Collatz.Conditioning.Auxiliary

/-!
# Whiteness is decided before a pair is exposed
-/

@[expose] public section

namespace Collatz.Conditioning

open Finset Rates Powers

noncomputable section

/-- Read successive disjoint pairs. At each step, after the old
prefix a, a decision d a is made before the pair b is exposed. -/
inductive Predictable : {n : ℕ} → (Bits n → ℕ) → (Bits n → ℕ) → Prop where
  | start : Predictable (n := 0) (fun _ => 0) (fun _ => 0)
  | step {n : ℕ} {w t : Bits n → ℕ} (h : Predictable w t) (d : Bits n → Bool)
      {W T : Bits (n+2) → ℕ}
      (hw : ∀ (a : Bits n) (b : Bits 2), W (Fin.append a b) = w a + (d a).toNat)
      (ht : ∀ (a : Bits n) (b : Bits 2), T (Fin.append a b) =
        t a + if count b = 1 then (d a).toNat else 0) : Predictable W T

def tilted (β γ : ℝ) (w t : ℕ) := Real.exp (β*w - 2*γ*t)

def gate (p β γ : ℝ) :=
  Real.exp β * (1-2*p*(1-p)*(1-Real.exp (-2*γ)))

lemma pair_law (p β γ : ℝ) (d : Bool) :
    E p (fun b : Bits 2 => tilted β γ d.toNat (if count b = 1 then d.toNat else 0)) =
      if d then gate p β γ else 1 := by
  cases d
  · simp [tilted]
  rw [ite_eq_left rfl]
  have he : E p (fun b : Bits 2 => tilted β γ true.toNat
      (if count b = 1 then true.toNat else 0)) =
      Real.exp β + (Real.exp β*Real.exp (-2*γ)-Real.exp β)*atom p 2 1 := by
    rw [atom,prob,← E_mul]
    conv_rhs => lhs; rw [← E_const (n := 2) p (Real.exp β)]
    rw [← E_add]
    apply E_congr
    intro b
    by_cases h : count b=1
    · simp [tilted,h,sub_eq_add_neg,Real.exp_add,neg_mul]
    simp [tilted,h]
  rw [he,Bridge.atom_choose,gate]
  norm_num
  ring

lemma tilted_add (β γ : ℝ) (w t u v : ℕ) :
    tilted β γ (w+u) (t+v) = tilted β γ w t * tilted β γ u v := by
  unfold tilted
  rw [Nat.cast_add,Nat.cast_add,← Real.exp_add]
  congr 1
  ring

variable {n : ℕ} {p β γ : ℝ} {w t : Bits n → ℕ}

theorem Predictable.estimate (h : Predictable w t) (hp : Bias p) (hg : gate p β γ ≤ 1) :
    E p (fun a => tilted β γ (w a) (t a)) ≤ 1 := by
  induction h with
  | start => simp [tilted]
  | @step n w t _ d W T hw ht ih =>
    rw [E_append]
    apply le_trans _ ih
    apply E_mono hp
    intro a
    simp_rw [hw,ht,tilted_add]
    rw [E_mul,pair_law]
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    split
    · exact hg
    exact le_rfl

end

end Collatz.Conditioning
