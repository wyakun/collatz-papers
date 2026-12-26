module

public import Records.BandScale
public import Records.Deep
public import Records.Local
public import Records.CutGap

/-! A deep minimum forces a local drop with a bounded initial intercept. The time of the new minimum will be charged by a union over deterministic positions. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Tails
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {i j m n L S : ℕ} {B H R : ℝ} {x : Bits S}

lemma monotone_flow {h k : ℝ} (hh : h ≤ k) (x : Bits S) (i : ℕ) :
    flow h x i ≤ flow k x i := by
  induction i with
  | zero => exact hh
  | succ i ih =>
    have := (input_bounds x i).1
    rw [flow,flow]
    gcongr

lemma flow_max (hi : i ≤ S) (h : ∀ j < i, level x i-level x j ≤ R) :
    flow 0 x i ≤ i*exp (log 3*R) := by
  rw [flow_expansion x hi,mul_zero,zero_add,← nsmul_eq_mul,
    ← card_range i,← sum_const,card_range]
  apply sum_le_sum
  intro j hj
  unfold term
  exact (mul_le_of_le_one_left (exp_pos _).le (by linarith [(input_bounds x j).2])).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h j (mem_range.mp hj)) Band.log3.le))

lemma first_low (hr : 0 ≤ R) (hi : i ≤ S) (h : level x i < -R) :
    ∃ j ≤ i, level x j < -R ∧ -R-1 < level x j ∧ flow 0 x j ≤ S := by
  let P (j : ℕ) := level x j < -R
  have hu : ∃ j, P j := ⟨i,h⟩
  let j := Nat.find hu
  have hj : j ≤ i := Nat.find_min' hu h
  have he : level x j < -R := Nat.find_spec hu
  have ht (k : ℕ) (hk : k < j) : -R ≤ level x k := le_of_not_gt (Nat.find_min hu hk)
  refine ⟨j,hj,he,?_,?_⟩
  · cases hj' : j with
    | zero => simp [level]; linarith
    | succ k =>
      have hl := ht k (by omega)
      simp only [level,height,one_mul,ones_succ x (by omega : k < S)] at hl ⊢
      push_cast
      linarith [slope_bias.2,Nat.cast_nonneg (α := ℝ) (x ⟨k,by omega⟩).toNat]
  apply (flow_max (hj.trans hi) (R := 0) (fun k hk => by linarith [ht k hk])).trans
  simpa using (show (j:ℝ) ≤ S by exact_mod_cast hj.trans hi)

def plunge (m : ℕ) (B : ℝ) (i : ℕ) (x : Bits S) :=
  live (1/4) 0 x ∧ flow 0 x i ≤ S ∧
    ∃ j, i ≤ j ∧ j ≤ S ∧ j ≤ i+m ∧ level x j ≤ level x i-B

lemma descent (h : live (1/4) 0 x) (hB : 0 ≤ B)
    (hn : ∀ i ≤ S, ¬plunge m B i x) (L : ℕ) :
    ∀ j ≤ S, j ≤ L*m → -((L:ℝ)*(B+1)) ≤ level x j := by
  induction L with
  | zero =>
    intro j _ hj
    have : j=0 := by omega
    simp [this,level]
  | succ L ih =>
    intro j hj hm
    rw [Nat.succ_mul] at hm
    push_cast
    by_contra! hl
    have he : level x j < -((L:ℝ)*(B+1)) := by linarith
    obtain ⟨i,hi,hh,hf,hg⟩ := first_low (by positivity) hj he
    have hu := hi.trans hj
    have hk : L*m < i := lt_of_not_ge fun hk => hh.not_ge (ih i hu hk)
    exact hn i hu ⟨h,hg,j,hi,hj,by omega,by linarith⟩

lemma large_forces (h : live (1/4) 0 x) (hB : 0 ≤ B) (hL : S ≤ L*m)
    (he : level x S ≤ R)
    (hh : S*exp (log 3*(R+L*(B+1))) < flow 0 x S) :
    ∃ i ≤ S, plunge m B i x := by
  by_contra! hn
  apply hh.not_ge
  apply flow_max le_rfl
  intro j hj
  have := descent h hB hn L j hj.le (hj.le.trans hL)
  linarith

lemma read_plunge {a b d : ℕ} {u : Bits a} {v : Bits b} {w : Bits d}
    (hm : min m (a+b+d-a) ≤ b)
    (h : plunge m B a (Fin.append (Fin.append u v) w)) :
    deep (1/4) (a+b+d:ℕ) B v := by
  obtain ⟨hs,hf,j,hj,hj',ht,he⟩ := h
  have hl : j ≤ a+b := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [level_left _ _ hl,level_left _ _ (Nat.le_add_right a b),
    level_right u v (by omega : k ≤ b),level_left u v le_rfl] at he
  rw [flow_left _ _ (Nat.le_add_right a b),flow_left _ _ le_rfl] at hf
  refine ⟨k,by omega,by linarith,?_⟩
  intro i hi hi'
  have hs' := hs (a+i) (by omega) (by omega)
  rw [flow_left _ _ (by omega : a+i ≤ a+b),flow_right u v (by omega : i ≤ b)] at hs'
  exact hs'.trans (monotone_flow hf v i)

end Tails

end
end Collatz.B2
