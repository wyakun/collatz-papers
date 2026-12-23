module

public import Collatz.FixedPrefix.Atoms

/-!
# Local limits at the moving endpoint after a fixed prefix
-/

@[expose] public section

namespace Collatz.FixedPrefix

open Finset Classical Powers Rates SquareProfile SquareProfile.Condition Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

def fromLeft (c : Condition) (n m : ℕ) :=
  match c with
  | high => (1:ℝ)
  | safe => standard.flip.U (start n m)

def fromRight (c : Condition) (t h : ℕ) :=
  match c with
  | high => (1:ℝ)
  | safe => standard.U (finish t h)

def lead (c : Condition) (n m t h : ℕ) :=
  density slope * fromLeft c n m * fromRight c t h

lemma local_cell (c : Condition) (n m h : ℕ) :
    Tendsto (fun t : ℕ => rt (t-n)^power c * tilted c n m t h -
      lead c n m t h) atTop (𝓝 0) := by
  let A := (h:ℝ)+1+|start n m|
  have ha : 0 ≤ A := by unfold A; positivity
  cases c with
  | high =>
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hu := local_limit regular_standard A he
    filter_upwards [(sub_grows n).eventually hu,eventually_ge_atTop n] with t ht hf
    rw [Real.dist_eq,sub_zero,as_atom hf,power,pow_one,lead,fromLeft,fromRight,mul_one,mul_one]
    apply ht _ (fit hf m h)
    apply (abs_sub _ _).trans
    rw [abs_of_pos (finish_pos t h)]
    exact add_le_add (finish_le t h) le_rfl
  | safe =>
    have hu := bridge_rt (a := fun _ : ℕ => start n m) (b := fun j => finish (n+j) h)
      regular_standard ha tendsto_id
      (fun _ => (le_abs_self _).trans (le_add_of_nonneg_left (by positivity)))
      (fun j => (finish_le _ _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (fun j => by
        simpa only [Nat.add_sub_cancel_left,id_eq] using fit (Nat.le_add_right n j) m h)
    apply (hu.comp (sub_grows n)).congr'
    filter_upwards [eventually_ge_atTop n] with t ht
    dsimp only [Function.comp_apply,id_eq]
    rw [Nat.add_sub_of_le ht,as_bridge ht]
    rfl

lemma fromLeft_nonneg (c : Condition) (n m : ℕ) : 0 ≤ fromLeft c n m := by
  cases c
  · exact zero_le_one
  exact U_nonneg regular_standard.flip _

lemma lead_bound (c : Condition) (n m : ℕ) :
    ∃ C : ℝ, ∀ t h, |lead c n m t h| ≤ C * poly h := by
  have hd := density_pos slope_bias
  have hl := fromLeft_nonneg c n m
  obtain ⟨C,hC,hb⟩ := renewal_growth regular_standard
  refine ⟨density slope * fromLeft c n m * (C+1),fun t h => ?_⟩
  have hx : |fromRight c t h| ≤ (C+1)*poly h := by
    cases c with
    | high =>
      rw [fromRight,abs_one]
      exact (poly_one h).trans (le_mul_of_one_le_left (poly_pos _).le (by linarith))
    | safe =>
      rw [fromRight,abs_of_nonneg (U_nonneg regular_standard _)]
      apply (hb h _ ((finish_le t h).trans (by linarith [Nat.cast_nonneg (α := ℝ) h]))).trans
      exact mul_le_mul_of_nonneg_right (by linarith) (poly_pos _).le
  rw [lead,abs_mul,abs_of_nonneg (mul_nonneg hd.le hl),mul_assoc _ (C+1)]
  exact mul_le_mul_of_nonneg_left hx (mul_nonneg hd.le hl)

theorem scaled_cell (c : Condition) (n m h : ℕ) :
    Tendsto (fun t : ℕ => Real.sqrt t ^ power c * tilted c n m t h -
      lead c n m t h) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := lead_bound c n m
  have hr := (normalization.mul (rt_ratio n)).pow (power c)
  rw [one_mul,one_pow] at hr
  have hh := moving_scale hr (local_cell c n m h) (Eventually.of_forall fun t => hC t h)
  apply hh.congr'
  apply Eventually.of_forall
  intro t
  dsimp
  rw [one_mul,div_mul_div_cancel₀ (rt_pos _).ne',div_pow,← mul_assoc,
    div_mul_cancel₀ _ (pow_pos (rt_pos _) _).ne']

end

end Collatz.FixedPrefix
