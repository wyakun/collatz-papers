module
public import Crossings.Sharp.Word
public import Crossings.Orbit.Power
public import Crossings.Finite.Testing

/-! Weights of the common constant and the moving part of a state.
The factor at the prime outside the test list separates the constant
parts of the three terms from all positive powers. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Geometry Geometry.Window Filter Real Arithmetic External
open scoped Classical Topology

variable {U : Ultrafilter ℕ} {x : ℕ → ℕ} (W : Window U (Finite.size spanN) spanN x)
    {p : Pr} {i : ℕ → ℕ} {t : ℝ}

include W in
/-- The cut between the all-even prefix and the periodic suffix. -/
theorem middle_lim : Lim U (Finite.size spanN) half (1/2) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [W.grow_pos] with n hn
  rw [eq_div_iff hn.ne']
  simp only [spanN, Finite.size, Nat.cast_mul, Nat.cast_ofNat]
  ring

def halfPower (m : ℕ) : W.scale.L := by
  refine ⟨seq U (fun n => (m:ℚ)^half n),(W.scale.mem_L _).mpr ?_⟩
  have r : W.scale.Rate (fun n => (half n:ℝ)) (1/2) := middle_lim W
  apply (r.mul (log m)).bdd.congr
  filter_upwards with n
  rw [heightSeq,ht_pow,ht_nat,mul_comm]

def mainFactor (p : Pr) : W.scale.L := W.power 2 * halfPower W p.val

def moving (p : Pr) (i : ℕ → ℕ) : W.scale.L := mainFactor W p / W.X i

theorem main_val (p : Pr) :
    seq U (fun n => (2:ℚ)^spanN n * (p.val:ℚ)^half n) = (mainFactor W p).val := rfl

theorem main_pure {P : Finset Pr} (h : two ∈ P) (q : p ∈ P) :
    Pure P (mainFactor W p).val := by
  have h1 := pure_pwr U h (fun n => (spanN n:ℤ))
  have h2 := pure_pwr U q (fun n => (half n:ℤ))
  change Pure P (seq U (fun n => (2:ℚ)^spanN n) * seq U (fun n => (p.val:ℚ)^half n))
  simpa [pwr,powRat,two] using h1.mul h2

theorem main_ne (p : Pr) : mainFactor W p ≠ 0 := by
  intro e
  have h := main_pure W (p:=p) (P:={two,p}) (by simp) (by simp)
  exact h.nz (congrArg Subtype.val e)

theorem moving_ne (p : Pr) (i : ℕ → ℕ) : moving W p i ≠ 0 :=
  div_ne_zero (main_ne W p) (W.X_ne i)

theorem moving_pure {P : Finset Pr} (h : corePrimes ⊆ P) (p : Pr) (i : ℕ → ℕ) :
    Pure (insert p P) (moving W p i).val := by
  have h' : corePrimes ⊆ insert p P := h.trans (Finset.subset_insert _ _)
  exact (main_pure W (h' (by simp [corePrimes] : two ∈ corePrimes))
    (Finset.mem_insert_self p P)).div ((W.X_pure i).mono h')

theorem main_weight (p : Pr) (v : Place) :
    W.scale.w v (mainFactor W p) = -(lv v 2 + lv v p.val / 2) := by
  have r : W.scale.Rate (fun n => (half n:ℝ)) (1/2) := middle_lim W
  have a := (W.scale.rate_self.mul (lv v 2)).add (r.mul (lv v p.val))
  apply neg_injective
  rw [neg_neg, show lv v 2 + lv v p.val / 2 =
    lv v 2 * 1 + lv v p.val * (1/2) by ring]
  apply (W.scale.w_spec' v (x:=mainFactor W p) (main_val W p)).unique
  apply a.congr
  have hp := p.property.pos
  filter_upwards with n
  rw [lv_mul _ (by positivity) (by positivity),lv_pow,lv_pow]
  change lv v 2 * (spanN n : ℝ) + lv v p.val * half n = _
  ring

theorem moving_two (hp : p ≠ two) (hi : Within U spanN i)
    (li : Lim U (Finite.size spanN) i t) :
    W.scale.w v2 (moving W p i) = log 2 - t * log 2 := by
  have self : lv v2 2 = -log 2 := by simpa [v2,two] using lv_p_self two
  rw [moving,W.scale.w_div _ (main_ne W _) (W.X_ne _),main_weight,
    W.X_two hi li,self,lv_p_other two p hp.symm]
  ring

theorem moving_prime (hp : p ≠ two) (hp' : p ≠ three)
    (hi : Within U spanN i) :
    0 < W.scale.w (some p) (moving W p i) := by
  have a : lv (some p) 2 = 0 := by simpa [two] using lv_p_other p two hp
  have b : lv (some p) 3 = 0 := by simpa [three] using lv_p_other p three hp'
  have h : W.scale.w (some p) (W.X i) = 0 := by
    apply neg_injective
    rw [neg_zero]
    apply (W.scale.w_spec' _ (x:=W.X i) (W.X_val hi)).unique
    apply (W.scale.rate_const 0).congr
    filter_upwards with n
    rw [Finite.px,lv_div _ (by positivity) (by positivity),lv_pow,lv_pow,a,b]
    ring
  rw [moving,W.scale.w_div _ (main_ne W _) (W.X_ne _),main_weight,h,a,lv_p_self]
  have l := log_pos (show (1:ℝ) < p.val by exact_mod_cast p.property.one_lt)
  linarith

end Crossings.Sharp
