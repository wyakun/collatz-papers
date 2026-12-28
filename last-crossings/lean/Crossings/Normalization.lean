module
public import Crossings.ClosedSets

/-! Agreement between the cofinal integer caps in the code and the
logarithmic-height normalization of the paper. -/
@[expose] public section
noncomputable section
namespace Crossings
open Filter Set Real
open scoped Topology
variable {l : ℕ} {U : Filter ℕ}

def ratHeight (r : ℚ) := log (ratSize r : ℝ)

theorem cap_equiv (lp : 0 < l) {n k : ℕ} (h : k ≤ n) (r : ℚ) :
    ratSize r < cap k n ↔ ratHeight r / duration l n <
      log 2 / ((l:ℝ) * 4^k) := by
  have hp : 0 < (ratSize r : ℝ) := by
    exact_mod_cast (r.den_pos.trans_le (le_max_right r.num.natAbs r.den))
  have hp' : 0 < (cap k n : ℝ) := by unfold cap; positivity
  rw [← Nat.cast_lt (α := ℝ), ← log_lt_log_iff hp hp']
  unfold cap ratHeight duration
  push_cast
  rw [log_pow]
  push_cast
  have eq : (4:ℝ)^n = 4^(n-k)*4^k := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [eq]
  have hl : (0:ℝ) < l := by exact_mod_cast lp
  field_simp

theorem tiny_iff_height (lp : 0 < l) (inf : U ≤ atTop) (r : ℕ → ℚ) :
    Tiny U r ↔ Tendsto (fun n => ratHeight (r n) / duration l n) U (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  have log2 : 0 < log 2 := log_pos (by norm_num)
  have norm (n : ℕ) : dist (ratHeight (r n) / (duration l n:ℝ)) 0 =
      ratHeight (r n) / (duration l n:ℝ) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    exact div_nonneg (log_natCast_nonneg _) (by positivity)
  have hl : (0:ℝ) < l := by exact_mod_cast lp
  constructor
  · intro t ε he
    obtain ⟨k,hk⟩ := ((duration_large lp).eventually (eventually_gt_atTop (log 2 / ε))).exists
    unfold duration at hk
    push_cast at hk
    have ht : log 2 / ((l:ℝ) * 4^k) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ he] at hk
      linarith
    filter_upwards [t k,(eventually_ge_atTop k).filter_mono inf] with n hn gn
    rw [norm]
    exact ((cap_equiv lp gn _).mp hn).trans ht
  · intro h k
    filter_upwards [h (log 2/((l:ℝ)*4^k)) (by positivity),
      (eventually_ge_atTop k).filter_mono inf] with n hn gn
    rw [norm] at hn
    exact (cap_equiv lp gn _).mpr hn

/-- On any particular infinite sequence of windows the affine input and
output use the same deviation at time zero. This order of quantifiers is
needed in the definition of a discarded interval. -/
theorem shadow_iff_height (lp : 0 < l) (inf : U ≤ atTop)
    (x i j : ℕ → ℕ) :
    ObservedShadow x U i j ↔ ∃ u : ℕ → ℚ,
      Tendsto (fun n => ratHeight (along (x n) (u n) (i n)) / duration l n) U (𝓝 0) ∧
      Tendsto (fun n => ratHeight (along (x n) (u n) (j n)) / duration l n) U (𝓝 0) := by
  unfold ObservedShadow
  simp only [tiny_iff_height lp inf]

/-- A closed set in the relative topology on (0,1) comes from a closed
subset of the real line. This restatement also removes the abbreviation
Profile and uses exactly the slope inequalities of Theorem 6.4. -/
theorem prescription_relative (l m : ℕ) (lp : 0 < l)
    (h : 1/gamma < (m:ℝ)/l) (upper : (m:ℝ)/l < 1)
    {F : Set ℝ} (rel : ∃ Z : Set ℝ, IsClosed Z ∧ F = Z ∩ Ioo 0 1) :
    ∃ x : ℕ → ℕ, (∀ n, 2^(l*4^n) ≤ x n ∧ x n < 2^(l*4^n + 1)) ∧
      (∀ n j, j < 4^n → ones (word l (step^[l*j] (x n))) = m) ∧
      (∀ n i, i ≤ l*4^n → |bits (step^[i] (x n)) -
        ((l:ℝ)*4^n+(gamma*m/l-1)*i)| ≤ 2*l+2) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Tendsto (fun n => (lastDate x l m t n:ℝ)/((l:ℝ)*4^n))
        atTop (𝓝 t)) ∧
      ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        GoodTimes x l m U = F ∧ level l m '' GoodTimes x l m U = level l m '' F := by
  obtain ⟨Z,closed,rfl⟩ := rel
  have hl : 0 < (l:ℝ) := by exact_mod_cast lp
  have g : 0 < gamma := zero_lt_one.trans gamma_range.1
  rw [div_lt_div_iff₀ g hl] at h
  rw [div_lt_iff₀ hl, one_mul] at upper
  have lt : m < l := by exact_mod_cast upper
  obtain ⟨x,s,b,p,q,r⟩ := last_crossings_prescribed lt (by linarith) closed
  refine ⟨x,s,b,?_,?_,r⟩
  · intro n i hi
    simpa only [duration,velocity,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using p n i hi
  · intro t ht
    simpa only [duration,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (q t ht).2
end Crossings
