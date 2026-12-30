import Energy.Entropy.Charge
import Energy.Adic.Series
import Energy.Gaps
import Energy.Increment.Weight
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Formulate the density hypothesis by its values on every ternary
cylinder, and prove the finite L1 Cauchy criterion used below. -/

namespace Energy.Entropy
open Adic MeasureTheory Real Finset Filter Topology
noncomputable section

def HasDensity (θ : ℝ) : Prop :=
  ∃ f : ℤ_[3] → ℝ, Integrable f haar ∧
    ∀ n v, (∫ x in Adic.cylinder n v, f x ∂haar) = row θ n v / 3^n

lemma cut_sum {f : ℤ_[3] → ℝ} (hf : Integrable f haar) (n : ℕ) :
    (∑ v ∈ range (3^n), ∫ x in Adic.cylinder n v, f x ∂haar) = ∫ x, f x ∂haar := by
  simp_rw [← integral_indicator (cylinder_measurable n _)]
  rw [← integral_finsetSum _ (fun i _ => hf.indicator (cylinder_measurable n i))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hv : value n x < 3^n := ZMod.val_lt _
  dsimp only
  rw [sum_eq_single_of_mem (value n x) (mem_range.mpr hv)]
  · exact Set.indicator_of_mem (show x ∈ Adic.cylinder n (value n x) from
      (Nat.mod_eq_of_lt hv).symm) _
  intro w hw hne
  apply Set.indicator_of_notMem
  change value n x ≠ w%3^n
  rwa [Nat.mod_eq_of_lt (mem_range.mp hw),ne_comm]

lemma cut_read (n v : ℕ) (hv : v < 3^n) (g : Row) :
    (∫ x in Adic.cylinder n v, Adic.read n g x ∂haar) = g v / 3^n := by
  let a (i : ℕ) := if i = v then g i else 0
  have hh : (Adic.cylinder n v).indicator (Adic.read n g) = Adic.read n a := by
    funext x
    simp only [Set.indicator,Adic.cylinder, Set.mem_ofPred_eq,Adic.read,a,Nat.mod_eq_of_lt hv]
  rw [← integral_indicator (cylinder_measurable n v),hh,integral_read,rowMean]
  simp [a,hv]

lemma cut_compare {f : ℤ_[3] → ℝ} (hf : Integrable f haar) {a : Row} (n : ℕ)
    (ha : ∀ v, (∫ x in Adic.cylinder n v, f x ∂haar) = a v / 3^n) (g : Row) :
    (∫ x, |f x - Adic.read n a x| ∂haar) ≤ 2*(∫ x, |f x - Adic.read n g x| ∂haar) := by
  have hi := read_integrable n
  have hh : (∫ x, |Adic.read n a x - Adic.read n g x| ∂haar) ≤
      ∫ x, |f x - Adic.read n g x| ∂haar := by
    change (∫ x, Adic.read n (fun v => |a v-g v|) x ∂haar) ≤ _
    rw [integral_read,rowMean,sum_div,← cut_sum (f := fun x => |f x-Adic.read n g x|)
      (hf.sub (hi g)).abs n]
    apply sum_le_sum
    intro v hv
    have hu := norm_integral_le_integral_norm
      (μ := haar.restrict (Adic.cylinder n v)) (fun x => f x - Adic.read n g x)
    rw [integral_sub hf.integrableOn (hi g).integrableOn,ha,cut_read n v (mem_range.mp hv),
      ← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3^n)] at hu
    simpa only [Real.norm_eq_abs] using hu
  have hj := integral_mono (hf.sub (hi a)).abs
    (((hf.sub (hi g)).abs).add ((hi a).sub (hi g)).abs)
    (show (fun x => |f x-Adic.read n a x|) ≤ fun x =>
      |f x-Adic.read n g x|+|Adic.read n a x-Adic.read n g x| from fun x => by
      dsimp only
      rw [abs_sub_comm (Adic.read n a x) (Adic.read n g x)]
      exact abs_sub_le _ _ _)
  simp only [Pi.add_apply] at hj
  rw [integral_add (hf.sub (hi g)).abs ((hi a).sub (hi g)).abs] at hj
  simp only [Pi.sub_apply] at hj
  linarith only [hh,hj]

lemma approximate {f : ℤ_[3] → ℝ} (hf : Integrable f haar)
    (g : BoundedContinuousFunction ℤ_[3] ℝ) :
    Tendsto (fun n => ∫ x, |f x - Adic.read n (fun v => g v) x| ∂haar)
      atTop (𝓝 (∫ x, |f x - g x| ∂haar)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |f x|+‖g‖)
  · exact fun n => (hf.sub (read_integrable n (fun v => g v))).abs.aestronglyMeasurable
  · exact hf.abs.add (integrable_const _)
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add le_rfl
      (by simpa only [Real.norm_eq_abs,Adic.read] using g.norm_coe_le_norm (value n x)))
  exact Eventually.of_forall fun x =>
    (tendsto_const_nhds.sub ((g.continuous.tendsto x).comp (limit_value x))).abs

theorem regular_of_density {θ : ℝ} (h : HasDensity θ) : Regular θ := by
  obtain ⟨f,hf,h⟩ := h
  intro ε he
  obtain ⟨g,hg,_⟩ := hf.exists_boundedContinuous_integral_sub_le
    (show 0 < ε/8 by positivity)
  simp only [Real.norm_eq_abs] at hg
  have hh : ∀ᶠ n in atTop, (∫ x, |f x-Adic.read n (row θ n) x| ∂haar) ≤ ε/2 := by
    filter_upwards [(approximate hf g).eventually_lt_const
      (show (∫ x, |f x-g x| ∂haar) < ε/4 by linarith)] with n hn
    exact (cut_compare hf n (h n) (fun v => g v)).trans (by linarith only [hn])
  obtain ⟨K,hK⟩ := eventually_atTop.1 hh
  refine ⟨K,fun k hk n hn => ?_⟩
  let a (i : ℕ) := Adic.read i (row θ i)
  have hi (i : ℕ) : Integrable (fun x => |f x-a i x|) haar :=
    (hf.sub (read_integrable _ _)).abs
  have hl (x : ℤ_[3]) :
      Adic.read n (fun v => |row θ k v-row θ n v|) x ≤ |f x-a k x|+|f x-a n x| := by
    rw [Adic.read,read_stable (row_level θ k) hn,abs_sub_comm (f x) (a k x)]
    exact abs_sub_le _ _ _
  have hu := integral_mono (read_integrable n _) ((hi k).add (hi n)) hl
  simp only [Pi.add_apply] at hu
  rw [integral_read,integral_add (hi k) (hi n)] at hu
  exact hu.trans ((add_le_add (hK k hk) (hK n (hk.trans hn))).trans_eq (add_halves _))

/-- Gap e = j+1 has probability θ(1-θ)^j. -/
theorem row_series {θ : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (n v : ℕ) :
    HasSum (fun j : ℕ => 3*(θ*(1-θ)^j)*branch (row θ n) (2^j*v))
      (row θ (n+1) v) := by
  have hs : Step (1-θ) (row θ n) (row θ (n+1)) := by
    rw [row_succ]
    exact send_step (sub_nonneg.mpr hθ.2.le) (sub_lt_self _ hθ.1) (row_level _ _)
  convert step_series (sub_nonneg.mpr hθ.2.le) (sub_lt_self _ hθ.1) (row_nn hθ n)
    (row_level θ (n+1)) hs v using 1
  funext j
  rw [piece]
  ring

theorem half_density : HasDensity (1/2) := by
  refine ⟨Adic.density,Adic.density_integrable verified_mixing,fun n v => ?_⟩
  rw [Adic.density_cylinder verified_mixing,prob,row,
    show 1-1/2 = (1/2:ℝ) by norm_num,Increment.walk_one]

end
end Energy.Entropy
