module

public import Collatz.Local.Partition
public import Collatz.Local.Integer
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open MeasureTheory Measure TopologicalSpace

scoped instance : MeasurableSpace R := borel R
scoped instance : BorelSpace R := ⟨rfl⟩

variable {n t : ℕ} {x y : R} {F : R → ℝ}

def allParams : PositiveCompacts R := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

/-- Normalized additive Haar measure on the parameter space. -/
def uniform2 : Measure R := addHaarMeasure allParams

instance : IsProbabilityMeasure uniform2 :=
  ⟨addHaarMeasure_self (K₀ := allParams)⟩

instance : uniform2.IsAddHaarMeasure := isAddHaarMeasure_addHaarMeasure _

def cyl (n : ℕ) (x : R) := {y | Agree n y x}

lemma cyl_meas (n : ℕ) (x : R) : MeasurableSet (cyl n x) :=
  (agree_open _ _).measurableSet

lemma cyl_zero (x : R) : cyl 0 x = Set.univ :=
  Set.eq_univ_of_forall fun _ => agree_zero _ _

lemma cyl_union (n : ℕ) (x : R) : cyl n x = cyl (n+1) x ∪ cyl (n+1) (x+2^n) := by
  ext y
  refine ⟨split_ball,?_⟩
  rintro (h|h)
  · exact Agree.mono h (Nat.le_succ _)
  exact (Agree.mono h (Nat.le_succ _)).trans (by simpa using agree_add x 1 n)

lemma cyl_disjoint (n : ℕ) (x : R) : Disjoint (cyl (n+1) x) (cyl (n+1) (x+2^n)) :=
  Set.disjoint_left.mpr fun _ => child_disjoint

theorem cyl_mass (n : ℕ) (x : R) : uniform2.real (cyl n x) = 1/2^n := by
  induction n with
  | zero => simp [cyl_zero]
  | succ n ih =>
    have he : (fun y => y+2^n) ⁻¹' cyl (n+1) (x+2^n) = cyl (n+1) x := by
      ext y
      simp [cyl,Agree]
    have ht : uniform2.real (cyl (n+1) x) = uniform2.real (cyl (n+1) (x+2^n)) := by
      rw [measureReal_def,measureReal_def,← measure_preimage_add_right uniform2 (2^n)
        (cyl (n+1) (x+2^n)),he]
    rw [cyl_union,measureReal_union (cyl_disjoint ..) (cyl_meas ..),← ht] at ih
    rw [pow_succ]
    linear_combination ih / 2

lemma Reads.continuous (h : Reads t F) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_const (y := F x)).congr
  filter_upwards [(agree_open t x).mem_nhds (Agree.refl _ _)] with y hy
  exact (h hy).symm

/-- The finite grids used throughout the estimates are exact Haar integrals. -/
theorem haar_grid (h : Reads t F) (n : ℕ) (x : R) :
    ∫ y in cyl n x, F y ∂uniform2 = avg F t n x := by
  have hi : Integrable F uniform2 :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  suffices ∀ k n x, t ≤ n+k → ∫ y in cyl n x, F y ∂uniform2 = avg F t n x from
    this t n x (by omega)
  intro k
  induction k with
  | zero =>
    intro n x hn
    have hh : ∀ y, Agree n y x → F y = F x := fun _ hy => h (hy.mono (by omega))
    rw [setIntegral_congr_fun (g := fun _ => F x) (cyl_meas n x) (fun y => hh y),
      setIntegral_const,cyl_mass,smul_eq_mul,avg_const hh]
    ring
  | succ k ih =>
    intro n x hn
    rw [cyl_union,setIntegral_union (cyl_disjoint ..) (cyl_meas ..)
      hi.integrableOn hi.integrableOn,ih _ _ (by omega),ih _ _ (by omega),avg_split h n x]

theorem uniform_grid (h : Reads t F) :
    ∫ y, F y ∂uniform2 = avg F t 0 0 := by
  simpa [cyl_zero] using haar_grid h 0 0

/-- Conditional uniformity of the polynomial image at every finite precision. -/
theorem Zoom.haar {f : R[X]} {m : ℕ} (hz : Zoom f.eval x n m) (h : Reads t F) :
    (∫ y in cyl n x, (F ∘ f.eval) y ∂uniform2) / uniform2.real (cyl n x) =
      (∫ y in cyl m (f.eval x), F y ∂uniform2) / uniform2.real (cyl m (f.eval x)) := by
  have hc : Reads t (F ∘ f.eval) := fun _ _ hy => h (hy.eval f)
  rw [haar_grid hc,haar_grid h,hz.avg_eq h,cyl_mass,cyl_mass]
  field_simp

theorem point_null (x : R) : uniform2 {x} = 0 := by
  apply (measureReal_eq_zero_iff (by finiteness : uniform2 {x} ≠ ⊤)).mp
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine le_antisymm (ge_of_tendsto' h fun n => ?_) (by positivity)
  rw [div_pow,one_pow,← cyl_mass n x]
  exact measureReal_mono (Set.singleton_subset_iff.mpr (Agree.refl _ _))

theorem critical_null {f : R[X]} (hf : 0 < f.natDegree) : uniform2 (Critical f) = 0 := by
  have : NullSingletonClass uniform2 := ⟨point_null⟩
  exact (critical_finite hf).measure_zero _

theorem polynomial_haar (f : R[X]) (t : ℕ) (G : Bits t → ℝ) :
    (∑ m ∈ block t, G (word (f.eval (m:R)) t)) / 2^t =
      ∫ y, G (word (f.eval y) t) ∂uniform2 := by
  have h : Reads t (fun y => G (word (f.eval y) t)) :=
    fun _ _ he => congrArg _ (word_iff.mpr (he.eval f))
  exact (block_avg h).trans (uniform_grid h).symm

theorem Starts.haar {p : ℤ[X]} (h : Starts p) : ∀ᶠ t in atTop, ∀ c,
    actual p c t = ∫ x, obs c t ((lift2 p).eval x) ∂uniform2 := by
  filter_upwards [h.transfer] with t ht c
  exact (ht c).trans (uniform_grid (reads_poly _ _ _)).symm

theorem valuation_shell (a : R) (k : ℕ) :
    {x : R | x ≠ a ∧ (x-a).valuation = k} = cyl (k+1) (a+2^k) := by
  ext x
  constructor
  · rintro ⟨h,he⟩
    apply (split_ball ((agree_valuation h).mpr he.ge)).resolve_left
    exact fun ha => by have := (agree_valuation h).mp ha; omega
  intro hx
  have hne : x ≠ a := fun h => child_disjoint (by rw [h]) hx
  have hm : Agree k x a := ((Agree.mono hx (Nat.le_succ k))).trans
    (by simpa using agree_add a 1 k)
  refine ⟨hne, le_antisymm ?_ ((agree_valuation hne).mp hm)⟩
  exact Nat.lt_succ_iff.mp (lt_of_not_ge (fun he =>
    child_disjoint ((agree_valuation hne).mpr he) hx))

theorem valuation_mass (a : R) (k : ℕ) :
    uniform2.real {x : R | x ≠ a ∧ (x-a).valuation = k} = 1/2^(k+1) := by
  rw [valuation_shell,cyl_mass]

theorem Iso.surjective {g : R → R} (h : Iso g) : Function.Surjective g := by
  intro z
  let S : ℕ → Set R := fun t => {y | Agree t (g y) z}
  have hc (t) : IsClosed (S t) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    exact mem_of_superset ((agree_open t x).mem_nhds (Agree.refl _ _))
      fun y hy hh => hx (((h y x t).mpr hy).symm.trans hh)
  have hne (t) : (S t).Nonempty := by
    obtain ⟨p,hp⟩ := h.perm t
    obtain ⟨i,hi⟩ := p.surjective ⟨z.appr t,appr_lt _ _⟩
    have he := hp i
    rw [hi] at he
    exact ⟨i.val,he.trans (agree_appr z t).symm⟩
  have hd (t) : S (t+1) ⊆ S t := fun _ hy => Agree.mono hy (Nat.le_succ _)
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hne (hc 0).isCompact hc
  exact ⟨y, ext_of_toZModPow.mp (Set.mem_iInter.mp hy)⟩

theorem Zoom.image {g : R → R} {m : ℕ} (h : Zoom g x n m) :
    g '' cyl n x = cyl m (g x) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact h.maps hz
  intro hy
  obtain ⟨u,hu,hg⟩ := h
  obtain ⟨v,rfl⟩ := Agree.offset hy
  obtain ⟨w,rfl⟩ := hu.surjective v
  exact ⟨x+2^n*w,agree_add _ _ _,hg w⟩

end

end Collatz.Local
