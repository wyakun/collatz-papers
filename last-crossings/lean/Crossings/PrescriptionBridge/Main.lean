module
public import Crossings.PrescriptionBridge.Shadow
public import Crossings.PrescriptionBridge.Affine

/-! Theorem 6.4 for the good levels of §4 and the actual height-field relation. -/
@[expose] public section
noncomputable section
namespace Crossings.PrescriptionBridge
open Function Filter Set Geometry MeasureTheory
open scoped Topology

variable {x : ℕ → ℕ} {l m : ℕ} {F Z : Set ℝ} {U : Ultrafilter ℕ}

theorem slope (lp : 0 < l) (h : 1/gamma < (m:ℝ)/l) (upper : (m:ℝ)/l < 1) :
    m < l ∧ (l:ℝ) < gamma*m ∧ 0 < velocity l m := by
  have hl : 0 < (l:ℝ) := by exact_mod_cast lp
  have g : 0 < gamma := zero_lt_one.trans gamma_range.1
  rw [div_lt_div_iff₀ g hl] at h
  rw [div_lt_iff₀ hl,one_mul] at upper
  refine ⟨by exact_mod_cast upper,by linarith,?_⟩
  rw [velocity,sub_pos,lt_div_iff₀ hl]
  linarith

theorem realize (hl : m < l) (rise : (l:ℝ) < gamma*m) (closed : IsClosed Z) :
    ∃ x, Realized x l m Z := by
  obtain ⟨x,hx,_⟩ := integer_prescription (slope_requires_two hl rise) hl closed
  refine ⟨x,fun n => ⟨(hx n).1,(hx n).2.1⟩,fun n j hj => ((hx n).2.2.1 j hj).1,
    fun n j hj => ((hx n).2.2.1 j hj).2.1,?_⟩
  intro n i hi
  simpa only [duration,velocity,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (hx n).2.2.2 i hi

theorem Realized.survives (r : Realized x l m Z) (W : Orbit U l x)
    (hl : m < l) (rise : (l:ℝ) < gamma*m) (hv : 0 < velocity l m) (closed : IsClosed Z) :
    W.G W.Shadow = level l m '' (Z ∩ Ioo 0 1) := by
  let hm := slope_requires_two hl rise
  have lp : 0 < l := by omega
  let P := alphabet hm hl
  have eq : P.Survivors Z U = Z ∩ Ioo 0 1 :=
    Alphabet.survivor_exact (l:=l) rfl lp (block_expansion rise) closed U W.cofinal
  have coord : ∀ {a b : ℝ}, level l m a < level l m b ↔ a < b :=
    fun {_ _} => (levels hv).lt_iff_lt
  have shadow {a b : ℝ} (ha : 0 < a) (ab : a < b) (hb : b < 1) :
      W.Shadow (level l m a) (level l m b) ↔ P.Shadow Z U a b := by
    rw [shadow_iff W lp,date_eq,date_eq]
    exact shadow_at_dates hm hl hv r.profile r.uses W.cofinal ha ab hb
  have band := band_image W r.profile hv
  rw [← eq]
  ext h
  constructor
  · rintro ⟨hh,not_removed,_⟩
    rw [band] at hh
    obtain ⟨t,ht,rfl⟩ := hh
    refine ⟨t,⟨ht,?_⟩,rfl⟩
    rintro ⟨a,b,ha,at',tb,hb,e⟩
    apply not_removed
    refine ⟨level l m a,level l m b,?_,?_,⟨coord.mpr at',coord.mpr tb⟩,
      (shadow ha (at'.trans tb) hb).mpr e⟩
    · rw [band]
      exact mem_image_of_mem _ ⟨ha,at'.trans ht.2⟩
    · rw [band]
      exact mem_image_of_mem _ ⟨ht.1.trans tb,hb⟩
  · rintro ⟨t,⟨ht,s⟩,rfl⟩
    have mem : level l m t ∈ W.band := by rw [band]; exact mem_image_of_mem _ ht
    refine ⟨mem,?_,no_jumps W r.profile hv _ mem⟩
    rintro ⟨c,d,hc,hd,⟨ct,td⟩,sh⟩
    rw [band] at hc hd
    obtain ⟨a,ha,rfl⟩ := hc
    obtain ⟨b,hb,rfl⟩ := hd
    exact s ⟨a,b,ha.1,coord.mp ct,coord.mp td,hb.2,
      (shadow ha.1 (coord.mp (ct.trans td)) hb.2).mp sh⟩

theorem Realized.exact (r : Realized x l m Z) (W : Orbit U l x)
    (hl : m < l) (rise : (l:ℝ) < gamma*m) (hv : 0 < velocity l m) (closed : IsClosed Z) :
    Exact W m (Z ∩ Ioo 0 1) := by
  obtain ⟨start,low,term⟩ := endpoints W r.profile hv
  refine ⟨start,low,term,affine W r.profile,band_image W r.profile hv,
    inverse W r.profile hv,no_jumps W r.profile hv,?_,r.survives W hl rise hv closed⟩
  intro t ht
  rw [date_eq]
  exact (last_bound (by omega) hv r.profile ht).mono fun _ h => h.2.2

theorem relative_closure (rel : ∃ Z : Set ℝ, IsClosed Z ∧ F = Z ∩ Ioo 0 1) :
    closure F ∩ Ioo 0 1 = F := by
  obtain ⟨Z,hZ,rfl⟩ := rel
  exact subset_antisymm (inter_subset_inter (closure_minimal inter_subset_left hZ) Subset.rfl)
    (subset_inter subset_closure inter_subset_right)

/-- A single sequence of positive integer orbits, with the exact schedule
of the closure, works for all nonprincipal ultrafilters on the depths. -/
theorem prescription (l m : ℕ) (lp : 0 < l) (h : 1/gamma < (m:ℝ)/l)
    (upper : (m:ℝ)/l < 1) {F : Set ℝ}
    (rel : ∃ Z : Set ℝ, IsClosed Z ∧ F = Z ∩ Ioo 0 1) :
    ∃ x : ℕ → ℕ, Realized x l m (closure F) ∧
      (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Nonempty (Orbit U l x)) ∧
      ∀ {U : Ultrafilter ℕ} (W : Orbit U l x), Exact W m F := by
  obtain ⟨hl,rise,hv⟩ := slope lp h upper
  obtain ⟨x,r⟩ := realize hl rise (isClosed_closure (s:=F))
  refine ⟨x,r,r.window lp,?_⟩
  intro U W
  simpa only [relative_closure rel] using r.exact W hl rise hv isClosed_closure

/-- Relative closedness is checked in the subspace topology. The term
`Realized` includes every aligned block count and the explicit error 2l+2. -/
theorem theorem_6_4 (l m : ℕ) (lp : 0 < l) (h : 1/gamma < (m:ℝ)/l)
    (upper : (m:ℝ)/l < 1) {F : Set ℝ} (sub : F ⊆ Ioo 0 1)
    (closed : IsClosed ((Subtype.val : Ioo (0:ℝ) 1 → ℝ) ⁻¹' F)) :
    Tendsto (duration l) atTop atTop ∧ (∀ n, l ∣ duration l n) ∧
      ∃ x : ℕ → ℕ, Realized x l m (closure F) ∧
        (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Nonempty (Orbit U l x)) ∧
        ∀ {U : Ultrafilter ℕ} (W : Orbit U l x), Exact W m F := by
  refine ⟨duration_grow lp,fun n => ⟨4^n,rfl⟩,prescription l m lp h upper ?_⟩
  obtain ⟨Z,hZ,eq⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp closed
  have mem {t : ℝ} (ht : t ∈ Ioo 0 1) : t ∈ Z ↔ t ∈ F :=
    Set.ext_iff.mp eq ⟨t,ht⟩
  refine ⟨Z,hZ,?_⟩
  exact Set.ext fun t => ⟨fun ht => ⟨(mem (sub ht)).mpr ht,sub ht⟩,
    fun ht => (mem ht.2).mp ht.1⟩

end Crossings.PrescriptionBridge
