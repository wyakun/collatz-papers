module
public import Crossings.Parameters.Formats
public import Crossings.Finite.Lift

/-! Coefficient fields in the complex ultrapower. -/
@[expose] public section
noncomputable section
namespace Crossings.Parameters
open Filter Set Arithmetic

open scoped Topology
variable {U : Ultrafilter ℕ}


abbrev A (U : Ultrafilter ℕ) := Ultra U ℂ

/-- The rational embedding is coordinatewise. -/
def inc (U : Ultrafilter ℕ) : Q U →+* A U where
  toFun := Germ.map (fun r : ℚ => (r:ℂ))
  map_zero' := (seq_eq (g := fun _ => 0) (f := fun _ => ((0:ℚ):ℂ))).mpr (by simp)
  map_one' := (seq_eq (g := fun _ => 1) (f := fun _ => ((1:ℚ):ℂ))).mpr (by simp)
  map_add' := by
    intro x y
    induction x,y using Germ.inductionOn₂ with
    | _ f g =>
      exact (seq_eq (f := fun n => ((f n + g n:ℚ):ℂ))
        (g := fun n => (f n:ℂ) + (g n:ℂ))).mpr (by simp)
  map_mul' := by
    intro x y
    induction x,y using Germ.inductionOn₂ with
    | _ f g =>
      exact (seq_eq (f := fun n => ((f n * g n:ℚ):ℂ))
        (g := fun n => (f n:ℂ) * (g n:ℂ))).mpr (by simp)

theorem inc_seq (f : ℕ → ℚ) : inc U (seq U f) = seq U (fun n => (f n:ℂ)) := rfl

def tiny (s : Scale U) := s.small.map (inc U)
def wideC (s : Scale U) := s.wideAll.map (inc U)

theorem small_wide (s : Scale U) : tiny s ≤ wideC s := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,Subfield.subset_closure (Or.inl hx),rfl⟩

def powers (U : Ultrafilter ℕ) (p : Pr) : Set (A U) :=
  {z | ∃ a : ℕ → ℤ, inc U (pwr U p a) = z}

theorem power_mem (s : Scale U) {p : Pr} {z : A U} (h : z ∈ powers U p) : z ∈ wideC s := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,Subfield.subset_closure (Or.inr ⟨{p},pure_pwr U (Finset.mem_singleton_self p) a⟩),rfl⟩

theorem wideC_le (s : Scale U) {F : Subfield (A U)} (a : tiny s ≤ F)
    (h : ∀ p, powers U p ⊆ F) : wideC s ≤ F := by
  have le : s.wideAll ≤ F.comap (inc U) := by
    apply Subfield.closure_le.mpr
    rintro x (hx|⟨P,b,rfl⟩)
    · exact a ⟨x,hx,rfl⟩
    · rw [seq_prodRat]
      exact (F.comap (inc U)).prod_mem fun p _ => h p ⟨b p,rfl⟩
  rintro x ⟨z,hz,rfl⟩
  exact le hz

/-- Adjoin a set of actual parameters, with no algebraicity assumption. -/
def enlarge {E : Type*} [Field E] (F : Subfield E) (b : Set E) :=
  Subfield.closure ((F : Set E) ∪ b)

section
variable {E : Type*} [Field E] {F G : Subfield E} {b c : Set E}

theorem base (F : Subfield E) (b : Set E) : F ≤ enlarge F b :=
  fun _ h => Subfield.subset_closure (Or.inl h)

theorem param (F : Subfield E) {x : E} (h : x ∈ b) : x ∈ enlarge F b :=
  Subfield.subset_closure (Or.inr h)

theorem enlarge_le (a : F ≤ G) (h : b ⊆ G) : enlarge F b ≤ G :=
  Subfield.closure_le.mpr (Set.union_subset a h)

theorem enlarge_mono (a : F ≤ G) (h : b ⊆ c) : enlarge F b ≤ enlarge G c :=
  enlarge_le (a.trans (base _ _)) fun _ hx => param _ (h hx)

@[simp] theorem enlarge_empty (F : Subfield E) : enlarge F ∅ = F :=
  le_antisymm (enlarge_le le_rfl (Set.empty_subset _)) (base _ _)
end

/-- An infinitesimal change in the scale produces an element of the
diagonal small field. -/
theorem vanishing (s : Scale U) (z : ℕ → s.L)
    (h : Tendsto (fun m => s.h (z m)) (U : Filter ℕ) (𝓝 0)) :
    seq U (fun m => inc U (z m).val) ∈ LF (tiny s) := by
  let f := fun m n => s.realiz (z m) n
  have hg : seq U (fun m => seq U (fun n => (f m n:ℂ))) = seq U (fun m => inc U (z m).val) := by
    apply congrArg (seq U)
    funext m
    simp only [f,← inc_seq,s.seq_realiz]
  have g (k : ℕ) : ∀ᶠ d in choices U, ∀ᶠ n in (U : Filter ℕ),
      ratHeight (f (d n) n) / s.H n < 1 / (k+1:ℝ) := by
    apply choose_event (r := fun m n => ratHeight (f m n) / s.H n < 1 / (k+1:ℝ))
    filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (k+1:ℝ) by positivity))]
      with m hm
    exact (s.h_spec (z m)).tendsto.eventually (gt_mem_nhds hm)
  rw [mem_LF]
  filter_upwards [eventually_countable_forall.mpr g,
    diag_spec (f := fun m n => (f m n:ℂ)) hg] with d a e
  refine ⟨seq U (fun n => f (d n) n), (s.mem_small _).mpr ?_,e.symm⟩
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [s.pos] with n hn
    exact hr.trans_le (div_nonneg (Arithmetic.ht_nonneg _) hn.le)
  · intro r hr
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hr
    exact (a k).mono fun _ w => w.trans hk

theorem tiny_stable (s : Scale U) : Stable (U := U) (A := A U) (LF (tiny s)) (tiny s : Set (A U)) := by
  intro x h
  have ex : ∀ᶠ n in (U : Filter ℕ), ∃ a : s.K, inc U a.val.val = x n := by
    filter_upwards [h] with n hn
    obtain ⟨a,ha,e⟩ := hn
    exact ⟨⟨⟨a,s.small_le ha⟩,ha⟩,e⟩
  obtain ⟨a,ha⟩ := ev_choose ex
  rw [← (seq_eq (f := fun n => inc U (a n).val.val)).mpr ha]
  apply vanishing s (fun n => (a n).val)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    ((s.mem_K _).mp (a n).property).symm)

theorem power_stable (s : Scale U) (p : Pr) : Stable (U := U) (A := A U) (LF (wideC s)) (powers U p) := by
  intro x hx
  obtain ⟨a,ha⟩ := ev_choose (p := fun n a => inc U (pwr U p a) = x n) hx
  rw [mem_LF]
  have h : seq U (fun m => seq U (fun n => (powRat p (a m n):ℂ))) = seq U x :=
    (seq_eq (f := fun m => inc U (pwr U p (a m)))).mpr ha
  filter_upwards [diag_spec (f := fun m n => (powRat p (a m n):ℂ)) h] with d e
  exact power_mem s (p := p) ⟨fun n => a (d n) n,e.symm⟩

theorem core_stable {F : Subfield (A U)} {T : Set (A U)}
    (h : Stable (U := U) (A := A U) (LF F) T) (sub : T ⊆ F) {b : Set (A U)} :
    Stable (U := U) (A := A U) (LF (enlarge F b) ⊓ extended F) T := by
  intro f hf
  have a := h f hf
  have g : seq U f ∈ component U F := component_mem.mpr (hf.mono fun _ e => sub e)
  exact ⟨LF_mono (base F b) a,ground_le F ⟨a,g⟩⟩

def Tame (F : Subfield (A U)) : Prop :=
  ∀ b : Set (A U), b.Countable → Nonempty (Formats (enlarge F b) (LF (enlarge F b) ⊓ extended F))

theorem tame_of_generators {ι : Type*} [Countable ι] [Nonempty ι] {F : Subfield (A U)}
    (g : ι → Set (A U)) (st : ∀ i, Stable (U := U) (A := A U) (LF F) (g i)) (inF : ∀ i, g i ⊆ F)
    (gen : ∀ G : Subfield (A U), (∀ i, g i ⊆ G) → F ≤ G) : Tame F := by
  intro b hb
  have : Countable b := hb.to_subtype
  let f : ι ⊕ b → Set (A U) := Sum.elim g (fun a => {a.val})
  refine ⟨Formats.generated f ?_ ?_⟩
  · rintro (i|a)
    · exact core_stable (st i) (inF i)
    · exact Stable.of_singleton ⟨LF_const (param F a.property),const_extended _ _⟩
  · apply enlarge_le
    · apply gen
      exact fun i x hx => Subfield.subset_closure (mem_iUnion.mpr ⟨Sum.inl i,hx⟩)
    exact fun x hx => Subfield.subset_closure (mem_iUnion.mpr ⟨Sum.inr ⟨x,hx⟩,rfl⟩)

theorem tiny_tame (s : Scale U) : Tame (tiny s) :=
  tame_of_generators (fun _ : Unit => (tiny s : Set (A U))) (fun _ => tiny_stable s)
    (fun _ => Set.Subset.rfl) (fun _ h => h ())

theorem wide_tame (s : Scale U) : Tame (wideC s) := by
  let g : Option Pr → Set (A U) := fun p => p.elim (tiny s : Set (A U)) (powers U)
  apply tame_of_generators g
  · rintro (_|p)
    · exact fun f h => LF_mono (small_wide s) (tiny_stable s f h)
    · exact power_stable s p
  · rintro (_|p)
    · exact small_wide s
    · exact fun _ h => power_mem s (p := p) h
  · exact fun _ h => wideC_le s (h none) (fun p => h (some p))

end Crossings.Parameters
