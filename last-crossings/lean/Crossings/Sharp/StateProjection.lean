module
public import Crossings.Arithmetic.Larger

/-! Projection onto the small class of unrestricted prime products.
First separate products outside the bounded field and only then use
the normalized valuation of a bounded product. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Filter Arithmetic External Submodule
open scoped Classical

variable {U : Ultrafilter ℕ} (s : Scale U) {P : Finset Pr} {p : Pr}

/-- The span of the prime products outside the class of 1 modulo the
small field. There is no bound on the exponents. -/
def offClass (P : Finset Pr) : Submodule s.small (Q U) :=
  span s.small {x | Pure P x ∧ x ∉ s.small}

theorem one_not_offClass (input : Schlickewei) (P : Finset Pr) :
    (1 : Q U) ∉ offClass s P := by
  intro h
  obtain ⟨u,hu,he⟩ := mem_span_finite_of_mem_span h
  let v := u.filter (fun x => x ∈ s.L)
  let w := u.filter (fun x => x ∉ s.L)
  have eq : (u : Set (Q U)) = (v : Set (Q U)) ∪ (w : Set (Q U)) := by
    ext x
    simp only [v,w,Finset.mem_coe,Finset.mem_filter,Set.mem_union]
    tauto
  rw [eq,span_union,Submodule.mem_sup] at he
  obtain ⟨a,ha,b,hb,ab⟩ := he
  have bn : b ≠ 0 := by
    intro e
    rw [e,add_zero] at ab
    apply s.small_no_one input (P := P) v _ (ab ▸ ha)
    intro x hx
    obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
    exact ⟨(hu hx).1,hl,(hu hx).2⟩
  have al : a ∈ s.L :=
    span_scalar_closed s.small_le (fun _ h => (Finset.mem_filter.mp h).2) ha
  have bl : b ∈ s.L := by
    rw [show b = 1 - a by rw [← ab,add_sub_cancel_left]]
    exact s.L.sub_mem s.L.one_mem al
  apply s.no_one input (P := P) w
  · intro x hx
    obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
    exact ⟨(hu hx).1,hl⟩
  · have g := smul_mem _ (⟨b⁻¹,s.L.inv_mem bl⟩ : s.L)
      (span_scalar_mono s.small_le hb)
    change b⁻¹ * b ∈ _ at g
    rwa [inv_mul_cancel₀ bn] at g

theorem offClass_mul {x y : Q U} (hx : x ∈ s.small) (hy : y ∈ offClass s P) :
    x * y ∈ offClass s P :=
  (offClass s P).smul_mem (⟨x,hx⟩ : s.small) hy

theorem offClass_zero (input : Schlickewei) {x : Q U}
    (hx : x ∈ s.small) (h : x ∈ offClass s P) : x = 0 := by
  by_contra ne
  have g := offClass_mul s (s.small.inv_mem hx) h
  rw [inv_mul_cancel₀ ne] at g
  exact one_not_offClass s input P g

/-- A positive power of an extra prime cannot be absorbed by a product
on the old list. If the product were small, the old factor would be
bounded, making its valuation at the extra prime zero. -/
theorem positive_offClass (hp : p ∉ P) {a : Q U} (ha : Pure P a)
    {b : s.L} (hb : Pure (insert p P) b.val) (hw : 0 < s.w (some p) b) :
    a * b.val ∈ offClass s (insert p P) := by
  apply subset_span
  refine ⟨(ha.mono (Finset.subset_insert _ _)).mul hb,?_⟩
  intro e
  let x : s.L := ⟨a * b.val,s.small_le e⟩
  have nx : x ≠ 0 := fun h => mul_ne_zero ha.nz hb.nz (congrArg Subtype.val h)
  have nb : b ≠ 0 := fun h => hb.nz (congrArg Subtype.val h)
  have hy : Pure P (x / b).val := by
    change Pure P (a * b.val / b.val)
    rwa [mul_div_cancel_right₀ _ hb.nz]
  have w := (s.pure_su hy).outside (some p) (by simpa only [fin_mem] using hp)
  rw [s.w_div _ nx nb,s.w_small _ (show x ∈ s.K from e),zero_sub,neg_eq_zero] at w
  exact hw.ne' w

end Crossings.Sharp
