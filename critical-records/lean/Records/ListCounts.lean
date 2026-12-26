module

public import Records.GapLists
public import Records.Coefficient

/-! Count positive gap lists directly, with arbitrary observations. Identify their total normalized margin. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Gaps
open Rees Matching IntegerWindow Starts Fourier

open Squares.Distances Energy Exchange

variable {n S i X Y : ℕ} {t : ℝ} {A : List ℕ} {P : Bits S → Prop}

/-- A finite set of actual lists of positive gaps. The observation can
be any condition on the input string, including the full digit cell. -/
def lists (n S : ℕ) (t : ℝ) (P : Bits S → Prop) :=
  ((allStarts n S t).filter fun X => P (bits X S)).image (itinerary n)

lemma least_inj (hn : 0 < n) : Set.InjOn (itinerary n) (allStarts n S t) := by
  intro X hx Y hy he
  obtain ⟨_,hr,hs⟩ := (all_iff hn).mp hx
  obtain ⟨hb,hr',_⟩ := (all_iff hn).mp hy
  have h := (same_list (Y := Y) hn hr.1 hs).mp ⟨hr'.1,he.symm⟩
  have hh := first_rep hn hx h.1.symm h.2
  exact hh.symm.trans (Nat.mod_eq_of_lt hb)

/-- The existential quantifier on the right allows every positive odd
realization. No bound on the witnessing start appears there. -/
theorem mem_lists (hn : 0 < n) :
    A ∈ lists n S t P ↔ A.length=n ∧ A.sum=S ∧ (∀ a ∈ A, 0 < a) ∧
      ∃ X, retained n t X ∧ itinerary n X=A ∧ P (bits X S) := by
  constructor
  · rintro h
    obtain ⟨X,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨_,hr,hs⟩ := (all_iff hn).mp hx
    exact ⟨itinerary_length _ _,hs,positive_list hr.1 n,X,hr,rfl,hp⟩
  rintro ⟨_,hs,_,X,hr,rfl,hp⟩
  change time n X = S at hs
  have ho := odd_at hr.1 n
  have hu := (actual_at hn hr.1).mpr hr
  rw [hs] at ho hu
  let Y := X%N (S+1)
  have he : bits Y (S+1)=bits X (S+1) := (bits_iff _ _ _).mpr (Nat.mod_mod _ _)
  rw [final_bit ho] at he
  obtain ⟨hb,ho'⟩ := read_final he
  have ha := retained_at hn (show actual n t (bits Y S) by rwa [hb]) ho'
  exact mem_image.mpr ⟨Y,mem_filter.mpr ⟨(all_iff hn).mpr
    ⟨Nat.mod_lt _ (N_pos _),ha⟩,by rwa [hb]⟩,((same_list hn hr.1 hs).mpr ⟨hb,ho'⟩).2⟩

theorem count_lists (hn : 0 < n) (S : ℕ) (t : ℝ) (P : Bits S → Prop) :
    (lists n S t P).card = multiplicity (fun w => actual n t w ∧ P w) := by
  rw [lists,card_image_of_injOn ((least_inj hn).mono (filter_subset _ _))]
  generalize hQ : (fun w => actual n t w ∧ P w) = Q
  have hh (w) : Q w ↔ actual n t w ∧ P w := by rw [← hQ]
  unfold multiplicity
  refine card_bij (fun X _ => bits X S) ?_ ?_ ?_
  · intro X hx
    obtain ⟨ha,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(hh _).mpr ⟨(actual_bits hn ha).1,hp⟩⟩
  · intro X hx Y hy he
    have hx' := (mem_filter.mp hx).1
    have hy' := (mem_filter.mp hy).1
    have hh := first_rep hn hx' he (actual_bits hn hy').2
    exact hh.symm.trans (Nat.mod_eq_of_lt ((all_iff hn).mp hy').1)
  intro w hw
  obtain ⟨x,hx⟩ := (parity_bijective (S+1)).surjective
    (Fin.append w (fun _ : Fin 1 => true))
  obtain ⟨he,ho⟩ := read_final (X := x.val) hx
  obtain ⟨ha,hp⟩ := (hh _).mp (mem_filter.mp hw).2
  rw [← he] at ha hp
  exact ⟨x.val,mem_filter.mpr ⟨(all_iff hn).mpr ⟨x.isLt,retained_at hn ha ho⟩,hp⟩,he⟩

theorem list_number (hn : 0 < n) (S : ℕ) (t : ℝ) :
    ((lists n S t (fun _ => True)).card:ℝ) = Band.number n S t := by
  simp only [count_lists hn,and_true,Band.number]

lemma margin_same (hn : 0 < n) (hx : X%2=1) (hy : Y%2=1)
    (he : itinerary n X=itinerary n Y) : margin n X=margin n Y := by
  by_cases h : retained n 0 X
  · have h' := (retained_list hn hx hy he).mp h
    exact le_antisymm ((threshold h').mpr ((retained_list hn hx hy he).mp ((threshold h).mp le_rfl)))
      ((threshold h).mpr ((retained_list hn hx hy he).mpr ((threshold h').mp le_rfl)))
  have h' : ¬retained n 0 Y := fun hh => h ((retained_list hn hx hy he).mpr hh)
  simp [Energy.margin,h,h']

def listMargin (A : List ℕ) :=
  if h : ∃ X, X%2=1 ∧ itinerary A.length X=A then margin A.length h.choose else 0

lemma list_margin_eq (hn : 0 < n) (hx : X%2=1) :
    listMargin (itinerary n X) = margin n X := by
  have h : ∃ Y, Y%2=1 ∧ itinerary (itinerary n X).length Y=itinerary n X :=
    ⟨X,hx,by rw [itinerary_length]⟩
  rw [listMargin,dite_eq_left h]
  have he := h.choose_spec
  generalize h.choose = Y at he ⊢
  rw [itinerary_length] at he ⊢
  exact margin_same hn he.1 hx he.2

theorem list_total (hn : 0 < n) (S : ℕ) :
    ∑ A ∈ lists n S 0 (fun _ => True), listMargin A = total n S := by
  simp only [lists,filter_true,Energy.total,Energy.base]
  rw [sum_image (least_inj hn)]
  exact sum_congr rfl fun X h => list_margin_eq hn ((all_iff hn).mp h).2.1.1

end Gaps

end
end Collatz.B2
