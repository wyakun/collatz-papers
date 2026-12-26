module

public import Records.Charges

/-! Moving the base of a clipped family of cuts past a fixed gap. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {α K w : ℝ} {n S l d j r D : ℕ} {cs : List Cut}

lemma Windows.before_from (hα : 0 < α) (hn : 0 < n) (h : Windows α K n S cs)
    (hl : ∀ i ∈ cs, (l:ℝ)+α*n ≤ (min i.b S : ℕ)) :
    l ≤ finish l S cs ∧ Spaced (α) K n l (finish l S cs-l) cs := by
  have hp : 0 < α*n := by positivity
  induction cs with
  | nil => exact ⟨le_rfl,.nil _⟩
  | cons i cs ih =>
    obtain ⟨hi,hw⟩ := h
    obtain ⟨_,hb,hh,hp₁,hp₂⟩ := hi i (by simp)
    obtain ⟨he,ht⟩ := List.pairwise_cons.mp hw
    have hr : Windows α K n S cs := ⟨fun j hj => hi j (List.mem_cons_of_mem i hj),ht⟩
    obtain ⟨hm,hs⟩ := ih hr (fun j hj => hl j (List.mem_cons_of_mem i hj))
    have gap : ((finish l S cs):ℝ) + α*n ≤ (min i.b S : ℕ) := by
      cases cs with
      | nil => exact hl i (by simp)
      | cons j js =>
        rw [finish]
        exact he j (by simp)
    have hm' : finish l S cs ≤ min i.b S := by
      exact_mod_cast (show ((finish l S cs):ℝ) ≤ (min i.b S : ℕ) by linarith only [gap,hp])
    have old : ∀ j ∈ cs, j.b ≤ l+(finish l S cs-l) := by
      intro j hj
      rw [Nat.add_sub_of_le hm]
      have hl' : min j.b S < min i.b S := by
        exact_mod_cast (show ((min j.b S : ℕ):ℝ) < (min i.b S : ℕ) by linarith only [he j hj,hp])
      have hsmall : j.b ≤ S := by omega
      cases cs with
      | nil => simp at hj
      | cons k ks =>
        rw [finish]
        rcases List.mem_cons.mp hj with rfl|hj
        · omega
        have hk := (List.pairwise_cons.mp ht).1 j hj
        have : min j.b S ≤ min k.b S := by
          exact_mod_cast (show ((min j.b S : ℕ):ℝ) ≤ (min k.b S : ℕ) by linarith only [hk,hp])
        omega
    rw [finish]
    refine ⟨hm.trans hm',?_⟩
    rw [show min i.b S-l=(finish l S cs-l)+(min i.b S-finish l S cs) by omega]
    apply Spaced.step (p := i.b-min i.b S) hs old (by omega) _ hb hh hp₁ hp₂
    rw [Nat.cast_sub hm']
    linarith only [gap]

theorem Windows.from_gap (hα : 0 < α) (hn : 0 < n) (h : Windows α K n (l+d) cs)
    (hl : ∀ i ∈ cs, (l:ℝ)+α*n ≤ (min i.b (l+d) : ℕ)) :
    Spaced (α) K n l d cs := by
  cases cs with
  | nil => exact .nil _
  | cons i cs =>
    obtain ⟨hm,hs⟩ := Windows.before_from hα hn h hl
    rw [finish] at hm hs
    by_cases hi : i.b ≤ l+d
    · rw [min_eq_left hi] at hs hm
      have ht : ∀ j ∈ i::cs, j.b ≤ l+(i.b-l) := by
        intro j hj
        rw [Nat.add_sub_of_le hm]
        rcases List.mem_cons.mp hj with rfl|hj
        · exact le_rfl
        have he := (List.pairwise_cons.mp h.2).1 j hj
        have hp : 0 < α*n := by positivity
        have : min j.b (l+d) < min i.b (l+d) := by
          exact_mod_cast (show ((min j.b (l+d) : ℕ):ℝ) < (min i.b (l+d) : ℕ) by
            linarith only [he,hp])
        omega
      have h' := Spaced.tail (t := l+d-i.b) hs ht
      rwa [show i.b-l+(l+d-i.b) = d by omega] at h'
    rw [min_eq_right (by omega),Nat.add_sub_cancel_left] at hs
    exact hs


lemma Windows.threshold (hα : 0 < α) (hn : 0 < n) (h : Windows α K n S cs)
    (w : ℝ) : ∃ ts es : List Cut, ts ++ es = cs ∧
      (∀ i ∈ ts, w < (min i.b S : ℕ)) ∧ (∀ i ∈ es, ((min i.b S : ℕ):ℝ) ≤ w) := by
  induction cs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons i cs ih =>
    have ht := List.pairwise_cons.mp h.2
    by_cases hi : w < (min i.b S : ℕ)
    · obtain ⟨ts,es,he,hl,hr⟩ := ih ⟨fun j hj => h.1 j (List.mem_cons_of_mem _ hj),ht.2⟩
      exact ⟨i::ts,es,by simp [he],List.forall_mem_cons.mpr ⟨hi,hl⟩,hr⟩
    refine ⟨[],i::cs,rfl,by simp,List.forall_mem_cons.mpr ⟨le_of_not_gt hi,?_⟩⟩
    intro j hj
    linarith only [ht.1 j hj,hi,mul_pos hα (show (0:ℝ)<n by positivity)]

lemma Windows.clip (hα : 0 < α) (hn : 0 < n) (h : Windows α K n S cs)
    (hc : ∀ i ∈ cs, ((min i.b S : ℕ):ℝ) ≤ j + α*n/2) (hj : j ≤ S) :
    Spaced (α/4) K n 0 j cs := by
  have hp : 0 < α*n := by positivity
  have low (i) (hi : i ∈ cs) :
      ((min i.b S : ℕ):ℝ) ≤ (min i.b j : ℕ) + α*n/2 := by
    by_cases he : i.b ≤ j
    · rw [min_eq_left he,min_eq_left (he.trans hj)]
      linarith only [hp]
    rw [min_eq_right (le_of_not_ge he)]
    exact hc i hi
  have hw : Windows (α/2) K n (0+j) cs := by
    rw [zero_add]
    constructor
    · intro i hi
      exact ⟨by linarith only [(h.1 i hi).1,low i hi],(h.1 i hi).2⟩
    apply List.Pairwise.imp_of_mem _ h.2
    intro i k hi _ hik
    have hh : ((min k.b j : ℕ):ℝ) ≤ (min k.b S : ℕ) := by exact_mod_cast min_le_min_left k.b hj
    linarith only [hh,hik,low i hi]
  rw [show α/4=α/2/2 by ring]
  exact hw.spaced (by positivity) hn (by simp; positivity)

/-- Split at the inserted zero string. The early tests use the entire old
prefix. The new word starts contributing free bits immediately after the
latest clipped early cut or the padding, whichever is later. -/
theorem Windows.split_gap (hα : 0 < α) (hn : 0 < n) (h : Windows α K n S cs)
    (hS : j+(D+r)=S) (hr : (r:ℝ) ≤ α*n/4) :
    ∃ (e d : ℕ) (es ts : List Cut), e+d=D ∧ ts ++ es = cs ∧
      Spaced (α/4) K n 0 j es ∧ Spaced (α/4) K n (j+0+r+e) d ts ∧
      (∀ i ∈ es, i.b ≤ j+0+r+e ∨ d=0) := by
  have hp : 0 < α*n := by positivity
  obtain ⟨ts,es,rfl,hL,hE⟩ := h.threshold hα hn (j+r+α*n/4)
  obtain ⟨hl,he,hcross⟩ := List.pairwise_append.mp h.2
  have hw : Windows α K n S es := ⟨fun i hi => h.1 i (by simp [hi]),he⟩
  have ht : Windows (α/4) K n S ts := by
    constructor
    · intro i hi
      obtain ⟨hi',hrest⟩ := h.1 i (by simp [hi])
      exact ⟨by linarith only [hi',hp],hrest⟩
    exact hl.imp fun {i k} hik => by linarith only [hik,hp]
  let v := finish 0 S es
  have hv : v ≤ S := by cases es <;> simp [v,finish]
  have hmax : ∀ i ∈ es, min i.b S ≤ v := by
    intro i hi
    cases es with
    | nil => simp at hi
    | cons a as =>
      rcases List.mem_cons.mp hi with rfl|hi
      · exact le_rfl
      have hh := (List.pairwise_cons.mp he).1 i hi
      change min i.b S ≤ min a.b S
      exact_mod_cast (show ((min i.b S : ℕ):ℝ) ≤ (min a.b S : ℕ) by linarith only [hh,hp])
  let e := v-(j+r)
  let d := D-e
  have hd : e+d=D := by unfold d e; omega
  have hend : j+0+r+e+d=S := by omega
  refine ⟨e,d,es,ts,hd,rfl,hw.clip hα hn (fun i hi => by linarith only [hE i hi,hr])
    (by omega),?_,fun i hi => ?_⟩
  · rw [← hend] at ht
    apply ht.from_gap (by positivity) hn
    intro i hi
    rw [hend]
    by_cases hh : v ≤ j+r
    · rw [show e=0 by unfold e; omega]
      simp only [Nat.cast_add,Nat.cast_zero]
      linarith only [hL i hi]
    rw [show j+0+r+e=v by unfold e; omega]
    cases es with
    | nil => simp [v,finish] at hh
    | cons a as =>
      change ((min a.b S : ℕ):ℝ) + α/4*n ≤ (min i.b S : ℕ)
      linarith only [hcross i hi a (by simp),hp]
  have := hmax i hi
  unfold d e
  omega

end
end Collatz.B2
