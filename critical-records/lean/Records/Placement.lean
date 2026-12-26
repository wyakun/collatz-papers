module

public import Records.Reserves
public import Records.CutGap

/-! Constructing a common observation layout from the clipped windows. Every block has the prescribed length and both exterior reserves are fixed. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {n S p : ℕ} {α η K : ℝ} {cs : List Cut}

lemma Spaced.total (h : Spaced α K n 0 S cs) : cs.length*(α*n) ≤ (S:ℝ) := by
  induction h with
  | nil => simp
  | tail _ _ ih => exact ih.trans (by exact_mod_cast Nat.le_add_right _ _)
  | step _ _ _ hd _ _ _ _ ih =>
    rw [List.length_cons]
    push_cast
    linarith only [ih,hd]

lemma Spaced.place (h : Spaced α K n 0 S cs) (hp : 4*(p:ℝ) ≤ α*n)
    (hb : η*n ≤ p) (hc : cs ≠ []) :
    ∃ a t : ℕ, a+t=S ∧ p ≤ t ∧ ∃ g : Layout a cs, g.beginsWith p ∧ g.Room η K n := by
  induction h with
  | nil => contradiction
  | @tail m t cs _ _ ih =>
    obtain ⟨a,z,he,hz,g,hg,hr⟩ := ih hc
    exact ⟨a,z+t,by omega,by omega,g,hg,hr⟩
  | @step m d q i cs _ ho he hd hi hh hw hu ih =>
    have hv : 4*p ≤ d := by exact_mod_cast hp.trans hd
    let u := (d+2)/3
    have hp' : p ≤ u := by unfold u; omega
    have hm : u+p+p ≤ d := by unfold u; omega
    have old : ∃ g : Layout (m+u) cs, g.beginsWith p ∧ g.Room η K n := by
      by_cases hc' : cs = []
      · subst cs
        exact ⟨.nil _,show p ≤ m+u by omega,True.intro⟩
      obtain ⟨a,z,ha,_,g,hg,hr⟩ := ih hc'
      rw [← ha,add_assoc]
      exact ⟨g.ext (z+u),hg,hr⟩
    obtain ⟨g,hg,hr⟩ := old
    refine ⟨m+u+p,d-(u+p),by omega,by omega,g.block p i,hg,hr,?_,hb,by omega,hi,hh,hw,hu⟩
    intro j hj
    have := ho j hj
    omega

theorem Windows.layout (hα : 0 < α) (hn : 0 < n) (h : Windows α K n S cs)
    (hp : 4*(p:ℝ) ≤ α*n) (hb : η*n ≤ p) (hs : 2*p ≤ S) :
    cs.length*(α*n) ≤ (S:ℝ) ∧ ∃ g : Layout S cs, g.Room η K n ∧ g.Fixed p := by
  have hg : Spaced α K n 0 S cs := by
    apply Windows.from_gap hα hn (by simpa using h)
    intro i hi
    simpa using (h.1 i hi).1
  refine ⟨hg.total,?_⟩
  by_cases hc : cs = []
  · subst cs
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ S)
    exact ⟨(Layout.nil p).ext d,True.intro,Layout.fixed_reserves _ (show p ≤ p from le_rfl)
      (by omega)⟩
  obtain ⟨a,t,rfl,ht,g,hg',hr⟩ := hg.place hp hb hc
  exact ⟨g.ext t,hr,g.fixed_reserves hg' ht⟩

end
end Collatz.B2
