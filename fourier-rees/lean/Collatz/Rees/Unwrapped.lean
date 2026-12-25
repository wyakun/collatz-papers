module

public import Collatz.Rees.Cut

/-!
# A one-sided bound without reducing the real coordinate
-/

@[expose] public section

namespace Collatz.Rees

open Finset Function Fourier

noncomputable section

variable {I : Type*} (P : Sample I) (G : I → Schedule)
    {s S h F : ℕ} {R l u : ℝ}

/-- Dropping the carry restriction gives a one-sided result. The
two lengths still add to the exact length u, also when u = 1. -/
theorem raw_real_bound (hs : 0 < s) (ht : ∀ i ∈ P.labels, (G i).E s = S)
    (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ)) (he : P.error (signal G s h 0) F ≤ 1)
    (a : ℕ) (b : Side) (hu : 0 ≤ u) (hb : u ≤ 1)
    (J : ℝ → Prop) (jout : ∀ x, J x → l ≤ x ∧ x ≤ l+u) :
    P.prob (fun i => (G i).Z s ≡ a [MOD M h] ∧ J (b.unreduced (G i) s)) ≤
      u/K h 0*(1+P.error (signal G s h 0) F) +
        2*(4*(1/((N s:ℝ)*K h 0)) + 7/R) := by
  let z := ⌊l⌋
  let v := l - z
  let w := min u (1-v)
  have hv : 0 ≤ v := sub_nonneg.mpr (Int.floor_le l)
  have hv' : v < 1 := by
    have h : l < (z:ℝ)+1 := Int.lt_floor_add_one l
    unfold v
    linarith
  have hw : 0 ≤ w := le_min hu (by linarith)
  have hw' : w ≤ u := min_le_left _ _
  have hw'' : v+w ≤ 1 := by unfold w; linarith [min_le_right u (1-v)]
  have h₁ := (abs_le.mp (real_bound P G hs ht hR hF he (back a (N S*z.toNat) (M h)) b
    hv hw hw'' (fun x => v ≤ x ∧ x ≤ v+w)
    (fun _ hl hr => ⟨hl.le,hr.le⟩) (fun _ hx => hx))).2
  have h₂ := (abs_le.mp (real_bound P G hs ht hR hF he
    (back a (N S*(z+1).toNat) (M h)) b (l := 0) (u := u-w)
    le_rfl (sub_nonneg.mpr hw') (by linarith) (fun x => 0 ≤ x ∧ x ≤ u-w)
    (fun _ hl hr => ⟨hl.le,by linarith⟩) (fun _ hx => ⟨hx.1, by simpa using hx.2⟩))).2
  refine (union_bound P _
    (fun i => (G i).n s ≡ back a (N S*z.toNat) (M h) [MOD M h] ∧
      v ≤ b.coordinate (G i) s ∧ b.coordinate (G i) s ≤ v+w)
    (fun i => (G i).n s ≡ back a (N S*(z+1).toNat) (M h) [MOD M h] ∧
      0 ≤ b.coordinate (G i) s ∧ b.coordinate (G i) s ≤ u-w) ?_).trans ?_
  · intro i hi hit
    obtain ⟨hl,hr⟩ := jout _ hit.2
    rw [b.unwrap] at hl hr
    obtain ⟨hx,hx'⟩ := b.within (G i) s
    have e : (z:ℝ)+v = l := by unfold v; ring
    rcases cut (q := (G i).carry s) (z := z) hv hv' hb hx hx'
      (by rw [e,Int.cast_natCast,add_comm _ (b.coordinate _ _)];exact hl)
      (by rw [e,Int.cast_natCast,add_comm _ (b.coordinate _ _)];exact hr) with hq|hq
    · exact Or.inl ⟨forward_back a h (ht i hi) hq.1 hit.1,hq.2⟩
    exact Or.inr ⟨forward_back a h (ht i hi) hq.1 hit.1,hq.2⟩
  rw [sub_div] at h₂
  linarith only [h₁,h₂]

end

end Collatz.Rees
