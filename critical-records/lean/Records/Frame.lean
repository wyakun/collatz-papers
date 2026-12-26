module

public import Records.Ends
public import Records.Truncate

/-! On an orbit with both reserves fixed the only remaining way to lose a record is a thin Bellman interval. Its center is computed from the suffix, for every representative. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real Function
variable {S n m p J : ℕ} {cs : List Cut} {t B U ε : ℝ} {M : MatchingAt}

def Layout.Fixed (g : Layout S cs) (p : ℕ) :=
  p ≤ S ∧ ∀ M : MatchingAt, ∀ x y, g.same M x y →
    front p x = front p y ∧ ending p x = ending p y

lemma thin_cover (g : Layout S cs) (hv : Valid M)
    (hg : g.Fixed p) (hm : 0 < m) (hn : m < n) (hj : J ≤ m)
    (hε : S*exp (-U)/3 ≤ ε) {x : Bits S}
    (hx : otherMiss g M n t B (screen n p m J t B U ε) x)
    (hu : ¬middle (B/log 3) (U/log 3+1) (n-S*slope) J m x)
    (hr : reserves p m x) : thin n m t (-ε) (3*ε) x := by
  obtain ⟨y,hy,hA⟩ := hx.1.2.2.1
  obtain ⟨z,hz,hs⟩ := hx.1.2.2.2
  have hcx := hx.1.2.1
  have hcy := (g.same_data hy).1
  have hcz := (g.same_data hz).1
  obtain ⟨hfy,hey⟩ := hg.2 M _ _ hy
  obtain ⟨hfz,hez⟩ := hg.2 M _ _ hz
  have hp : 0 < p := by have := ones_le x hg.1; have := hr.2.1; omega
  have hR := reserve_transport hr hfy hey
  have hR' := reserve_transport hr hfz hez
  have hf := hfy.symm.trans hfz
  obtain ⟨Z,hZ⟩ := begins hg.1 hp hA hf
  have hb := barrier_of g hv hn.le hx hu hy
  have hbx := barrier_of g hv hn.le hx hu ((g.same_equiv M).refl x)
  have hbz := barrier_of g hv hn.le hx hu hz
  have he := early_record hA hg.1 hm hn.le hR.2.1 hf
  have hfz' : boundary m z ≤ table m (T^[S] Z) + t*gain z + 2*(ε*gain z) := by
    exact le_of_not_gt (fun h => hs ⟨hR',he,hbz,hcz.symm.trans hcx,Z,hZ,h⟩)
  obtain ⟨_,Y,hY,hrec⟩ := hA
  obtain ⟨X,hX⟩ := realize x
  have hy' := table_lower hY (hcy.symm.trans hcx) hrec hn
  have hy₁ := truncation hb hj hε
  have hx₁ := truncation hbx hj hε
  have hx₂ := boundary_le m x
  have ht := shared_table hg.1 hey hr.2.2 hX hY.1
  have ht' := shared_table hg.1 hez hr.2.2 hX hZ.1
  have hgy : gain y = gain x := by rw [gain,gain,hcy]
  have hgz : gain z = gain x := by rw [gain,gain,hcz]
  rw [← ht,hgy] at hy'
  rw [← boundary_fixed hr hcy hfy hey,hgy] at hy₁
  rw [← boundary_fixed hr hcz hfz hez,← ht',hgz] at hfz'
  have h₀ := normalized_gain x
  have h₁ := gain_pos x
  refine ⟨hcx,X,hX,?_,?_⟩
  · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ h₁]
    linarith only [hx₂,hy',hy₁,h₀]
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add,le_div_iff₀ h₁]
  linarith only [hx₁,hfz',h₀]

lemma reserve_bad (hp : p ≤ S) (hm : 4*(m+1) ≤ p) :
    prob slope (fun x : Bits S => ¬reserves p m x) ≤ rare p + rare p := by
  let P := fun y : Bits p => ¬central p (count y)
  have he (y : Bits p) (hy : ¬P y) : m+1 ≤ count y := by
    have ht := (not_not.mp hy).1
    have hc : (4:ℝ)*(m+1) ≤ p := by exact_mod_cast hm
    exact_mod_cast (show (m:ℝ)+1 ≤ count y by linarith)
  apply le_trans _ (add_le_add (off_center p) (off_center p))
  apply le_trans _ (add_le_add (front_prob hp P).le (ending_prob hp P).le)
  apply (remove_event _ _).trans
  apply add_le_add le_rfl
  apply prob_mono slope_bias
  rintro x ⟨hr,hx⟩
  by_contra hf
  have hh := he _ hx
  rw [front_count hp] at hh
  exact hr ⟨hp,hh,by have := he (ending p x) (not_not.mpr hf); omega⟩

end
end Collatz.B2
