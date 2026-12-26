module

public import Records.Few

/-! One event of the past controls every remaining witness. Outside it the actual count excess is at least g. No test or distribution theorem enters. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {n m p S k D X Z j J l L E b Q H R u g : ℕ} {w : Bits S} {t B U ε a : ℝ}

def alarmPast (a : ℝ) (H R b Q g : ℕ) (x : Bits l) :=
  warningPast a H R b Q x ∨ ∃ t ∈ candidates l H R, largeHits Q g t x

lemma alarm_price (ha : 0 < a) (hu : a ≤ 1/2) (l H R b Q g : ℕ) :
    prob slope (alarmPast (l := l) a H R b Q g) ≤
      warningPrice a l H R b Q + (candidates l H R).card * driftPrice H g Q := by
  apply (or_union_bound _ (warningPast a H R b Q) (largeHits Q g)).trans
  apply add_le_add (warning_bound ha hu l H R b Q)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ ht => candidate_drift ht

/-- The number of odd steps consumed on the first path exceeds the sum of
the discarded depth and the consumed odd steps of the second path by g. -/
def excess (l j D X Z : ℕ) (x : Bits S) (g : ℕ) :=
  oddCount X j + oddCount Z (rightTime S j D + (l-(j+leftTime S j D))) + g ≤ count (front l x)

theorem prefix_drift (h : ShortBudget S n m J l L E b Q H R u B U ε a)
    (hm : 0 < m) (hl : l ≤ S)
    (hs : screen n p m J t B U ε w) (hw : witness n m t ε w X Z k D)
    (hj : j < S) (hk : oddCount X j+k=n) (ho : T^[j] X%2=1)
    (hL : S < j+D+L) (hgood : ¬alarmPast a H R b Q g (front l w)) :
    excess l j D X Z w g := by
  by_contra hfail
  apply hgood
  let A := leftTime S j D
  let e := rightTime S j D
  let r := l-(j+A)
  let s := initial (T^[j] X) Z A e
  let t₀ : Candidate := (r,s.i,s.j,s.b)
  obtain ⟨h₁,h₂,h₃,_⟩ := short_data h hs hw hj hk ho hL
  change j+A+Q*b ≤ l at h₁
  have hr : j+A+r=l := by unfold r; omega
  have hf : count (front l w) < oddCount X j + oddCount Z (e+r) + g := lt_of_not_ge hfail
  by_cases hq : s.hits (ending r (front l w)) < (Q:ℝ)
  · exact .inl (short_warning h hm hl hs hw hj hk ho
      (g₀ := g) (.inr (.inr (.inr ⟨hq,hf⟩))) hL)
  have ht : t₀ ∈ candidates l H R := candidate_mem (by omega : r ≤ l) h₂ h₃
  refine .inr ⟨t₀,ht,?_,le_of_not_gt hq⟩
  have h₀ : s.holds (T^[j+A] X) (T^[e] Z) := by rw [iterate_split]; rfl
  have hx : ending r (front l w) = bits (T^[j+A] X) r := by
    rw [← hw.1.1,front_bits hl,ending_bits _ _ _ _ hr]
  change (State.run s (ending r (front l w))).i < (State.run s (ending r (front l w))).j + g
  obtain ⟨_,hi,hj'⟩ := State.run_actual h₀ r
  rw [hx,hi,hj']
  change oddCount (T^[j] X) A + oddCount (T^[j+A] X) r <
    oddCount Z e + oddCount (T^[e] Z) r + g
  rw [← hw.1.1,front_bits hl,count_bits,← hr,oddCount_add,oddCount_add,oddCount_add] at hf
  omega

end
end Collatz.B2
