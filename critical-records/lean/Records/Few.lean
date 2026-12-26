module

public import Records.Diagonal

/-! Every short displacement left outside the drift and replacement bounds belongs to an event of the past alone. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open State
variable {n m p S k D X Z j J l L E b Q H R u g₀ : ℕ}
    {w : Bits S} {t B U ε a : ℝ}

lemma ending_bits (X r j l : ℕ) (h : j+r=l) :
    ending r (bits X l) = bits (T^[j] X) r := by
  subst l
  rw [append_bits,ending_append]

lemma aligned_count {i A e d : ℕ} (hk : oddCount X j + k=n)
    (hc : oddCount X S=n) (hz : oddCount Z D=k)
    (hS : j+A+i+d=S) (hD : e+i+d=D)
    (he : (State.run (initial (T^[j] X) Z A e) (bits (T^[j+A] X) i)).i =
          (State.run (initial (T^[j] X) Z A e) (bits (T^[j+A] X) i)).j) :
    oddCount (T^[j+A+i] X) d = oddCount (T^[e+i] Z) d := by
  have hs : (initial (T^[j] X) Z A e).holds (T^[j+A] X) (T^[e] Z) := by
    rw [iterate_split]; rfl
  obtain ⟨_,hi,hj⟩ := run_actual hs i
  rw [hi,hj] at he
  change oddCount (T^[j] X) A + oddCount (T^[j+A] X) i =
    oddCount Z e + oddCount (T^[e] Z) i at he
  rw [← hS,oddCount_add,oddCount_add,oddCount_add] at hc
  rw [← hD,oddCount_add,oddCount_add] at hz
  omega

theorem short_warning (h : ShortBudget S n m J l L E b Q H R u B U ε a)
    (hm : 0 < m) (hl : l ≤ S)
    (hs : screen n p m J t B U ε w) (hw : witness n m t ε w X Z k D)
    (hj : j < S) (hk : oddCount X j+k=n) (ho : T^[j] X%2=1)
    (hp : pending l H R g₀ Q w X Z j D)
    (hL : S < j+D+L) : warningPast a H R b Q (front l w) := by
  by_cases high : highPast a (front l w)
  · exact .inl high
  right
  let A := leftTime S j D
  let e := rightTime S j D
  let r := l - (j+A)
  let s := initial (T^[j] X) Z A e
  let t₀ : Candidate := (r,s.i,s.j,s.b)
  obtain ⟨h₁,h₂,h₃,hf⟩ := short_data h hs hw hj hk ho hL
  change j+A+Q*b ≤ l at h₁
  change A+e ≤ H at h₂
  have hr : j+A+r=l := by unfold r; omega
  have ht : t₀ ∈ candidates l H R := candidate_mem (by omega : r ≤ l) h₂ h₃
  refine ⟨t₀,ht,?_⟩
  have h₀ : s.holds (T^[j+A] X) (T^[e] Z) := by rw [iterate_split]; rfl
  have hx : ending r (front l w) = bits (T^[j+A] X) r := by
    rw [← hw.1.1,front_bits hl,ending_bits _ _ _ _ hr]
  have hq : s.hits (bits (T^[j+A] X) r) < (Q:ℝ) := by
    rw [← hx]
    exact (((hp.resolve_left (not_lt.mpr (show j+A ≤ l by omega))).resolve_left
      (not_lt.mpr h₂)).resolve_left (not_lt.mpr h₃)).1
  have hi : s.i ≤ H := (oddCount_le _ _).trans (show A ≤ H by omega)
  have hj' : s.j ≤ H := (oddCount_le _ _).trans (show e ≤ H by omega)
  obtain ⟨i,hb,he,hd⟩ := few_hits h₀ hi hj' hq (by omega : Q*b ≤ r)
  obtain ⟨d,hS⟩ := Nat.exists_eq_add_of_le (by omega : j+A+i ≤ S)
  have hD : e+i+d=D := by
    have ha : j+A+D=S+e := aligned_times _ _ _
    omega
  have hne : (State.run s (bits (T^[j+A] X) i)).i ≠
      (State.run s (bits (T^[j+A] X) i)).j := by
    intro hh
    have hc : oddCount X S=n := by rw [← count_bits,hw.1.1,hs.2.2.2.1]
    have hcount := aligned_count hk hc hw.2.2.2.2.1 hS.symm hD hh
    apply no_balanced_run h hs hw hm hl (by omega : j+A+i ≤ l) high hf hS.symm hD hcount
    rw [iterate_split X (j+A),iterate_split Z e i]
    exact he
  refine ⟨i,mem_range.mpr (by omega),?_⟩
  change runAt b (H+Q) i s (ending r (front l w))
  rw [hx]
  refine ⟨hb,?_⟩
  rw [front_bits (by omega : i ≤ r),front_bits hb,ending_bits _ _ i _ rfl]
  exact ⟨hne,hd,_,_,(State.run_actual h₀ i).1,rfl,he.symm⟩

end
end Collatz.B2
