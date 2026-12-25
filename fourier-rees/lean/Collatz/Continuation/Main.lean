module

public import Collatz.Continuation.Descent
public import Collatz.Precision.JointWindow

/-!
# Future gaps, future shortcut bits and descent after a joint test

The only external premises in the two final laws are the specified
Diophantine theorems. In particular neither finite-horizon prediction
nor a bound on the mean from above is an input.
-/

@[expose] public section

namespace Collatz.Continuation

open Function Filter Rees GapLaw Precision Classical
open Precision.JointWindow

noncomputable section

variable {s m : ℕ} {ε A η M₀ : ℝ}

def after (hs : 0 < s) (d : Law) (E : Schedule → Prop) (P : ℕ → Prop) :=
  prob hs d (fun G => E G ∧ P (U^[s] (G.initial s))) / prob hs d E

/-- The first future parity is read at T(y), where y is already known odd.
For waiting times the vector records the numbers of intervening zeros. -/
def Predictions (hs : 0 < s) (d : Law) (E : Schedule → Prop) (m : ℕ) (η : ℝ) : Prop :=
  0 < prob hs d E ∧
  (∀ n ≤ m, ∀ w : Bits n, |after hs d E (fun y => bits (T y) n = w)
      - 1/N n| ≤ η * (1/N n)) ∧
  (∀ j : ℕ, 0 < j → ∀ z : Lists j, duration z ≤ m →
    |after hs d E (fun y => future j y = z) - model 2 z| ≤ η * model 2 z) ∧
  (∀ j : ℕ, 0 < j → 4*j ≤ m → ∀ P : Lists j → Prop,
    |after hs d E (fun y => P (future j y)) - ideal P| ≤ η + (9/10:ℝ)^m) ∧
  ∀ J : ℕ, 1 ≤ J →
    after hs d E (fun y => ∃ j : ℕ, J ≤ j ∧ 4*j ≤ m ∧ high j y)
      ≤ 1400 * (997/1000:ℝ)^J

theorem from_classes (he : 0 < ε) (hs : 0 < s) {d : Law} (hd : d.Valid ε s)
    (E : Schedule → Prop) (hm : 0 < M₀) (hη : η ≤ 1/4)
    (hz : |M₀ * prob hs d E - 1| ≤ η)
    (h : ∀ n ≤ m, ∀ b : ℕ, b%2 = 1 →
      |(M₀ * N (n+1) / 2) * prob hs d (fun G => E G ∧ Endpoint s (n+1) b G) - 1| ≤ η) :
    Predictions hs d E m (4*η) := by
  have hu : η ≤ 1/2 := by linarith
  have h₀ : 0 ≤ η := (abs_nonneg _).trans hz
  have hl := denominator hm hu hz
  let D : Source := ⟨s,hs,ε,he,d,hd,E,hl⟩
  have hh : D.Accurate m (4*η) := by
    intro n hn b hb
    have hh := relative_ratio hm (N_real _) hu hz (h n hn b hb)
    rw [show (2:ℝ)/N (n+1) = 1/N n by
      rw [N_succ,Nat.cast_mul,Nat.cast_ofNat]
      have := N_real n
      field_simp] at hh
    exact hh
  refine ⟨hl,?_,fun _ hj z hz => Source.atom hh hj z hz,
    fun j hj hk => Source.variation hh (by positivity) hj hk,
    fun J hJ => Source.descent hh (by linarith) J hJ⟩
  intro n hn w
  obtain ⟨b,hb,hc⟩ := oddCode w
  have hr := hh n hn b hb
  rw [← D.congr (P := fun y => bits (T y) n = w) hc] at hr
  exact hr

/-- The conditioning can keep a short real interval on either canonical
coordinate, a true start class and the parity correction, all at once. -/
theorem window (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h m q, Fits v s h (m+1+q) →
          ∀ (a j : ℕ), j < 2 → ∀ (side : Side) (l : ℝ) (J : ℝ → Prop),
            0 ≤ l → l + 1/N q ≤ 1 →
            (∀ z, l < z → z < l+1/N q → J z) →
            (∀ z, J z → l ≤ z ∧ z ≤ l+1/N q) →
            Predictions hs d (given s h a j side J) m (C * loss A s) := by
  obtain ⟨v,C,hv,hC,ht⟩ := actual_window lines logs he ha
  refine ⟨v,4*C,hv,by positivity,?_⟩
  filter_upwards [ht,make_small ha (by norm_num : (0:ℝ)<1/4) C] with s ht' hu
  intro hs d hd h m q hk a j hj side l J hl hr jin jout
  have cut (n : ℕ) (hn : n ≤ m) : Fits v s h (n+1+q) :=
    (Nat.cast_le.mpr (show K h (n+1+q) ≤ K h (m+1+q) from
      Nat.mul_le_mul_left _ (N_mono (by omega)))).trans hk
  have hy := ht' hs d hd h 1 q (cut 0 (Nat.zero_le _)) one_pos a 1 j rfl hj side l J hl hr jin jout
  rw [given_eq hs] at hy
  rw [mul_assoc 4 C]
  apply from_classes he hs hd _ (K_real _ _) hu hy
  intro n hn b hb
  have hx := ht' hs d hd h (n+1) q (cut n hn) (by omega) a b j hb hj side l J hl hr jin jout
  have heq : (K h (1+q):ℝ) * N (n+1) / 2 = K h (n+1+q) := by
    rw [splitK,splitK]
    simp only [K,N_add,Nat.cast_mul,show N 1 = 2 by rfl,Nat.cast_ofNat]
    have hm := M_real h
    ring
  have htst : (fun G => given s h a j side J G ∧ Endpoint s (n+1) b G) =
      actualTest s h (n+1) a b j side J := by
    ext
    unfold given actualTest Endpoint Actual Precision.start
    tauto
  rwa [heq,htst]

/-- Only the starting ternary class is fixed. At h = 0 this is the
unconditional version, under either sampling law. -/
theorem starting_class (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h m, Fits v s h (m+1) → ∀ a,
          Predictions hs d (Precision.start s h a) m (C * loss A s) := by
  obtain ⟨v,C,hv,hC,ht⟩ := pairs he ha (SparseMoment.band lines logs)
  refine ⟨v,4*C,hv,by positivity,?_⟩
  filter_upwards [ht,make_small ha (by norm_num : (0:ℝ)<1/4) C] with s ht' hu
  intro hs d hd h m hk a
  have hy := (ht' hs d hd h 1 (restrict_bits hk (Nat.succ_pos m)) a 1).2 one_pos rfl
  rw [initial_event hs,K,Nat.cast_mul,show N 1 = 2 by rfl,Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hy
  rw [mul_assoc 4 C]
  apply from_classes he hs hd _ (M_real _) hu hy
  intro n hn b hb
  have hfit : Fits v s h (n+1) :=
    (Nat.cast_le.mpr (show K h (n+1) ≤ K h (m+1) from
      Nat.mul_le_mul_left _ (N_mono (by omega)))).trans hk
  have hx := (ht' hs d hd h (n+1) hfit a b).2 (Nat.succ_pos n) hb
  rw [K,Nat.cast_mul] at hx
  exact hx

end

end Collatz.Continuation
