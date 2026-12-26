module

public import Records.ActualClock
public import Records.IntervalSum
public import Collatz.Precision.JointWindow

/-! Disjoint sets of actual starting integers and the code of a future string. The parity at the stopping time is fixed. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open IntegerWindow
variable {n S m X b : ℕ} {t H D : ℝ} {A : Request} {W : ℕ → Request}

def Request.accepts (A : Request) (X : ℕ) : Prop :=
  A.Z ≤ X ∧ (X:ℝ) < A.Z+A.Y ∧ X ≡ A.a [MOD M A.h] ∧ digits A.ds X

def future (n m X : ℕ) := bits (T (U^[n] X)) m

def frame (A : Request) (n S : ℕ) (t : ℝ) :=
  bucket A n S 1 1 (actual n t)

def pool (W : ℕ → Request) (D : ℝ) (n : ℕ) (t : ℝ) :=
  (Band.slots D n).biUnion (fun S => frame (W S) n S t)

lemma mem_bucket (hn : 0 < n) (hb : b%2=1) :
    X ∈ bucket A n S (m+1) b (actual n t) ↔
    A.accepts X ∧ retained n t X ∧ time n X=S ∧ U^[n] X ≡ b [MOD N (m+1)] := by
  rw [bucket,mem_filter,mem_starts]
  constructor
  · rintro ⟨⟨hz,hy,hx,hc,ha,ho⟩,hr,hd⟩
    have hu : T^[S] X%2=1 := Eq.trans (Nat.ModEq.of_dvd
      (show 2 ∣ N (m+1) by simp [N,pow_succ]) ho) hb
    obtain ⟨hp,ht⟩ := retained_at hn hr hu
    exact ⟨⟨hz,hy,ha,hd⟩,hp,ht,by rwa [clock hx hn hc hu]⟩
  rintro ⟨⟨hz,hy,ha,hd⟩,hr,rfl,ho⟩
  have hx := hr.1
  obtain ⟨he,hc⟩ := time_data hx n
  exact ⟨⟨hz,hy,hx,hc,ha,by rwa [he]⟩,(actual_at hn hx).mpr hr,hd⟩

lemma mem_frame (hn : 0 < n) :
    X ∈ frame A n S t ↔ A.accepts X ∧ retained n t X ∧ time n X=S := by
  rw [frame,mem_bucket (m := 0) hn (by decide)]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.2.2,odd_iter h.2.1.1 n⟩⟩

lemma mem_pool (hn : 0 < n) :
    X ∈ pool W D n t ↔ time n X ∈ Band.slots D n ∧
      (W (time n X)).accepts X ∧ retained n t X := by
  simp only [pool,mem_biUnion,mem_frame hn]
  constructor
  · rintro ⟨S,hs,ha,hr,rfl⟩
    exact ⟨hs,ha,hr⟩
  rintro ⟨hs,ha,hr⟩
  exact ⟨_,hs,ha,hr,rfl⟩

lemma by_time (hn : 0 < n) (W : ℕ → Request) (D t : ℝ)
    (P : ℕ → Prop) [DecidablePred P] :
    ((pool W D n t).filter P).card =
    ∑ S ∈ Band.slots D n, ((frame (W S) n S t).filter P).card := by
  rw [pool,filter_biUnion,card_biUnion]
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro X hi hj
  exact hij (((mem_frame hn).mp (mem_filter.mp hi).1).2.2.symm.trans
    ((mem_frame hn).mp (mem_filter.mp hj).1).2.2)

lemma code (hn : 0 < n) (w : Bits m) :
    ∃ b : ℕ, b%2=1 ∧ ∀ (A : Request) (S : ℕ) (t : ℝ),
      (frame A n S t).filter (fun X => future n m X = w) =
      bucket A n S (m+1) b (actual n t) := by
  obtain ⟨b,hb,hh⟩ := Collatz.Precision.JointWindow.oddCode w
  refine ⟨b,hb,?_⟩
  intro A S t
  ext X
  rw [mem_filter,mem_frame hn,mem_bucket hn hb]
  exact ⟨fun ⟨⟨ha,hr,ht⟩,he⟩ => ⟨ha,hr,ht,(hh _ (odd_iter hr.1 n)).mp he⟩,
    fun ⟨ha,hr,ht,he⟩ => ⟨⟨ha,hr,ht⟩,(hh _ (odd_iter hr.1 n)).mpr he⟩⟩

lemma high_frame (hn : 0 < n) (hb : b%2=1) (m : ℕ) (A : Request) (S : ℕ) (t H : ℝ) :
    (bucket A n S (m+1) b (actual n t)).filter (fun X => H < intercept n X) =
    bucket A n S (m+1) b (highRecord n t H) := by
  ext X
  rw [mem_filter,bucket,bucket,mem_filter,mem_filter,highRecord]
  by_cases h : X ∈ bucket A n S (m+1) b (actual n t)
  · have ht := ((mem_bucket hn hb).mp h).2.2.1
    have he : flow 0 (bits X S) S = intercept n X := by
      rw [intercept,ht]; rfl
    rw [he]
    tauto
  unfold bucket at h
  rw [mem_filter] at h
  tauto

end Starts

end
end Collatz.B2
