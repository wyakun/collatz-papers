module

public import Weights.Coins

/-! A completed record also specifies the following odd bit. Its hitting time and its least label are unique. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories MeasureTheory

variable {c u q : ℝ} {n m S R L X x : ℕ} {z : Ω}

def hit (n : ℕ) (c : ℝ) (S : ℕ) : Set Ω :=
  {z | B2.actual n c (takeBits S z) ∧ z S = true}

def run (n : ℕ) (c : ℝ) : Set Ω := {z | ∃ S, z ∈ hit n c S}
def remains (c : ℝ) : Set Ω := ⋂ n, run (n+1) c

lemma hit.meas (n : ℕ) (c : ℝ) (S : ℕ) : MeasurableSet (hit n c S) :=
  (watch_meas (B2.actual n c (S := S))).inter (measurable_pi_apply _ (measurableSet_singleton true))

lemma run.meas (n : ℕ) (c : ℝ) : MeasurableSet (run n c) := by
  have he : run n c = ⋃ S, hit n c S := by ext z; simp [run]
  rw [he]
  exact MeasurableSet.iUnion (hit.meas n c)

lemma remains.meas (c : ℝ) : MeasurableSet (remains c) :=
  MeasurableSet.iInter fun _ => run.meas _ _

lemma read_short (h : bits X L = takeBits L z) (hS : S ≤ L) : bits X S = takeBits S z := by
  rw [← front_bits hS,h,front_take hS]

lemma odd_bit (h : bits X L = takeBits L z) (hS : S < L) :
    z S = true ↔ T^[S] X%2=1 := by
  have he := congrFun h ⟨S,hS⟩
  change decide (T^[S] X%2=1) = z S at he
  rw [← he,decide_eq_true_eq]

lemma hit_iff (hn : 0 < n) (h : bits X L = takeBits L z) (hS : S < L) :
    z ∈ hit n c S ↔ Starts.retained n c X ∧ Starts.time n X = S := by
  change B2.actual n c (takeBits S z) ∧ z S = true ↔ _
  rw [← read_short h hS.le,odd_bit h hS]
  refine ⟨fun hh => Starts.retained_at hn hh.1 hh.2,?_⟩
  rintro ⟨hr,rfl⟩
  exact ⟨(Starts.actual_at hn hr.1).mpr hr,Starts.odd_at hr.1 _⟩

lemma hit_time (hz : z ∈ hit n c S) : n ≤ S := by
  have hw : B2.actual n c (takeBits S z) := hz.1
  exact hw.1.ge.trans (count_le _)

lemma hit_unique (hn : 0 < n) (hs : z ∈ hit n c S) (hr : z ∈ hit n u R) : S = R := by
  obtain ⟨x,hx⟩ := (parity_bijective (S+R+1)).surjective (takeBits _ z)
  exact ((hit_iff hn hx (by omega : S < S+R+1)).mp hs).2.symm.trans
    ((hit_iff hn hx (by omega : R < S+R+1)).mp hr).2

lemma hit_label (hn : 0 < n) (hc : 0 ≤ c) (h : z ∈ hit n c S) :
    ∃ x ∈ selected n c, dur n x = S ∧ z ∈ cyl (bits x (S+1)) := by
  obtain ⟨x,hx⟩ := (parity_bijective (S+1)).surjective (takeBits _ z)
  have ht := (hit_iff hn hx (Nat.lt_succ_self S)).mp h
  have hh : x.val ∈ Energy.allStarts n S c := (Energy.all_iff hn).mpr ⟨x.isLt,ht⟩
  rw [← duration_slice hn hc] at hh
  exact ⟨x.val,(mem_filter.mp hh).1,(mem_filter.mp hh).2,hx.symm⟩

lemma label_hit (hn : 0 < n) (hc : 0 ≤ c) (hx : x ∈ selected n c)
    (hz : z ∈ cyl (bits x (dur n x+1))) : z ∈ hit n c (dur n x) := by
  apply (hit_iff (X := x) hn (Eq.symm hz) (Nat.lt_succ_self _)).mpr
  have ht : x ∈ Energy.allStarts n (dur n x) c := by
    rw [← duration_slice hn hc]
    exact mem_filter.mpr ⟨hx,rfl⟩
  exact ((Energy.all_iff hn).mp ht).2

lemma run_labels (hn : 0 < n) (hc : 0 ≤ c) :
    run n c = ⋃ x ∈ selected n c, cyl (bits x (dur n x+1)) := by
  ext z
  simp only [run,Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨x,hx,rfl,he⟩ := hit_label hn hc h
    exact ⟨x,hx,he⟩
  rintro ⟨x,hx,h⟩
  exact ⟨_,label_hit hn hc hx h⟩

lemma hit_prefix (hm : 0 < m) (hn : m ≤ n) (hc : u ≤ c) (h : z ∈ hit n c S) :
    ∃ R ≤ S, z ∈ hit m u R := by
  obtain ⟨x,hx⟩ := (parity_bijective (S+1)).surjective (takeBits _ z)
  obtain ⟨hr,ht⟩ := (hit_iff (hm.trans_le hn) hx (Nat.lt_succ_self S)).mp h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have he : Starts.time m x.val ≤ S := by rw [Starts.time_add] at ht; omega
  exact ⟨_,he,(hit_iff hm hx (Nat.lt_succ_of_le he)).mpr
    ⟨Starts.retained_mono (Starts.retained_prefix hm hr) hc,rfl⟩⟩

lemma run_mono (hm : 0 < m) (hn : m ≤ n) (hc : u ≤ c) : run n c ⊆ run m u := by
  rintro z ⟨S,h⟩
  obtain ⟨R,_,hr⟩ := hit_prefix hm hn hc h
  exact ⟨R,hr⟩

lemma run_odd (hn : 0 < n) (h : z ∈ run n c) : z 0 = true := by
  obtain ⟨S,h⟩ := h
  obtain ⟨x,hx⟩ := (parity_bijective (S+1)).surjective (takeBits _ z)
  exact (odd_bit hx (Nat.succ_pos _)).mpr ((hit_iff hn hx (Nat.lt_succ_self S)).mp h).1.1

lemma run_times (hn : 0 < n) (hc : 0 ≤ c) :
    run n c = ⋃ S ∈ times n c, hit n c S := by
  ext z
  simp only [run,Set.mem_ofPred_eq,Set.mem_iUnion]
  refine ⟨?_,fun ⟨_,_,h⟩ => ⟨_,h⟩⟩
  rintro ⟨S,h⟩
  obtain ⟨x,hx,he,_⟩ := hit_label hn hc h
  exact ⟨S,mem_image.mpr ⟨_,hx,he⟩,h⟩

end
end Collatz.Weights
