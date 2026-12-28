module

public import Weights.Threshold

/-! Counting distinct labels by the depth of entry and two neighbouring moments. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates Histories
open B2 (theta)
open Bridge (decay decay_pos)
variable {x n N : ℕ} {s Y C δ : ℝ}

def seen (Y : ℝ) := (range (⌊Y⌋₊+1)).filter occurs
def heavy (Y : ℝ) := (seen Y).filter fun x => 1/Y ≤ peak x

lemma seen_iff (h : 0 ≤ Y) : x ∈ seen Y ↔ occurs x ∧ x ≤ Y := by
  rw [seen,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff h,and_comm]

lemma heavy_iff (h : 0 < Y) : x ∈ heavy Y ↔ 1/Y ≤ peak x := by
  rw [heavy,mem_filter,seen_iff h.le,and_iff_right_iff_imp]
  intro ht
  have ho := peak_pos.mp ((one_div_pos.mpr h).trans_le ht)
  have hx : 0 < (x:ℝ) := by exact_mod_cast occurs_pos ho
  exact ⟨ho,(one_div_le_one_div h hx).mp (ht.trans (by rw [one_div]; exact peak_inv _))⟩

lemma seen_mono : Monotone seen := by
  intro Y Z h
  exact filter_subset_filter _ (range_mono (Nat.add_le_add_right (Nat.floor_mono h) _))

lemma heavy_mono {Z : ℝ} (h : 0 < Y) (hz : Y ≤ Z) : heavy Y ⊆ heavy Z :=
  fun _ hx => (heavy_iff (h.trans_le hz)).mpr ((one_div_le_one_div_of_le h hz).trans
    ((heavy_iff h).mp hx))

def firstCount (N n : ℕ) := ((seen ((3:ℝ)^N)).filter (fun x => arrival x = n)).card

lemma count_markov (hs : 0 < s) (N n : ℕ) :
    (firstCount N n:ℝ) ≤ ((3:ℝ)^N)^s * inverse s n := by
  let t := (seen ((3:ℝ)^N)).filter (fun x => arrival x = n)
  have ht (x : ℕ) (hx : x ∈ t) : occurs x ∧ (x:ℝ) ≤ 3^N :=
    (seen_iff (by positivity)).mp (mem_filter.mp hx).1
  have hu : t ⊆ fresh (n-1) := by
    intro x hx
    rw [← (mem_filter.mp hx).2]
    exact arrival_fresh (ht x hx).1
  rw [inverse,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu
    (f := fun x : ℕ => ((3:ℝ)^N)^s * (x:ℝ)^(-s)) (fun _ _ _ => by positivity))
  have he : (firstCount N n:ℝ) = ∑ _x ∈ t, (1:ℝ) := by simp [t,firstCount]
  rw [he]
  apply sum_le_sum
  intro x hx
  have hp : 0 < (x:ℝ) := by exact_mod_cast occurs_pos (ht x hx).1
  rw [rpow_neg hp.le,← div_eq_mul_inv,one_le_div (rpow_pos_of_pos hp _)]
  exact rpow_le_rpow hp.le (ht x hx).2 hs.le

lemma count_side (hs : 0 < s) (h : ∀ n, inverse s n ≤ C*orderAt s n) (N n : ℕ) :
    (firstCount N n:ℝ) ≤ C * B2.Band.entropyScale N * decay n *
      exp ((s-theta)*log 3*(N-n:ℝ)) := by
  apply (count_markov hs N n).trans
  apply (mul_le_mul_of_nonneg_left (h n) (by positivity : 0 ≤ ((3:ℝ)^N)^s)).trans
  unfold B2.Band.entropyScale orderAt scaleAt
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),
    rpow_def_of_pos (by norm_num : (0:ℝ)<3),rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
  have he : exp (log 3*(N*s)) * exp ((theta-s)*log 3*n) =
      exp (log 3*(theta*N))*exp ((s-theta)*log 3*(N-n:ℝ)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  exact le_of_eq (by linear_combination C * decay n * he)

lemma count_both (cert : Grid.Certificate) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ N n : ℕ, (firstCount N n:ℝ) ≤
      C * B2.Band.entropyScale N * decay n * exp (-a*|(N:ℝ)-n|) := by
  obtain ⟨e,he,hθ,h⟩ := left_law cert
  let d := min e (p/2)
  have hp := p_bias.1
  have hd : 0 < d := lt_min he (by positivity)
  have hd' : d ≤ e := min_le_left _ _
  have hd'' : d < p := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨C,hC,h₁⟩ := (h (theta-d) (by linarith) (by rw [critical_eq]; linarith)).inv_bound
  obtain ⟨D,hD,h₂⟩ := (h (theta+d) (by linarith) (by rw [critical_eq]; linarith)).inv_bound
  refine ⟨d*log 3,max C D,mul_pos hd log3pos,hC.trans_le (le_max_left _ _),?_⟩
  intro N n
  have ht := B2.Band.entropy_pos N
  have hu := decay_pos n
  rcases le_total (n:ℝ) N with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl),show -(d*log 3) = (theta-d-theta)*log 3 by ring]
    apply (count_side (by linarith) h₁ N n).trans
    gcongr
    exact le_max_left _ _
  rw [abs_of_nonpos (sub_nonpos.mpr hl),
    show -(d*log 3) * -((N:ℝ)-n) = (theta+d-theta)*log 3*((N:ℝ)-n) by ring]
  apply (count_side (by linarith) h₂ N n).trans
  gcongr
  exact le_max_right _ _

theorem count_upper (cert : Grid.Certificate) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ((seen (3^N)).card:ℝ) ≤ C * B2.Band.size N := by
  obtain ⟨a,C,ha,hC,h⟩ := count_both cert
  obtain ⟨D,hD,H⟩ := decay_discount ha
  have hg := geom_pos (by positivity : 0 < a/2)
  refine ⟨C*D*(2*geom (a/2)),by positivity,?_⟩
  intro N
  let t := (seen ((3:ℝ)^N)).image arrival
  have he : ((seen ((3:ℝ)^N)).card:ℝ) = ∑ n ∈ t, (firstCount N n:ℝ) := by
    simpa [firstCount,t] using sum_by_image (seen ((3:ℝ)^N)) arrival (fun _ => (1:ℝ))
  have hf := B2.Band.entropy_pos N
  have hd := decay_pos N
  rw [he]
  apply (sum_le_sum fun n _ => h N n).trans
  simp only [mul_assoc (C * B2.Band.entropyScale N),← mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun n (_ : n ∈ t) => H n N)
    (by positivity : 0 ≤ C * B2.Band.entropyScale N)).trans
  rw [← mul_sum]
  have hh := lattice_geom (Nat.cast_nonneg N) (by norm_num : (0:ℝ)<1)
    (by positivity : 0 < a/2) t
  simp only [mul_one] at hh
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ D*decay N)) (by positivity : 0 ≤ C*B2.Band.entropyScale N)).trans
  exact le_of_eq (by unfold B2.Band.size; ring)

end
end Collatz.Weights
