module

public import Weights.Duration
public import Weights.Decay

/-! Elementary conditioning at a fixed position and a summation at the minimum. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates MeasureTheory
open Bridge (decay decay_pos)
variable {n m i : ℕ} {q B h M : ℝ}

lemma prob_le_cut (hq : Bias q) {A : Bits (m+n) → Prop} (F : Bits m → Prop)
    (h : ∀ u v, A (Fin.append u v) → F u)
    (ht : ∀ u : Bits m, F u → prob q (fun v : Bits n => A (Fin.append u v)) ≤ B) :
    prob q A ≤ B * prob q F := by
  rw [prob,prob,E_append m n,← E_mul]
  apply E_mono hq
  intro u
  by_cases he : F u
  · rw [ite_eq_left he,mul_one]
    exact ht _ he
  have hn (v : Bits n) : ¬A (Fin.append u v) := fun a => he (h u v a)
  simp [hn,he]

lemma prob_blocks (hq : Bias q) {A : Bits (m+n) → Prop} (F : Bits m → Prop)
    (G : Bits n → Prop) (h : ∀ u v, A (Fin.append u v) → F u ∧ G v) :
    prob q A ≤ prob q F * prob q G := by
  rw [mul_comm]
  exact prob_le_cut hq F (fun u v a => (h u v a).1)
    (fun u _ => prob_mono hq fun v a => (h u v a).2)

lemma prob_pair (hq : Bias q) {A : Bits n → Prop} (F G : Bits n → Prop)
    (h : ∀ w, A w → F w ∨ G w) : prob q A ≤ prob q F + prob q G := by
  rw [prob,prob,prob,← E_add]
  apply E_mono hq
  intro w
  by_cases ha : A w
  · rcases h w ha with hu|hu <;> simp [hu,ha] <;> split <;> norm_num
  rw [ite_eq_right ha]
  exact add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl)

lemma sqrt_conv (n : ℕ) :
    ∑ j ∈ range (n+1), decay j * (rt (n-j))⁻¹ ≤ 16*totalDecay*(rt n)⁻¹ := by
  have he (k : ℕ) : (rt k)⁻¹ = (k+1:ℝ)*decay k := by
    rw [Bridge.decay,← rt_sq]
    have hp := rt_pos k
    field_simp
  have hu (j : ℕ) (_ : j ∈ range (n+1)) : decay j * (rt (n-j))⁻¹ ≤
      (n+1:ℝ) * (decay j * decay (n-j)) := by
    rw [he,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _)
      (mul_nonneg (decay_pos _).le (decay_pos _).le)
  apply (sum_le_sum hu).trans
  rw [← mul_sum,he]
  exact (mul_le_mul_of_nonneg_left (convolution n) (by positivity : (0:ℝ) ≤ n+1)).trans_eq (by ring)

def low (h M : ℝ) (w : Bits n) := live (1/4) h w ∧ level w n < -M

lemma low_bound :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ n : ℕ, ∀ h M : ℝ, 0 ≤ h → 0 ≤ M →
      prob slope (low h M (n := n)) ≤ C * (1+h)*exp (-κ*M)*decay n := by
  obtain ⟨C,a,hC,ha,h⟩ := weak_endpoint (by norm_num : (0:ℝ) < 1/4)
  have hg := geom_pos ha
  refine ⟨C*(2*geom a),a,by positivity,ha,?_⟩
  intro n x y hx hy
  let F (k : ℕ) (w : Bits n) := low x y w ∧ count w=k
  have hp := decay_pos n
  let D := C * (1+x) * exp (-a*y) * decay n
  have hd : 0 < D := by unfold D; positivity
  have hb (k : ℕ) : prob slope (F k) ≤ D*exp (-a*|(n:ℝ)*Rates.slope-k|) := by
    by_cases hk : (k:ℝ)-n*Rates.slope < -y
    · apply le_trans _ ((h n x (k-n*Rates.slope) y hx).trans _)
      · apply prob_mono slope_bias
        rintro w ⟨⟨hl,ht⟩,hu⟩
        exact ⟨hl,by rw [level_last,hu],n,le_rfl,ht.le⟩
      unfold D
      rw [abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)*Rates.slope-k),
        mul_right_comm _ (decay n),mul_assoc _ (exp _) (exp _),← exp_add]
      exact le_of_eq (by ring_nf)
    have he (w : Bits n) (hw : F k w) : False := by
      have ht := hw.1.2
      rw [level_last,hw.2] at ht
      exact hk ht
    rw [prob_empty _ he]
    positivity
  apply (union_prob (range (n+1)) slope_bias F
    (fun w hw => ⟨_,mem_range.mpr (Nat.lt_succ_of_le (count_le w)),hw,rfl⟩)).trans
  apply (sum_le_sum fun k _ => hb k).trans
  rw [← mul_sum]
  have he := lattice_geom (mul_nonneg (Nat.cast_nonneg n) slope_bias.1.le)
    (by norm_num : (0:ℝ)<1) ha (range (n+1))
  simp only [mul_one] at he
  exact (mul_le_mul_of_nonneg_left he hd.le).trans_eq (by unfold D; ring)

def bottom (h M : ℝ) (j : ℕ) (w : Bits n) :=
  live (1/4) h w ∧ level w j < -M ∧ ∀ i ≤ n, level w j ≤ level w i

lemma bottom_bound (hi : i ≤ n) (h M : ℝ) :
    prob slope (bottom h M i (n := n)) ≤
      prob slope (low h M (n := i)) * stay slope 1 0 (n-i) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  apply prob_blocks slope_bias _ (Above slope 1 0)
  intro u v hw
  obtain ⟨hl,he,hm⟩ := hw
  rw [level_left u v le_rfl] at he hm
  refine ⟨⟨(live_append.mp hl).1,he⟩,?_⟩
  intro j hj
  change 0 ≤ 0 + level v j
  have ht := hm (i+j) (by omega)
  rw [level_right u v hj] at ht
  linarith

end
end Collatz.Weights
