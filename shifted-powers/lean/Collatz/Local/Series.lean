module

public import Collatz.Local.Integer

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open SquareProfile SquareProfile.Condition
variable {n k t K c e i : ℕ} {a x : R} {f : R[X]}

def rings (F : R → ℝ) (t e : ℕ) (a : R) (k : ℕ) :=
  ∑ i ∈ range (2^e), avg F t (k+1+e) (branch a k i)

lemma rings_eq {F : R → ℝ} (h : Reads t F) (a : R) (e k : ℕ) :
    rings F t e a k = avg F t k a - avg F t (k+1) a := by
  rw [avg_split h,add_sub_cancel_left,avg_layer h (k+1) (a+2^k) e]
  rfl

lemma sum_rings {F : R → ℝ} (h : Reads t F) (K e : ℕ) (a : R) (N : ℕ) :
    ∑ k ∈ range N, rings F t e a (K+k) = avg F t K a - avg F t (K+N) a := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,rings_eq h,← Nat.add_assoc K N 1]
    ring

theorem avg_shells {F : R → ℝ} {M : ℝ} (h : Reads t F) (hp : ∀ x, 0 ≤ F x)
    (hM : ∀ x, F x ≤ M) (K e : ℕ) (a : R) :
    HasSum (fun k => rings F t e a (K+k)) (avg F t K a) := by
  have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (M / 2^K)
  rw [mul_zero] at hb
  have ht : Tendsto (fun k => avg F t (K+k) a) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => avg_nonneg hp _ _ _)
    intro k
    exact (avg_le hM _ _ _).trans_eq (by dsimp; rw [pow_add,div_pow,one_pow]; ring)
  rw [hasSum_iff_tendsto_nat_of_nonneg (f := fun k => rings F t e a (K+k))
    (fun _ => sum_nonneg (fun i _ => avg_nonneg hp _ _ _))]
  simp_rw [sum_rings h]
  simpa only [sub_zero] using ht.const_sub (avg F t K a)

def layer (f : R[X]) (d : Condition) (e : ℕ) (a : R) (k t : ℕ) :=
  ∑ i ∈ range (2^e), massAt f d (k+1+e) (branch a k i) t

theorem layers (f : R[X]) (d : Condition) (K e : ℕ) (a : R) (t : ℕ) :
    HasSum (fun k => layer f d e a (K+k) t) (massAt f d K a t) :=
  avg_shells (reads_poly _ _ _) (fun y => obs_nonneg d t (f.eval y))
    (M := 1) (fun y => show obs d t (f.eval y) ≤ 1 by unfold obs; split <;> norm_num) K e a

lemma layer_nonneg (f : R[X]) (d : Condition) (e : ℕ) (a : R) (k t : ℕ) :
    0 ≤ layer f d e a k t := sum_nonneg (fun _ _ => massAt_nonneg _ _ _ _ _)

lemma layer_bound (f : R[X]) (d : Condition) (e : ℕ) (a : R) (k t : ℕ) :
    layer f d e a k t ≤ 1/2^(k+1) := by
  unfold layer
  refine (sum_le_sum (fun i _ => massAt_le _ _ _ _ _)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul, pow_add]
  push_cast
  field_simp

lemma layer_sub (f : R[X]) (d : Condition) (e : ℕ) (a : R) (k t : ℕ) :
    layer f d e a k t = massAt f d k a t - massAt f d (k+1) a t :=
  rings_eq (reads_poly _ _ _) a e k

def regularSet (f : R[X]) : Set R :=
  {x | x ∉ Critical f ∧ Admissible (f.eval x)}

def active (f : R[X]) : Set R :=
  {x | x ∈ Critical f ∧ Admissible (f.eval x)}

lemma active_finite (hf : 0 < f.natDegree) : (active f).Finite :=
  (critical_finite hf).subset fun _ h => h.1

def indexDepth (f : R[X]) (a : R) (c e k : ℕ) := mult f a*k + (c+2*e+1)

lemma depth_pos (f : R[X]) (a : R) (c e k : ℕ) : 0 < indexDepth f a c e k := by
  unfold indexDepth
  omega

theorem Charts.none (hc : Charts f a K c e) (hr : ¬(regularSet f).Nonempty)
    (hk : K ≤ k) (ht : indexDepth f a c e k ≤ t) :
    layer f safe e a k t = 0 := by
  apply sum_eq_zero
  intro i _
  rw [(hc.chart k hk i).mass_eq (depth_pos _ _ _ _ _) safe ht,ite_eq_right,zero_div]
  intro h
  obtain ⟨y,hy,hg⟩ := (hc.chart k hk i).extend (h rfl)
  exact hr ⟨y,hc.regular k hk i y hy,hg⟩

lemma Charts.centers (hc : Charts f a K c e) (hk : K ≤ k) (i : ℕ) :
    Agree (mult f a*k+c) (f.eval (branch a k i)) (f.eval a) := by
  apply hc.contact k hk
  rw [branch_eq]
  exact agree_add _ _ _

lemma Charts.counts (hc : Charts f a K c e) (hk : K ≤ k) (i : ℕ) :
    let v := weight (f.eval a) (mult f a*k)
    let w := weight (f.eval (branch a k i)) (indexDepth f a c e k)
    v ≤ w ∧ w ≤ v + (c+2*e+1) := by
  have h := weight_bounds ((hc.centers hk i).mono (Nat.le_add_right _ _))
    (Nat.le_add_right _ (c+2*e+1))
  simpa only [indexDepth,Nat.add_sub_cancel_left] using h

theorem Charts.deep (hc : Charts f a K c e) (hk : K ≤ k) (ht : t ≤ mult f a*k) :
    massAt f safe k a t = obs safe t (f.eval a) / 2^k :=
  avg_const (fun y hy => reads_obs safe t ((hc.contact k hk y hy).mono
    (by omega : t ≤ mult f a*k+c))) _

theorem Charts.empty_upper (hc : Charts f a K c e) (hr : ¬(regularSet f).Nonempty)
    (hk : K ≤ k) (ht : indexDepth f a c e k ≤ t) :
    massAt f safe K a t ≤ 1/2^k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  have he := sum_rings (reads_poly f safe t) K e a l
  have hz : ∑ j ∈ range l, layer f safe e a (K+j) t = 0 := by
    apply sum_eq_zero
    intro j hj
    exact hc.none hr (by omega) (le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (mem_range.mp hj).le K)) _) ht)
  change ∑ j ∈ range l, layer f safe e a (K+j) t =
    massAt f safe K a t - massAt f safe (K+l) a t at he
  rw [hz,eq_comm,sub_eq_zero] at he
  exact he.le.trans (massAt_le _ _ _ _ _)

end

end Collatz.Local
