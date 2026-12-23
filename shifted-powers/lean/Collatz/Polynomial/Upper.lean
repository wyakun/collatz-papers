module

public import Collatz.Polynomial.Domination

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

variable {K c e k t n m : ℕ} {a x : R} {f : R[X]} {q r β : ℝ}

def credit (q : ℝ) (n w : ℕ) := (n:ℝ)*log (2*(1-q)) + (w:ℝ)*oddsLog q

def charge (q : ℝ) (n w k : ℕ) := credit q n w - (k:ℝ)*log 2

lemma Zoom.upper (hz : Zoom f.eval x k n) (hn : 0 < n)
    (ht : n ≤ t) (hq : Tilt q) (d : Condition) :
    massAt f d k x t ≤ exp (-(t:ℝ)*score slope q + charge q n (weight (f.eval x) n) k) := by
  rw [hz.mass_eq hn d ht, charge, ← add_sub_assoc, ← exp_shift]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split
  · refine (suffix_upper hq ht 0 d _).trans_eq ?_
    rw [bound,linear_score hq.bias 0,credit]
    congr 1
    ring
  exact (exp_pos _).le

lemma Zoom.light (hz : Zoom f.eval x k n) (hn : 0 < n) (d : Condition) (hr : r < rate 2) :
    Light r (massAt f d k x) := by
  have h := Light.of_upper (x := massAt f d k x)
    (c := charge slope n (weight (f.eval x) n) k) hr
    (Eventually.of_forall (fun _ => massAt_nonneg _ _ _ _ _))
  apply h
  filter_upwards [eventually_ge_atTop n] with t ht
  rw [← J_square,J_score tilt_slope]
  exact hz.upper hn ht tilt_slope d

lemma Zoom.scaled_bound (hz : Zoom f.eval x k n) (hn : 0 < n) (d : Condition)
    (hq : Tilt q) (hr : r ≤ score slope q) (t : ℕ) :
    exp ((t:ℝ)*r) * massAt f d k x t ≤
      exp (charge q n (weight (f.eval x) n) k + (n:ℝ)*(r-score slope q)) +
      exp ((n:ℝ)*max r 0 - k*log 2) := by
  rcases le_total n t with ht|ht
  · refine le_add_of_le_of_nonneg ?_ (exp_pos _).le
    apply (mul_le_mul_of_nonneg_left (hz.upper hn ht hq d) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ht : (n:ℝ) ≤ t))
      (sub_nonneg.mpr hr)]
  refine le_add_of_nonneg_of_le (exp_pos _).le ?_
  apply (mul_le_mul_of_nonneg_left (massAt_le f d _ _ _) (exp_pos _).le).trans
  rw [cost_eq,← exp_add,exp_le_exp,← sub_eq_add_neg]
  exact sub_le_sub (by
    calc
      (t:ℝ)*r ≤ t*max r 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (le_max_right _ _)) le_rfl

def gain (f : R[X]) (a : R) (c e i : ℕ) (q : ℝ) (k : ℕ) :=
  charge q (indexDepth f a c e k)
    (weight (f.eval (branch a k i)) (indexDepth f a c e k)) (k+1+e)

theorem Charts.gain_trend (hc : Charts f a K c e) (hf : 0 < f.natDegree)
    (hb : Frequency (f.eval a) β) (hq : Bias q) (i : ℕ) :
    Trend (gain f a c e i q) ((mult f a:ℝ)*(score β q - kappa f a)) := by
  have H := ((depth_trend f a c e).mul (log (2*(1-q)))).add
    ((hc.count_trend hf hb i).mul (oddsLog q))
  have he := H.sub ((trend_nat_add (1+e)).mul (log 2))
  rw [linear_score hq, mul_sub, kappa_mul hf]
  convert he using 1
  · funext k
    rw [gain, charge,credit,add_assoc k]
  ring

lemma shell_tail (hf : 0 < f.natDegree) (a : R) (c e : ℕ) (hr : r < kappa f a) :
    ∃ z < 0, Trend (fun k => (indexDepth f a c e k:ℝ)*max r 0 -
      ((k+1+e:ℕ):ℝ)*log 2) z := by
  have h := (depth_trend f a c e).mul (max r 0) |>.sub ((trend_nat_add (1+e)).mul (log 2))
  have hl := mul_lt_mul_of_pos_left (max_lt hr (kappa_pos hf a))
    (Nat.cast_pos.mpr (mult_pos hf a) : (0:ℝ) < mult f a)
  rw [kappa_mul hf] at hl
  exact ⟨_,by rw [one_mul]; exact sub_neg.mpr hl,h.congr (by filter_upwards with k; rw [add_assoc k])⟩

theorem Charts.light (hc : Charts f a K c e) (hf : 0 < f.natDegree)
    (hb : Frequency (f.eval a) β) (ha : Admissible (f.eval a))
    (hr : r < sInf (values β (kappa f a))) (d : Condition) :
    Light r (massAt f d K a) := by
  have hk := kappa_pos hf a
  have hβ := hb.lower ha
  have hrk := hr.trans_le (minimum_le_cost hβ hk)
  have hr₂ : r < rate 2 := by
    obtain ⟨q,-,-,-,hm⟩ := bias_rate hβ hk
    rw [hm.csInf_eq] at hr
    exact hr.trans_le (hm.2 ⟨0,⟨le_rfl,zero_le_one⟩,at_zero β _⟩)
  obtain ⟨q,hq,-,he,hm⟩ := bias_rate hβ hk
  rw [hm.csInf_eq] at hr
  apply sum_charts_zero
    (G := fun k i (t : ℕ) => exp ((t:ℝ)*r)*massAt f d (k+1+e) (branch a k i) t)
    (fun t => scaled_layers f d K e a t _)
  · exact fun k hk i => (hc.chart k hk i).light (depth_pos _ _ _ _ _) d hr₂
  intro i
  have hu := (hc.gain_trend hf hb hq.bias i).add
    ((depth_trend f a c e).mul (r-score slope q))
  have hs := hu.summable_exp (by
    rw [← mul_add]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (mult_pos hf a)) (by linarith))
  obtain ⟨z,hz,ht⟩ := shell_tail hf a c e hrk
  refine ⟨_,hs.add (ht.summable_exp hz),Eventually.of_forall (fun t k hK => ?_)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (massAt_nonneg _ _ _ _ _))]
  exact (hc.chart k hK i).scaled_bound (depth_pos _ _ _ _ _) d hq hr.le t

theorem mass_subdivide {G : (ℕ → ℝ) → Prop} {d : Condition}
    (hadd : ∀ {u v : ℕ → ℝ}, G u → G v → G (fun t => u t + v t))
    (hlocal : ∀ x, ∃ k, G (massAt f d k x)) :
    G (massAt f d 0 0) := by
  apply subdivision (G := fun k x => G (massAt f d k x)) _ _ hlocal
  · intro k x y hxy hx
    have he : massAt f d k x = massAt f d k y :=
      funext fun _ => avg_repr (reads_poly _ _ _) hxy
    rwa [← he]
  intro k x h1 h2
  have he : massAt f d k x =
      fun t => massAt f d (k+1) x t + massAt f d (k+1) (x+2^k) t :=
    funext fun _ => avg_split (reads_poly _ _ _) k x
  rw [he]
  exact hadd h1 h2

lemma nonadmissible {f : R[X]} {a : R} (h : ¬Admissible (f.eval a)) :
    ∃ k, ∀ᶠ t in atTop, massAt f safe k a t = 0 := by
  obtain ⟨n,hn⟩ := not_forall.mp h
  exact ⟨n,(eventually_ge_atTop n).mono (fun _ ht => zero_of_failed ht hn)⟩

lemma regular {f : R[X]} {a : R} (hr : a ∉ Critical f) :
    ∃ k n, 0 < n ∧ Zoom f.eval a k n :=
  ⟨_,_,by exact Nat.add_pos_left (Nat.succ_pos _) _,
    zoom_at_regular (show f.derivative.eval a ≠ 0 from hr) (Nat.lt_succ_self _)⟩

theorem light_survival (hf : 0 < f.natDegree) {b : R → ℝ}
    (h : Frequencies f b) (hr : r < opt f b) : Light r (massAt f safe 0 0) := by
  apply mass_subdivide (fun hx hy => Light.add hx hy)
  intro a
  by_cases ha : Admissible (f.eval a)
  · by_cases hm : a ∈ Critical f
    · obtain ⟨K,c,e,hc⟩ := charts hf a
      have he : a ∈ active f := ⟨hm,ha⟩
      exact ⟨K,hc.light hf (h a he) ha (hr.trans_le (opt_le_value hf b he)) safe⟩
    obtain ⟨k,n,hn,hz⟩ := regular hm
    exact ⟨k,hz.light hn safe (hr.trans_le (opt_le_regular hf b))⟩
  obtain ⟨n,hn⟩ := nonadmissible ha
  refine ⟨n,?_⟩
  unfold Light
  apply tendsto_const_nhds.congr'
  filter_upwards [hn] with t ht
  rw [ht,mul_zero]

end

end Collatz.Local
