module

public import Collatz.Polynomial.Main

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

variable {f : R[X]} {a x : R} {z b r : ℝ} {k n t c e K : ℕ}

lemma moment_sum (z : ℝ) (n : ℕ) : ∑ w : Bits n, z ^ count w = (1+z)^n := by
  induction n with
  | zero =>
    have hc (w : Bits 0) : count w = 0 := Nat.eq_zero_of_le_zero (count_le w)
    simp [hc]
  | succ n ih =>
    have hs (F : Bits (n+1) → ℝ) :
        ∑ w, F w = (∑ w : Bits n, F (startBit true w)) + ∑ w : Bits n, F (startBit false w) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) F,
        Fintype.sum_prod_type,Fintype.sum_bool]
      rfl
    rw [hs]
    simp only [count_step,Bool.toNat_true,Bool.toNat_false,zero_add,pow_add,pow_one,← mul_sum,ih]
    ring

def fairLog (z : ℝ) := log ((1+z)/2)

lemma moment_nonneg (f : R[X]) (hz : 0 < z) (n : ℕ) (x : R) (t : ℕ) :
    0 ≤ momentAt f z n x t := avg_nonneg (fun _ => by positivity) _ _ _

theorem Zoom.moment_const (hz : Zoom f.eval x k n) (z : ℝ) (ht : t ≤ n) :
    momentAt f z k x t = z^weight (f.eval x) t / 2^k := by
  apply avg_const
  intro y hy
  rw [weight,weight,word_iff.mpr ((hz.maps hy).mono ht)]

theorem Zoom.moment_eq (hz : Zoom f.eval x k n) (z : ℝ) (ht : n ≤ t) :
    momentAt f z k x t =
      z^weight (f.eval x) n * ((1+z)/2)^(t-n) / 2^k := by
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le ht
  let F := fun y => z^weight y (n+L)
  have hr : Reads (n+L) F := fun _ _ ha => by simp only [F,weight,word_iff.mpr ha]
  change avg (F ∘ f.eval) _ _ _ = _
  rw [hz.avg_eq hr]
  unfold F weight
  rw [suffix_sum (fun w => z ^ count w)]
  simp only [count_append,pow_add,← mul_sum,moment_sum,Nat.add_sub_cancel_left,div_pow]
  ring

theorem Zoom.moment_exp (hz : Zoom f.eval x k n) (hp : 0 < z) (ht : n ≤ t) :
    momentAt f z k x t = exp ((weight (f.eval x) n:ℝ)*log z +
      ((t:ℝ)-n)*fairLog z - (k:ℝ)*log 2) := by
  rw [hz.moment_eq z ht,← exp_shift,exp_add,← Nat.cast_sub ht,exp_nat_mul,exp_log hp,
    exp_nat_mul,fairLog,exp_log (by positivity)]

lemma Zoom.moment_light (hz : Zoom f.eval x k n) (hp : 0 < z) (hr : r + fairLog z < 0) :
    Light r (momentAt f z k x) := by
  refine Light.of_upper (c := (weight (f.eval x) n:ℝ)*log z - n*fairLog z - k*log 2)
    (b := -fairLog z) (by linarith) (Eventually.of_forall (moment_nonneg f hp k x)) ?_
  filter_upwards [eventually_ge_atTop n] with t ht
  rw [hz.moment_exp hp ht]
  exact le_of_eq (by congr 1; ring)

lemma Zoom.moment_heavy (hz : Zoom f.eval x k n) (hp : 0 < z) (hr : 0 < r + fairLog z) :
    Heavy r (momentAt f z 0 0) := by
  have h := (trend_id.mul (fairLog z)).add_const
    ((weight (f.eval x) n:ℝ)*log z - n*fairLog z - k*log 2)
  apply Heavy.exp_lower h (by simpa using hr)
  filter_upwards [eventually_ge_atTop n] with t ht
  refine le_trans ?_ (avg_root (reads_moment f z t) (fun _ => by positivity) k x)
  change _ ≤ momentAt f z k x t
  rw [hz.moment_exp hp ht]
  exact le_of_eq (by congr 1; ring)

lemma Charts.short (hc : Charts f a K c e) (hk : K ≤ k) (i : ℕ)
    (ht : t ≤ indexDepth f a c e k) (v : ℝ) :
    (weight (f.eval (branch a k i)) t:ℝ)*v ≤
      (weight (f.eval a) t:ℝ)*v + (c+2*(e:ℝ)+1)*|v| := by
  let j := min (mult f a*k) t
  have h : j ≤ t := min_le_right _ _
  have ha := weight_bounds ((hc.centers hk i).mono (show j ≤ mult f a*k+c by
    unfold j; omega)) h
  have hb := weight_bounds (Agree.refl j (f.eval a)) h
  have hw : |(weight (f.eval (branch a k i)) t:ℝ)-weight (f.eval a) t| ≤ c + 2*(e:ℝ)+1 := by
    rw [abs_sub_le_iff]
    constructor <;> rw [sub_le_iff_le_add] <;> exact_mod_cast (by
      unfold indexDepth at ht
      unfold j at *
      omega)
  rw [add_comm,← sub_le_iff_le_add,← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

theorem moment_layers (f : R[X]) (hp : 0 < z) (K e : ℕ) (a : R) (t : ℕ) (v : ℝ) :
    HasSum (fun j => ∑ i ∈ range (2^e),
      v * momentAt f z (K+j+1+e) (branch a (K+j) i) t) (v * momentAt f z K a t) := by
  have hs := avg_shells (reads_moment f z t) (fun _ => by positivity)
    (M := (max 1 z)^t) (fun x => (pow_le_pow_left₀ hp.le (le_max_right 1 z) _).trans
      (pow_le_pow_right₀ (le_max_left 1 z) (weight_le _ _))) K e a
  simpa only [rings,momentAt,mul_sum] using hs.mul_left v

theorem Charts.moment_light (hc : Charts f a K c e) (hf : 0 < f.natDegree)
    (hp : 0 < z) (hb : Frequency (f.eval a) b)
    (hr : r + fairLog z < 0) (hx : r + b * log z < kappa f a) :
    Light r (momentAt f z K a) := by
  apply sum_charts_zero
    (G := fun k i (t : ℕ) => exp ((t:ℝ)*r) * momentAt f z (k+1+e) (branch a k i) t)
    (fun t => moment_layers f hp K e a t _)
  · exact fun k hk i => (hc.chart k hk i).moment_light hp hr
  intro i
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt (kappa_pos hf a) hx)
  obtain ⟨hu₀,hu₁⟩ := max_lt_iff.mp hu
  have hk : Trend (fun k : ℕ => ((k+1+e:ℕ):ℝ)) 1 := by
    simpa only [Nat.add_assoc] using trend_nat_add (1+e)
  have hm : (0:ℝ) < mult f a := Nat.cast_pos.mpr (mult_pos hf a)
  have hD := depth_trend f a c e
  have h1 := (((hD.mul r).add ((hc.count_trend hf hb i).mul (log z))).sub
    (hk.mul (log 2))).summable_exp (by
      have hw := mul_lt_mul_of_pos_left hx hm
      rw [kappa_mul hf] at hw
      linarith)
  have h2 := (((hD.mul u).add_const ((c+2*(e:ℝ)+1)*|log z|)).sub
    (hk.mul (log 2))).summable_exp (by
      have hw := mul_lt_mul_of_pos_left hu' hm
      rw [kappa_mul hf] at hw
      linarith)
  unfold Frequency at hb
  have h3 := ((trend_id.mul r).add (hb.mul (log z))).eventually_lt
    (trend_id.mul u) (by simpa using hu₁)
  refine ⟨_,h1.add h2,?_⟩
  filter_upwards [h3] with t ht k hk'
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (moment_nonneg f hp _ _ _))]
  have hz : Zoom f.eval (branch a k i) (k+1+e) (indexDepth f a c e k) := hc.chart k hk' i
  rcases le_total (indexDepth f a c e k) t with h|h
  · refine le_add_of_le_of_nonneg ?_ (exp_pos _).le
    rw [hz.moment_exp hp h,← exp_add,exp_le_exp]
    have ht' := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr h)) hr.le
    linarith
  refine le_add_of_nonneg_of_le (exp_pos _).le ?_
  rw [hz.moment_const z h,← exp_log hp,← exp_nat_mul,log_exp,exp_shift,← exp_add,exp_le_exp]
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) hu₀.le
  linarith [hc.short hk' i h (log z)]

def momentRates (f : R[X]) (b : R → ℝ) (z : ℝ) : Set ℝ :=
  insert (fairLog z) ((fun a => b a * log z - kappa f a) '' Critical f)

theorem largest_moment (hf : 0 < f.natDegree) (b : R → ℝ) (z : ℝ) :
    IsGreatest (momentRates f b z) (sSup (momentRates f b z)) := by
  have hs : (momentRates f b z).Finite := ((critical_finite hf).image _).insert _
  obtain ⟨x,hx,hm⟩ := hs.exists_maximal ⟨_,Set.mem_insert _ _⟩
  have h : IsGreatest (momentRates f b z) x :=
    ⟨hx,fun y hy => (le_total y x).elim id (fun e => hm hy e)⟩
  exact h.csSup_eq.symm ▸ h

theorem moment_light (hf : 0 < f.natDegree) (hp : 0 < z) {b : R → ℝ}
    (hb : ∀ a ∈ Critical f, Frequency (f.eval a) (b a))
    (hr : r < -sSup (momentRates f b z)) : Light r (momentAt f z 0 0) := by
  have hm := (largest_moment hf b z).2
  have h₀ : r + fairLog z < 0 := by linarith [hm (Set.mem_insert _ _)]
  apply subdivision (G := fun k x => Light r (momentAt f z k x))
  · intro k x y hxy hx
    have he : momentAt f z k x = momentAt f z k y :=
      funext fun _ => avg_repr (reads_moment _ _ _) hxy
    rwa [← he]
  · intro k x h1 h2
    exact (h1.add h2).congr (Eventually.of_forall fun _ =>
      (avg_split (reads_moment _ _ _) k x).symm)
  intro a
  by_cases ha : a ∈ Critical f
  · obtain ⟨K,c,e,hc⟩ := charts hf a
    have hl : b a * log z - kappa f a ≤ sSup (momentRates f b z) :=
      hm (Set.mem_insert_of_mem _ ⟨a,ha,rfl⟩)
    exact ⟨K,hc.moment_light hf hp (hb a ha) h₀ (by linarith)⟩
  obtain ⟨k,n,_,hz⟩ := regular ha
  exact ⟨k,hz.moment_light hp h₀⟩

theorem moment_heavy (hf : 0 < f.natDegree) (hp : 0 < z) {b : R → ℝ}
    (hb : ∀ a ∈ Critical f, Frequency (f.eval a) (b a))
    (hr : -sSup (momentRates f b z) < r) : Heavy r (momentAt f z 0 0) := by
  rcases (largest_moment hf b z).1 with h|⟨a,ha,h⟩
  · obtain ⟨K,c,e,hc⟩ := charts hf 0
    exact (hc.chart K le_rfl 0).moment_heavy hp (by linarith)
  obtain ⟨K,c,e,hc⟩ := charts hf a
  have hm := mult_pos hf a
  have hβ := hb a ha
  unfold Frequency at hβ
  apply Heavy.exp_lower (((hβ.mul (log z)).sub (trend_id.mul (kappa f a))).add_const
    (-log 2)) (by linarith)
  filter_upwards [(Nat.tendsto_div_const_atTop hm.ne').eventually (eventually_ge_atTop K)]
    with t hk
  let k := t/mult f a + 1
  have he : momentAt f z k a t = z^weight (f.eval a) t / 2^k := by
    apply avg_const
    intro y hy
    have hm' : t ≤ mult f a*k+c := (Nat.lt_mul_div_succ t hm).le.trans (Nat.le_add_right _ _)
    rw [weight,weight,word_iff.mpr ((hc.contact k (hk.trans (Nat.le_succ _)) y hy).mono hm')]
  refine le_trans ?_ (avg_root (reads_moment f z t) (fun _ => by positivity) k a)
  change _ ≤ momentAt f z k a t
  rw [he]
  convert mul_le_mul_of_nonneg_left (dyadic_lower hf a t) (pow_nonneg hp.le (weight (f.eval a) t)) using 1
  · rw [show ∀ A B C : ℝ, A-B+ -C=A+(-B-C) from fun _ _ _ => by ring,
      exp_add,exp_nat_mul,exp_log hp,neg_mul]
  simp [k,div_eq_mul_inv]

/-- The endpoint moment rate on the integer parameter block. In this
    statement the frequency hypothesis includes inadmissible images. -/
theorem endpoint_moment {p : ℤ[X]} (hp : Starts p) {b : R → ℝ}
    (hb : ∀ a ∈ Critical (lift2 p), Frequency ((lift2 p).eval a) (b a))
    (hz : 0 < z) :
    Tendsto (fun t : ℕ => log (moment p z t) / t) atTop
      (𝓝 (sSup (momentRates (lift2 p) b z))) := by
  have h := (log_limit (moment_light hp.nonconstant hz hb (r := ·) ·)
    (moment_heavy hp.nonconstant hz hb (r := ·) ·)).neg
  rw [neg_neg] at h
  apply h.congr'
  filter_upwards [hp.moment] with t ht
  rw [ht z,← neg_div,neg_neg]

end

end Collatz.Local
