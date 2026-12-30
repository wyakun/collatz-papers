module

public import Energy.Shift.Graph
public import Energy.Rapid
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! Two elementary moment calculations for tilted binary words. -/

namespace Energy.Binary
noncomputable section
open Finset Real Filter Topology

theorem wt_sum (n : ℕ) : ∑ w ∈ words n, wt w = 1 := by
  induction n with
  | zero => simp [words,wt]
  | succ n ih =>
    rw [words_head]
    simp only [wt,piBit,← mul_sum,ih]
    norm_num

def boost (w : Word) : ℝ := 2^w.length / 3^count w
def shift (w : Word) : ℝ := num w / 3^count w

lemma boost_head (i : Bool) (w : Word) :
    wt (i::w) * boost (i::w) = 1/2 * (wt w * boost w) := by
  cases i <;> simp only [wt,piBit,boost,count,List.length_cons,pow_succ] <;> ring

lemma boost_sum (n : ℕ) : ∑ w ∈ words n, wt w * boost w = 1 := by
  induction n with
  | zero => simp [words,wt,boost,count]
  | succ n ih =>
    rw [words_head]
    simp only [boost_head,← mul_sum,ih]
    norm_num

lemma shift_pos (w : Word) : 0 ≤ shift w := by rw [shift]; positivity

lemma shift_even (w : Word) : wt (false::w) * shift (false::w) =
    1/4 * (wt w * shift w) := by
  simp only [wt,piBit,shift,num,count]; ring

lemma shift_odd (w : Word) : wt (true::w) * shift (true::w) =
    3/4 * (wt w * shift w) + 1/4 * (wt w * boost w) := by
  simp only [wt,piBit,shift,boost,num,count,pow_succ]
  push_cast
  ring

theorem shift_sum (n : ℕ) : ∑ w ∈ words n, wt w * shift w = (n:ℝ)/4 := by
  induction n with
  | zero => simp [words,wt,shift,num]
  | succ n ih =>
    rw [words_head]
    simp only [shift_even,shift_odd,sum_add_distrib,← mul_sum,ih,boost_sum]
    push_cast
    ring

def ratio (w : Word) : ℝ := (3^count w)^4 / 27^w.length

lemma ratio_pos (w : Word) : 0 < ratio w := by unfold ratio; positivity

lemma ratio_even (w : Word) : ratio (false::w) = (1/27)*ratio w := by
  rw [ratio,ratio,count,List.length_cons,pow_succ]; ring

lemma ratio_odd (w : Word) : ratio (true::w) = 3*ratio w := by
  rw [ratio,ratio,count,List.length_cons,pow_succ 3,pow_succ 27]; ring

def mgf (u : ℝ) : ℝ := (1/4)*(1/27:ℝ)^u + (3/4)*(3:ℝ)^u

lemma mgf_pos (u : ℝ) : 0 < mgf u := by unfold mgf; positivity

theorem exp_sum (u : ℝ) (n : ℕ) :
    ∑ w ∈ words n, wt w * (ratio w)^u = mgf u ^ n := by
  induction n with
  | zero => simp [words,wt,ratio,count]
  | succ n ih =>
    have hf (w : Word) : wt (false::w) * (ratio (false::w))^u =
        ((1/4)*(1/27:ℝ)^u)*(wt w*(ratio w)^u) := by
      rw [wt,piBit,ratio_even, Real.mul_rpow (by norm_num) (ratio_pos w).le]; ring
    have hg (w : Word) : wt (true::w) * (ratio (true::w))^u =
        ((3/4)*(3:ℝ)^u)*(wt w*(ratio w)^u) := by
      rw [wt,piBit,ratio_odd, Real.mul_rpow (by norm_num) (ratio_pos w).le]; ring
    rw [words_head,pow_succ']
    simp only [hf,hg,← mul_sum,ih]
    rw [← add_mul]
    rfl

lemma mgf_zero : mgf 0 = 1 := by norm_num [mgf]

lemma mgf_deriv : HasDerivAt mgf 0 0 := by
  have he := ((HasDerivAt.const_rpow (by norm_num : (0:ℝ) < 1/27)
    (hasDerivAt_id 0)).const_mul (1/4)).add
    ((HasDerivAt.const_rpow (by norm_num : (0:ℝ) < 3) (hasDerivAt_id 0)).const_mul (3/4))
  simp only [id,Real.rpow_zero,mul_one] at he
  change HasDerivAt mgf (1/4 * log (1/27) + 3/4 * log 3) 0 at he
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,
    show (27:ℝ) = 3^3 by norm_num,Real.log_pow] at he
  have ht : (1:ℝ)/4 * (0-↑(3:ℕ)*log 3) + 3/4 * log 3 = 0 := by push_cast; ring
  rw [ht] at he
  exact he

end
end Energy.Binary

/-! Most prefixes lie in an exponentially narrow range on the log scale,
with an arbitrarily small exponent chosen after the two path bounds. -/

namespace Energy.Binary
noncomputable section
open Finset Real Filter Topology
open scoped Classical

lemma tangent {f : ℝ → ℝ} (hd : HasDerivAt f 0 0) (h0 : f 0 = 1)
    {b : ℝ} (hb : 1 < b) : ∃ u : ℝ, 0 < u ∧ f u < b^u := by
  have he := (HasDerivAt.const_rpow (zero_lt_one.trans hb) (hasDerivAt_id (0:ℝ))).sub hd
  simp only [id,Real.rpow_zero,mul_one,sub_zero] at he
  have hu := he.tendsto_slope_zero_right.eventually (eventually_gt_nhds (Real.log_pos hb))
  have he' : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨u,hp,ht⟩ := (he'.and hu).exists
  change 0 < u⁻¹ • (b^(0+u)-f (0+u)-(b^(0:ℝ)-f 0)) at ht
  rw [smul_eq_mul,zero_add,h0,rpow_zero,sub_self,sub_zero] at ht
  exact ⟨u,hp,sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr hp.le))⟩

def Good (b : ℝ) (n : ℕ) (w : Word) : Prop :=
  ratio w ≤ b^n ∧ 1 / ratio w ≤ b^n ∧ shift w ≤ b^n

def bad (b : ℝ) (n : ℕ) : ℝ :=
  ∑ w ∈ words n, if Good b n w then 0 else wt w

lemma bad_nn (b : ℝ) (n : ℕ) : 0 ≤ bad b n := by
  refine sum_nonneg fun w _ => ?_
  split
  · exact le_rfl
  exact wt_nn w

lemma bad_one {b u v : ℝ} (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (n : ℕ) (w : Word) :
    (if Good b n w then 0 else wt w) ≤
      (wt w * (ratio w)^u / (b^u)^n + wt w * (ratio w)^(-v) / (b^v)^n) +
        wt w * shift w / b^n := by
  have hp := wt_nn w
  have ht := shift_pos w
  have hr := ratio_pos w
  have h1 : 0 ≤ wt w * (ratio w)^u / (b^u)^n := by positivity
  have h2 : 0 ≤ wt w * (ratio w)^(-v) / (b^v)^n := by positivity
  have h3 : 0 ≤ wt w * shift w / b^n := by positivity
  split
  · linarith
  rename_i h
  unfold Good at h
  rcases not_and_or.mp h with h|h
  · have he := Real.rpow_le_rpow (pow_pos hb n).le (le_of_not_ge h) hu.le
    rw [← Real.rpow_natCast_mul hb.le,mul_comm (n:ℝ),Real.rpow_mul_natCast hb.le] at he
    have h4 := (le_div_iff₀ (by positivity : 0 < (b^u)^n)).mpr
      (mul_le_mul_of_nonneg_left he hp)
    linarith
  rcases not_and_or.mp h with h|h
  · have he := Real.rpow_le_rpow (pow_pos hb n).le (le_of_not_ge h) hv.le
    rw [← Real.rpow_natCast_mul hb.le,mul_comm (n:ℝ),Real.rpow_mul_natCast hb.le,
      one_div,Real.inv_rpow hr.le,← Real.rpow_neg hr.le] at he
    have h4 := (le_div_iff₀ (by positivity : 0 < (b^v)^n)).mpr
      (mul_le_mul_of_nonneg_left he hp)
    linarith
  have h4 := (le_div_iff₀ (pow_pos hb n)).mpr
    (mul_le_mul_of_nonneg_left (le_of_not_ge h) hp)
  linarith

theorem bad_fast {b : ℝ} (hb : 1 < b) : Fast (bad b) := by
  have hp := zero_lt_one.trans hb
  have hn : HasDerivAt (fun x : ℝ => mgf (-x)) 0 0 := by
    have h : HasDerivAt mgf 0 (-id (0:ℝ)) := by simpa using mgf_deriv
    simpa only [Function.comp_def,id,zero_mul] using h.comp 0 (hasDerivAt_id (0:ℝ)).neg
  obtain ⟨u,hu,he⟩ := tangent mgf_deriv mgf_zero hb
  obtain ⟨v,hv,hg⟩ := tangent hn (by simpa using mgf_zero) hb
  have h₁ := Fast.geom (div_pos (mgf_pos _) (rpow_pos_of_pos hp u))
    ((div_lt_one (rpow_pos_of_pos hp _)).mpr he)
  have h₂ := Fast.geom (div_pos (mgf_pos _) (rpow_pos_of_pos hp v))
    ((div_lt_one (rpow_pos_of_pos hp _)).mpr hg)
  have h₃ := (Fast.geom (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hb)).linear.const_mul
    (by norm_num : (0:ℝ) ≤ 1/4)
  apply ((h₁.add h₂).add h₃).of_le
  intro n
  apply (sum_le_sum (s:=words n) (fun w _ => bad_one hp hu hv n w)).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_div,← sum_div,
    exp_sum,exp_sum,shift_sum,div_pow,div_pow,inv_pow]
  exact le_of_eq (by ring)

end
end Energy.Binary

/-! A good pair has only a small set of possible terminal constraints. -/

namespace Energy.Binary
noncomputable section
open Finset Real

variable {n : ℕ} {b : ℝ} {w v : Word}

lemma Good.bounds (hw : Good b n w) (hl : w.length = n) :
    ((3:ℝ)^count w)^4 ≤ b^n * 27^n ∧ 27^n ≤ b^n*((3:ℝ)^count w)^4 ∧
    (num w:ℝ) ≤ b^n*3^count w := by
  obtain ⟨h1,h2,h3⟩ := hw
  rw [ratio,hl] at h1 h2
  rw [one_div,inv_div] at h2
  rw [shift] at h3
  exact ⟨(div_le_iff₀ (by positivity)).mp h1,(div_le_iff₀ (by positivity)).mp h2,
    (div_le_iff₀ (by positivity)).mp h3⟩

lemma Good.compare (hb : 1 < b) (hw : Good b n w) (hv : Good b n v)
    (hl : w.length = n) (hl' : v.length = n) :
    (3:ℝ)^count w ≤ (b^n)^2 * 3^count v := by
  have hp := zero_lt_one.trans hb
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow,← pow_mul (b^n)]
  have h1 := (hw.bounds hl).1
  have h2 := (hv.bounds hl').2.1
  apply (h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hp.le _))).trans
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ hb.le) (by decide)) (by positivity)

lemma Good.fast (hb : 1 < b) (hw : Good b n w) (hl : w.length = n) :
    (2:ℝ)^n ≤ b^n*3^count w := by
  have hp := zero_lt_one.trans hb
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow,pow_right_comm]
  exact ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)^4 ≤ 27) n).trans
    (hw.bounds hl).2.1).trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (one_le_pow₀ hb.le) (by decide)) (by positivity))

lemma Good.lift (hb : 1 < b) (hw : Good b n w) (hv : Good b n v)
    (hl : w.length = n) (hl' : v.length = n) :
    (num w:ℝ) ≤ (b^n)^3 * 3^count v := by
  have hp := zero_lt_one.trans hb
  apply (hw.bounds hl).2.2.trans
  rw [pow_succ' (b^n) 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.compare hb hv hl hl') (by positivity)

lemma Good.lift2 (hb : 1 < b) (hw : Good b n w) (hl : w.length = n) :
    (2:ℝ)^n ≤ (b^n)^3 * 3^count w := by
  apply (hw.fast hb hl).trans
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ hb.le) (by decide)) (by positivity)

lemma pair_height {r : State} (hb : 1 < b) (hw : Good b n w) (hv : Good b n v)
    (hl : w.length = n) (hl' : v.length = n) (ht : Track start w v r) :
    r.a ≤ n+1 ∧ r.b ≤ n+1 ∧ |(r.c : ℝ)| ≤ 5 * (b^3)^n := by
  obtain ⟨m,ha,hd,hc⟩ := ht.formula (hl.trans hl'.symm)
  simp only [start,hl,zero_add,pow_zero,pow_one,mul_one,one_mul] at ha hd hc
  have h1 := count_le w
  have h2 := count_le v
  refine ⟨by omega,by omega,?_⟩
  have hs : (3:ℝ)^m*r.c = 2^n + 3*(num w:ℝ) - num v := by exact_mod_cast hc
  have hp : 0 < b := zero_lt_one.trans hb
  have hm : 3^(count w) ≤ (3:ℝ)^m ∨ 3^(count v) ≤ (3:ℝ)^m := by
    rcases r.prim with h|h
    · exact Or.inl (pow_le_pow_right₀ (by norm_num) (by omega))
    exact Or.inr (pow_le_pow_right₀ (by norm_num) (by omega))
  have hu : ∃ z : Word, Good b n z ∧ z.length = n ∧ 3^(count z) ≤ (3:ℝ)^m := by
    rcases hm with h|h
    · exact ⟨w,hw,hl,h⟩
    exact ⟨v,hv,hl',h⟩
  obtain ⟨z,hz,hL,hZ⟩ := hu
  have hh := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ (b^n)^3)
  have hx := (hw.lift hb hz hl hL).trans hh
  have hy := (hv.lift hb hz hl' hL).trans hh
  have h0 := (hz.lift2 hb hL).trans hh
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^m)
  rw [← abs_of_pos (by positivity : (0:ℝ)<3^m),← abs_mul,hs,abs_le,
    abs_of_pos (by positivity : (0:ℝ)<3^m),pow_right_comm b 3 n]
  constructor <;> linarith [show (0:ℝ) ≤ num w by positivity,
    show (0:ℝ) ≤ num v by positivity, show (0:ℝ) ≤ 2^n by positivity]

end
end Energy.Binary

/-! A finite rectangle containing every terminal state of a compatible
good pair. We count the exponent coordinates and the offset separately. -/

namespace Energy.Binary
noncomputable section
open Finset
open scoped Classical

def stateOf (z : ℕ × ℕ × ℤ) : State :=
  ⟨z.1 - z.2.1, z.2.1 - z.1, z.2.2, by omega⟩

def radius (b : ℝ) (n : ℕ) := ⌊5 * (b^3)^n⌋₊

def box (b : ℝ) (n : ℕ) : Finset State :=
  ((range (n+2)) ×ˢ (range (n+2)) ×ˢ
    Icc (-(radius b n : ℤ)) (radius b n : ℤ)).image stateOf

theorem box_mem {b : ℝ} {n : ℕ} {w v : Word} {r : State}
    (hb : 1 < b) (hw : Good b n w) (hv : Good b n v) (hl : w.length = n)
    (hl' : v.length = n) (ht : Track start w v r) : r ∈ box b n := by
  obtain ⟨h1,h2,h3⟩ := pair_height hb hw hv hl hl' ht
  have hh : r.c.natAbs ≤ radius b n :=
    Nat.le_floor (by simpa using h3)
  apply mem_image.mpr
  refine ⟨(r.a,r.b,r.c),?_,?_⟩
  · simp only [mem_product,mem_range,mem_Icc]
    omega
  have := r.prim
  ext <;> simp only [stateOf] <;> omega

lemma box_card {b : ℝ} (hb : 1 < b) (n : ℕ) :
    ((box b n).card:ℝ) ≤ ((n:ℝ)+2) * (((n:ℝ)+2)*(11*(b^3)^n)) := by
  have hp := zero_lt_one.trans hb
  have he : (Icc (-(radius b n : ℤ)) (radius b n : ℤ)).card = 2*radius b n+1 := by
    rw [Int.card_Icc]; omega
  unfold box
  apply (Nat.cast_le (α:=ℝ) |>.mpr (card_image_le)).trans
  rw [card_product,card_product,he,card_range]
  push_cast
  have h1 : 1 ≤ (b^3)^n := one_le_pow₀ (one_le_pow₀ hb.le)
  have h2 : (radius b n : ℝ) ≤ 5*(b^3)^n := Nat.floor_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

end
end Energy.Binary
