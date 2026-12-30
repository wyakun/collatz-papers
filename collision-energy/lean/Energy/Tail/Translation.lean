module

public import Energy.Tail.Bounds
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

@[expose] public section

/-! A maximum sequence for an asymptotically harmonic function
propagates to both of the translated points. -/

namespace Energy.Height
noncomputable section
open Filter Topology

def shiftDiff (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+s) - f x

def Harmonic (f : ℝ → ℝ) : Prop := Tendsto (lap f) atTop (𝓝 0)

lemma shift_top (d : ℝ) : Tendsto (fun x : ℝ => x+d) atTop atTop :=
  tendsto_atTop_add_const_right _ d tendsto_id

lemma Harmonic.diff {f : ℝ → ℝ} (h : Harmonic f) (s : ℝ) :
    Harmonic (shiftDiff s f) := by
  unfold Harmonic at *
  have ht := (h.comp (shift_top s)).sub h
  rw [sub_zero] at ht
  apply ht.congr
  intro x
  simp only [Function.comp_apply,lap,shiftDiff]
  rw [add_right_comm x s a,show x+s-b=x-b+s by ring]
  ring

lemma Harmonic.negative {f : ℝ → ℝ} (h : Harmonic f) :
    Harmonic (fun t => -f t) := by
  unfold Harmonic at *
  have ht := h.neg
  rw [neg_zero] at ht
  apply ht.congr
  intro x
  unfold lap; ring

def Summit (f : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  Tendsto x atTop atTop ∧ Tendsto (fun n => f (x n)) atTop (𝓝 (limsup f atTop))

theorem Summit.step {f : ℝ → ℝ} {x : ℕ → ℝ}
    (h : Summit f x) (hb : IsBoundedUnder (· ≤ ·) atTop f) (hl : Harmonic f)
    (s : ℝ) (hs : s=a ∨ s= -b) : Summit f (fun n => x n+s) := by
  let M := limsup f atTop
  have hz := tendsto_atTop_add_const_right _ s h.1
  refine ⟨hz,tendsto_order.mpr ⟨?_,fun y hy =>
    hz.eventually (eventually_lt_of_limsup_lt hy hb)⟩⟩
  intro y hy
  change y < M at hy
  let ε := (M-y)/10
  have hp : 0 < ε := by unfold ε; linarith
  have ht : ∀ᶠ u : ℝ in atTop, f u < M+ε :=
    eventually_lt_of_limsup_lt (show M < M+ε by linarith) hb
  have hu := (tendsto_atTop_add_const_right _ a h.1).eventually ht
  have hv := (tendsto_atTop_add_const_right _ (-b) h.1).eventually ht
  have hm := h.2.eventually_const_lt (show M-ε < M by linarith)
  have hw := (show Tendsto (lap f) atTop (𝓝 0) from hl).comp h.1
  filter_upwards [hu,hv,hm,hw.eventually_lt_const hp] with n ha hb' hc hd
  change lap f (x n) < ε at hd
  change M-ε < f (x n) at hc
  unfold lap at hd
  rw [sub_eq_add_neg (x n)] at hd
  rcases hs with rfl|rfl <;> dsimp only [ε] at * <;> linarith

end
end Energy.Height

/-! A bounded primitive forces the common-step difference to vanish.
N translates give N nearly maximal consecutive differences. -/

namespace Energy.Height
noncomputable section
open Filter Topology Finset

def EventuallyBounded (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, |f x| ≤ C

variable {f : ℝ → ℝ} {x : ℕ → ℝ}

lemma EventuallyBounded.neg (h : EventuallyBounded f) : EventuallyBounded (fun x => -f x) := by
  simpa only [EventuallyBounded,abs_neg] using h

lemma EventuallyBounded.bounds (h : EventuallyBounded f) (s : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (shiftDiff s f) ∧
    IsBoundedUnder (· ≥ ·) atTop (shiftDiff s f) := by
  obtain ⟨C,hC⟩ := h
  have hh : ∀ᶠ t : ℝ in atTop, |shiftDiff s f t| ≤ 2*C := by
    filter_upwards [hC,(shift_top s).eventually hC] with t h1 h2
    apply (abs_sub _ _).trans
    linarith
  exact ⟨⟨2*C,hh.mono fun _ h => (abs_le.mp h).2⟩,⟨-(2*C),hh.mono fun _ h => (abs_le.mp h).1⟩⟩

lemma Summit.iterate (h : Summit f x) (hb : IsBoundedUnder (· ≤ ·) atTop f)
    (hl : Harmonic f) (s : ℝ) (hs : s = a ∨ s = -b) (N : ℕ) :
    Summit f (fun n => x n + N*s) := by
  induction N with
  | zero => simpa
  | succ N ih =>
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using ih.step hb hl s hs

lemma Summit.chain (h : Summit (shiftDiff (a+b) f) x)
    (hb : IsBoundedUnder (· ≤ ·) atTop (shiftDiff (a+b) f))
    (hl : Harmonic (shiftDiff (a+b) f)) (N : ℕ) :
    Tendsto (fun n => f (x n + N*a) - f (x n - N*b)) atTop
      (𝓝 (N * limsup (shiftDiff (a+b) f) atTop)) := by
  let y (n k : ℕ) := x n - N*b + k*(a+b)
  have he (k : ℕ) (hk : k ∈ range N) :
      Summit (shiftDiff (a+b) f) (fun n => y n k) := by
    have hw := h.iterate hb hl a (Or.inl rfl) k
    have hy := hw.iterate hb hl (-b) (Or.inr rfl) (N-k)
    have hq : (fun n => x n + k*a + (N-k:ℕ)*(-b)) = fun n => y n k := by
      funext n
      rw [Nat.cast_sub (mem_range.mp hk).le]
      unfold y; ring
    rwa [← hq]
  have ht := tendsto_finsetSum (range N) (fun k hk => (he k hk).2)
  simp only [sum_const,card_range,nsmul_eq_mul] at ht
  apply ht.congr
  intro n
  have hs (k : ℕ) : shiftDiff (a+b) f (y n k) = f (y n (k+1)) - f (y n k) := by
    rw [shiftDiff,show y n (k+1) = y n k + (a+b) by unfold y;push_cast;ring]
  simp only [hs,sum_range_sub (fun k => f (y n k))]
  rw [show y n N = x n+N*a by unfold y;ring,show y n 0 = x n-N*b by simp [y]]

theorem jump_upper (hf : EventuallyBounded f) (hl : Harmonic f) :
    limsup (shiftDiff (a+b) f) atTop ≤ 0 := by
  obtain ⟨hu,hd⟩ := hf.bounds (a+b)
  obtain ⟨x,he,hx⟩ := exists_seq_tendsto_limsup hd.isCoboundedUnder_le hu
  have hs : Summit (shiftDiff (a+b) f) x := ⟨hx,he⟩
  obtain ⟨C,hC⟩ := hf
  by_contra! h
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/limsup (shiftDiff (a+b) f) atTop)
  apply ((div_lt_iff₀ h).mp hN).not_ge
  apply le_of_tendsto (hs.chain hu (hl.diff _) N)
  filter_upwards [(tendsto_atTop_add_const_right _ ((N:ℝ)*a) hx).eventually hC,
    (tendsto_atTop_add_const_right _ (-((N:ℝ)*b)) hx).eventually hC] with n h1 h2
  rw [← sub_eq_add_neg] at h2
  linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]

theorem jump_limit (hf : EventuallyBounded f) (hl : Harmonic f) :
    Tendsto (shiftDiff (a+b) f) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    have hh := eventually_lt_of_limsup_lt
      ((jump_upper hf.neg hl.negative).trans_lt (neg_pos.mpr hy)) (hf.neg.bounds _).1
    filter_upwards [hh] with x hx
    unfold shiftDiff at *
    linarith
  intro y hy
  exact eventually_lt_of_limsup_lt ((jump_upper hf hl).trans_lt hy) (hf.bounds _).1

end
end Energy.Height

/-! There is no arithmetic period in the real logarithmic coordinate. -/

namespace Energy.Height
noncomputable section
open Filter Topology Real

lemma irrational_ratio : Irrational (log 2 / log 3) := by
  rintro ⟨r,hr⟩
  have h2 : 0 < log 2 := a_pos
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def] at hr
  have hh := (div_eq_div_iff hd.ne' h3.ne').mp hr
  have hn : 0 < (r.num:ℝ) := pos_of_mul_pos_left (hh.symm ▸ mul_pos h2 hd) h3.le
  let k := r.num.toNat
  have hk : (k:ℝ) = (r.num:ℝ) := by
    have h : 0 < r.num := by exact_mod_cast hn
    exact_mod_cast (Int.toNat_of_nonneg h.le)
  have he : (3:ℝ)^k = 2^r.den := by
    apply Real.log_injOn_pos (show 0 < (3:ℝ)^k by positivity)
      (show 0 < (2:ℝ)^r.den by positivity)
    rw [Real.log_pow,Real.log_pow,hk]
    linarith
  have h' : (3:ℕ)^k = 2^r.den := by exact_mod_cast he
  have hu : 3^k ≡ 1 [MOD 2] := by
    simpa using (show 3 ≡ 1 [MOD 2] by decide).pow k
  rw [h'] at hu
  have : 2^r.den % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ r.den_pos.ne')
  unfold Nat.ModEq at hu
  omega

lemma full_step : a+b = log 3 := by
  rw [a,b,Real.log_div (by norm_num) (by norm_num)]
  ring

def asymPeriods (f : ℝ → ℝ) : AddSubgroup ℝ where
  carrier := {s | Tendsto (shiftDiff s f) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (shiftDiff 0 f) atTop (𝓝 0)
    unfold shiftDiff
    simp
  add_mem' := by
    intro s t h g
    change Tendsto (shiftDiff s f) atTop (𝓝 0) at h
    change Tendsto (shiftDiff t f) atTop (𝓝 0) at g
    have ht := (g.comp (shift_top s)).add h
    rw [add_zero] at ht
    apply ht.congr
    intro x
    simp only [Function.comp_apply,shiftDiff,add_assoc]
    ring
  neg_mem' := by
    intro s h
    change Tendsto (shiftDiff s f) atTop (𝓝 0) at h
    have ht := (h.comp (shift_top (-s))).neg
    rw [neg_zero] at ht
    apply ht.congr
    intro x
    simp [shiftDiff]

lemma asym_dense {f : ℝ → ℝ} (ha : a ∈ asymPeriods f) (hb : a+b ∈ asymPeriods f) :
    Dense (asymPeriods f : Set ℝ) := by
  have hh : Dense (AddSubgroup.closure {a,a+b} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff,full_step]
    exact irrational_ratio
  apply hh.mono
  change AddSubgroup.closure {a,a+b} ≤ asymPeriods f
  rw [AddSubgroup.closure_le]
  exact Set.pair_subset_iff.mpr ⟨ha,hb⟩

end
end Energy.Height

/-! From two steps to arbitrary fixed translates by monotonicity. -/

namespace Energy.Height
noncomputable section
open Filter Topology Real

lemma dense_steps (hm : Mixing) (hp : PairMoment) :
    Dense (asymPeriods residual : Set ℝ) := by
  obtain ⟨C,_,h⟩ := bounded_residual hm hp
  have hb : EventuallyBounded residual := ⟨C,(eventually_ge_atTop 0).mono h⟩
  have hl := lap_limit hm hp
  have hs := jump_limit hb hl
  apply asym_dense _ hs
  have ht := hs.comp (shift_top (-b))
  have h1 := ((ht.const_mul 3).sub hl).div_const 4
  rw [mul_zero,sub_zero,zero_div] at h1
  apply h1.congr
  intro x
  simp only [Function.comp_apply,shiftDiff,lap,sub_eq_add_neg]
  rw [show x + -b + (a+b) = x+a by ring]
  ring

theorem fixed_difference (hm : Mixing) (hp : PairMoment) (s : ℝ) :
    Tendsto (shiftDiff s fixed) atTop (𝓝 (alpha*s)) := by
  have hd := dense_steps hm hp
  have ha := alpha_pos hm hp
  have hh (t : ℝ) (ht : t ∈ asymPeriods residual) :
      Tendsto (shiftDiff t fixed) atTop (𝓝 (alpha*t)) := by
    change Tendsto (shiftDiff t residual) atTop (𝓝 0) at ht
    have he := ht.add_const (alpha*t)
    rw [zero_add] at he
    apply he.congr
    intro x
    unfold shiftDiff residual
    ring
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨t,ht,h1,h2⟩ := hd.exists_between ((div_lt_iff₀' ha).mpr hy)
    filter_upwards [(hh t ht).eventually_const_lt ((div_lt_iff₀' ha).mp h1)] with x hx
    exact hx.trans_le (sub_le_sub (fixed_mono hm (by linarith : x+t ≤ x+s)) le_rfl)
  intro y hy
  obtain ⟨t,ht,h1,h2⟩ := hd.exists_between ((lt_div_iff₀' ha).mpr hy)
  filter_upwards [(hh t ht).eventually_lt_const ((lt_div_iff₀' ha).mp h2)] with x hx
  exact lt_of_le_of_lt (sub_le_sub (fixed_mono hm (by linarith : x+s ≤ x+t)) le_rfl) hx

end
end Energy.Height
