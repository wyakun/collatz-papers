module

public import Energy.Height

@[expose] public section

/-! Only a fixed real cutoff is passed through the row limit. -/

namespace Energy.Height
noncomputable section
open Real Filter Topology Finset

def fixed (x : ℝ) := window 0 x + ∑' n, (window (n+1) x - window n x)
def residual (x : ℝ) := fixed x - alpha*x

theorem fixed_limit (hm : Mixing) (x : ℝ) :
    Tendsto (fun n => window n x) atTop (𝓝 (fixed x)) := by
  have hs : Rapid (fun n => window (n+1) x - window n x) := by
    apply (Rapid.mul_left hm (2*exp x)).of_le
    intro n
    exact (adjacent_capped _ (exp_pos x).le n).trans (le_abs_self _)
  have hh := hs.summable.hasSum.tendsto_sum_nat.const_add (window 0 x)
  change Tendsto _ _ (𝓝 (fixed x)) at hh
  apply hh.congr
  intro n
  rw [sum_range_sub (fun i => window i x)]
  ring

theorem fixed_mono (hm : Mixing) : Monotone fixed := by
  intro x y h
  exact le_of_tendsto_of_tendsto (fixed_limit hm x) (fixed_limit hm y)
    (Eventually.of_forall fun n => window_mono n h)

def lap (f : ℝ → ℝ) (x : ℝ) := 4*f x - f (x+a) - 3*f (x-b)

lemma lap_sub (f g : ℝ → ℝ) (x : ℝ) :
    lap (fun y => f y - g y) x = lap f x - lap g x := by
  unfold lap; ring

lemma affine_lap (x : ℝ) : lap (fun t => alpha*t) x = 3*slope := by
  have he := alpha_drift
  rw [drift_eq] at he
  unfold lap; linarith

lemma charge_limit (hm : Mixing) (hp : PairMoment) (x : ℝ) :
    Tendsto (fun n => charge n x) atTop (𝓝 (-lap residual x)) := by
  have h0 := (increments_limit hm hp).const_mul 3
  have h1 := (((fixed_limit hm x).comp (tendsto_add_atTop_nat 1)).const_mul 4).sub
    ((fixed_limit hm (x+a)).comp (tendsto_add_atTop_nat 1))
  have h2 := h1.sub ((fixed_limit hm (x-b)).const_mul 3)
  have he := h0.sub h2
  have hs : -lap residual x = 3*slope - lap fixed x := by
    unfold residual
    rw [lap_sub,affine_lap]
    ring
  rw [hs]
  apply he.congr
  intro n
  simp only [Function.comp_apply]
  have h := excess_balance n x
  unfold excess at h
  rw [increment]
  linarith

theorem lap_decay (hm : Mixing) (hp : PairMoment) :
    ∃ u : ℝ, 0 < u ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ x →
      |lap residual x| ≤ C * exp (-(u*x)) := by
  obtain ⟨u,hu,C,hC,h⟩ := charge_decay hp
  refine ⟨u,hu,C,hC,fun x hx => ?_⟩
  have hl := charge_limit hm hp x
  have hn := ge_of_tendsto hl (Eventually.of_forall (fun n => charge_nn n x))
  rw [abs_of_nonpos (by linarith : lap residual x ≤ 0)]
  exact le_of_tendsto hl (Eventually.of_forall fun n => h n x hx)

theorem lap_limit (hm : Mixing) (hp : PairMoment) : Tendsto (lap residual) atTop (𝓝 0) := by
  obtain ⟨u,hu,C,_,h⟩ := lap_decay hm hp
  have ht := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hu))).const_mul C
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun x => abs_nonneg _) ((eventually_ge_atTop 0).mono h)

end
end Energy.Height

/-! A one-sided maximum principle on a half-line. The strict linear
perturbation has the correct sign because the drift is positive. -/

namespace Energy.Height
noncomputable section
open Filter Topology Real

lemma strict_cap {f : ℝ → ℝ} {A C y r : ℝ} (hr : 0 < r)
    (hC : ∀ t, y-b ≤ t → f t ≤ C)
    (hA : ∀ t, y-b ≤ t → t ≤ y → f t ≤ A)
    (hl : ∀ t, y ≤ t → lap f t ≤ 0) (t : ℝ) (ht : y ≤ t) :
    f t ≤ A + r*(t-(y-b)) := by
  let g (x : ℝ) := f x - r*(x-(y-b))
  let S := g '' Set.Ici (y-b)
  have hne : S.Nonempty := ⟨g (y-b),y-b,le_rfl,rfl⟩
  have hb : BddAbove S := by
    refine ⟨C,?_⟩
    rintro z ⟨x,hx,rfl⟩
    exact (sub_le_self _ (mul_nonneg hr.le (sub_nonneg.mpr hx))).trans (hC x hx)
  have he (x : ℝ) (hx : y-b ≤ x) : g x ≤ sSup S :=
    le_csSup hb ⟨x,hx,rfl⟩
  have hm : sSup S ≤ max A (sSup S - 3*drift*r/4) := by
    refine csSup_le hne ?_
    rintro z ⟨x,hx,rfl⟩
    change y-b ≤ x at hx
    rcases le_total x y with h|h
    · exact le_max_of_le_left ((sub_le_self _ (mul_nonneg hr.le
        (sub_nonneg.mpr hx))).trans (hA x hx h))
    apply le_max_of_le_right
    have h1 := he (x+a) (by linarith [a_pos])
    have h2 := he (x-b) (by linarith)
    have h3 := hl x h
    unfold g at h1 h2 ⊢
    rw [drift_eq]
    unfold lap at h3
    linarith
  have hu : sSup S ≤ A := (le_max_iff.mp hm).resolve_right
    (sub_lt_self _ (by have := drift_pos; positivity)).not_ge
  exact sub_le_iff_le_add.mp ((he t (by linarith [b_pos])).trans hu)

theorem half_line {f : ℝ → ℝ} {A C y : ℝ}
    (hC : ∀ t, y-b ≤ t → f t ≤ C)
    (hA : ∀ t, y-b ≤ t → t ≤ y → f t ≤ A)
    (hl : ∀ t, y ≤ t → lap f t ≤ 0) (t : ℝ) (ht : y ≤ t) : f t ≤ A := by
  have hu : Tendsto (fun r : ℝ => A + r*(t-(y-b))) (𝓝[>] 0) (𝓝 A) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h.mul_const (t-(y-b))).const_add A
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact ge_of_tendsto hu (he.mono fun _ h => strict_cap h hC hA hl t ht)

theorem residual_sign (hm : Mixing) (hp : PairMoment) (x : ℝ) : lap residual x ≤ 0 :=
  neg_nonneg.mp (ge_of_tendsto (charge_limit hm hp x)
    (Eventually.of_forall fun n => charge_nn n x))

end
end Energy.Height

/-! Bounded remainder for the stationary clipped moment. The exponential
mode is harmonic. The L¹ approximation by any one finite row excludes it. -/

namespace Energy.Height
noncomputable section
open Real Filter Topology

lemma fixed_nn (hm : Mixing) (x : ℝ) : 0 ≤ fixed x :=
  ge_of_tendsto (fixed_limit hm x) (Eventually.of_forall fun n => window_nn n x)

lemma fixed_bound (hm : Mixing) (n : ℕ) (x : ℝ) :
    |fixed x - window n x| ≤ 2*exp x*tail oscill n := by
  apply le_of_tendsto (((fixed_limit hm x).sub_const (window n x)).abs)
  filter_upwards [eventually_ge_atTop n] with m h
  have hlev : Level n (fun i => capped (exp x) (rho n i)) :=
    fun i => congrArg (capped _) (rho_periodic n i)
  rw [window,window,cappedMean,cappedMean,← rowMean_stable h hlev,← mean_sub]
  apply (abs_mean _ _).trans
  apply (mean_le _ (fun i => cap_lip (exp_pos x).le (rho_nonneg m i) (rho_nonneg n i))).trans
  rw [mean_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact mul_le_mul_of_nonneg_left ((oscill_block n k).trans (Rapid.sum_block hm n k)) (by positivity)

lemma no_exponential (hm : Mixing) (hp : PairMoment) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ x, -b ≤ x → |residual x| - ε*exp x ≤ C := by
  have ha := alpha_pos hm hp
  obtain ⟨n,hn⟩ := ((Rapid.absoluteTail hm).tends.eventually_lt_const (half_pos he)).exists
  let t := ε/(2*alpha)
  have ht : 0 < t := by unfold t; positivity
  have ht' : alpha*t = ε/2 := by unfold t; field_simp
  refine ⟨collision n + alpha*b + |alpha*log t|, fun x hx => ?_⟩
  have hw : window n x ≤ collision n :=
    mean_le n (f := fun i => capped (exp x) (rho n i)) (fun _ => min_le_left _ _)
  have he' := (abs_le.mp (fixed_bound hm n x)).2
  have h1 := Real.add_one_le_exp (x+log t)
  rw [Real.exp_add,Real.exp_log ht] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h4 := congrArg (· * exp x) ht'
  rw [residual,sub_le_iff_le_add,abs_le]
  constructor
  · linarith [fixed_nn hm x,collision_one_le n,mul_le_mul_of_nonneg_left hx ha.le,
      neg_le_abs (alpha*log t),mul_nonneg ha.le b_pos.le,
      mul_nonneg he.le (exp_pos x).le]
  linarith [abs_nonneg (alpha*log t),mul_le_mul_of_nonneg_left hx ha.le,mul_le_mul_of_nonneg_left hn.le (exp_pos x).le]

lemma abs_lap (f : ℝ → ℝ) (x : ℝ) : lap (fun t => |f t|) x ≤ |lap f x| := by
  have h := (abs_add_le (lap f x) (f (x+a) + 3*f (x-b))).trans
    (add_le_add le_rfl (abs_add_le _ _))
  rw [show lap f x + (f (x+a) + 3*f (x-b)) = 4*f x by unfold lap; ring,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 3)] at h
  rw [lap]; linarith

lemma exp_harmonic (x : ℝ) : lap exp x = 0 := by
  rw [lap,a,b,Real.exp_add,Real.exp_sub,Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
  ring

theorem bounded_residual (hm : Mixing) (hp : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ x → |residual x| ≤ C := by
  obtain ⟨u,hu,D,hD,hd⟩ := lap_decay hm hp
  have hμ := drift_pos
  have ha := alpha_pos hm hp
  let P := D / (3*drift*u)
  have hP : 0 ≤ P := by unfold P; positivity
  have hP' : P*(3*drift*u) = D := div_mul_cancel₀ _ (by positivity)
  let K := 1+alpha*b+P*wall u (-b)
  refine ⟨K,by have := wall_nn u (-b); have := b_pos; unfold K; positivity,fun x hx => ?_⟩
  have he (ε : ℝ) (hε : 0 < ε) : |residual x| ≤ K + ε*exp x := by
    let f (t : ℝ) := |residual t| + P*wall u t - ε*exp t
    obtain ⟨M,hM⟩ := no_exponential hm hp hε
    have hC (t : ℝ) (ht : 0-b ≤ t) : f t ≤ M + P*wall u (-b) := by
      rw [zero_sub] at ht
      unfold f
      linarith [hM t ht,mul_le_mul_of_nonneg_left (wall_mono hu ht) hP]
    have hA (t : ℝ) (ht : 0-b ≤ t) (h0 : t ≤ 0) : f t ≤ K := by
      rw [zero_sub] at ht
      have hf : fixed t ≤ 1 := le_of_tendsto (fixed_limit hm t) (Eventually.of_forall
        fun n => (window_le n t).trans (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr h0)))
      have hv : 0 ≤ residual t := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
        ha.le h0).trans (fixed_nn hm _))
      unfold f K
      rw [abs_of_nonneg hv,residual]
      linarith [mul_le_mul_of_nonneg_left ht ha.le,mul_nonneg hε.le (exp_pos t).le,
        mul_le_mul_of_nonneg_left (wall_mono hu ht) hP]
    have hL (t : ℝ) (ht : 0 ≤ t) : lap f t ≤ 0 := by
      have h1 := (abs_lap residual t).trans (hd _ ht)
      change _ ≤ D*wall u t at h1
      have h2 := mul_le_mul_of_nonneg_left (wall_balance u t) hP
      rw [← mul_assoc P (3*drift*u),hP'] at h2
      have h3 := congrArg (ε * ·) (exp_harmonic t)
      unfold lap at h1 h3 ⊢
      unfold f
      linarith only [h1,h2,h3]
    have h := half_line hC hA hL x hx
    unfold f at h
    linarith [mul_nonneg hP (wall_nn u x)]
  have hr : Tendsto (fun ε : ℝ => K + ε*exp x) (𝓝[>] 0) (𝓝 K) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h.mul_const (exp x)).const_add K
  exact ge_of_tendsto hr ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).mono he)

end
end Energy.Height
