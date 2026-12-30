module

public import Energy.Height
public import Energy.Gaussian.Residual

@[expose] public section

/-! The continuous approximation and the exact operation on consecutive rows. -/

namespace Energy.Edge
open Real Height Gaussian
noncomputable section

def loc (n : ℕ) (x : ℝ) : ℝ := (x-drift*n)/sigma
def coord (n : ℕ) (x : ℝ) : ℝ := loc n x / √(n:ℝ)
def unit (n : ℕ) : ℝ := (√(n:ℝ))⁻¹
def amplitude := alpha * sigma

def profile (B : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  amplitude * √(n:ℝ) * psi (coord n x) + bias amplitude B (coord n x)

def op (f : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  4*f (n+1) x - f (n+1) (x+a) - 3*f n (x-b)

lemma unit_pos {n : ℕ} (h : 0 < n) : 0 < unit n := by unfold unit; positivity

lemma unit_sq (n : ℕ) : (unit n)^2 = (n:ℝ)⁻¹ := by
  rw [unit,inv_pow,sq_sqrt (Nat.cast_nonneg _)]

lemma coord_eq (n : ℕ) (x : ℝ) : coord n x = (x-drift*n)/width n := by
  rw [coord,loc,width]; ring

lemma loc_right (n : ℕ) (x : ℝ) : loc n (x+a) = loc n x + 3/2 := by
  have ha := a_pos
  unfold loc sigma
  field_simp
  ring

lemma loc_down (n : ℕ) (x : ℝ) : loc n (x-b) = loc (n+1) x - 1/2 := by
  have ha := a_pos
  unfold loc sigma
  rw [drift_eq]
  push_cast; field_simp; ring

lemma coord_right (n : ℕ) (x : ℝ) : coord n (x+a) = coord n x + 3*unit n/2 := by
  rw [coord,coord,loc_right,unit]
  ring

lemma scale_eq {n : ℕ} (hn : 0 < n) :
    dilation ((unit (n+1))^2) = √((n+1:ℕ):ℝ) / √(n:ℝ) := by
  rw [dilation,unit_sq,show 1 - ((n+1:ℕ):ℝ)⁻¹ = n/((n+1:ℕ):ℝ) by
    push_cast; field_simp; ring,Real.sqrt_div (Nat.cast_nonneg _),inv_div]

lemma coord_down {n : ℕ} (hn : 0 < n) (x : ℝ) :
    coord n (x-b) = dilation ((unit (n+1))^2)*(coord (n+1) x-unit (n+1)/2) := by
  rw [coord,coord,loc_down,scale_eq hn,unit]
  field_simp

lemma profile_step (B : ℝ) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    op (profile B) n x =
    amplitude / unit (n+1) * callChange (unit (n+1)) (coord (n+1) x) +
      biasChange amplitude B (unit (n+1)) (coord (n+1) x) := by
  have he : √((n+1:ℕ):ℝ) / dilation (unit (n+1)^2) = √(n:ℝ) := by
    rw [scale_eq hn]
    field_simp
  rw [op,profile,profile,profile,coord_right,coord_down hn,callChange,biasChange,
    stretch,show amplitude / unit (n+1) = amplitude*√((n+1:ℕ):ℝ) by rw [unit,div_inv_eq_mul]]
  generalize dilation (unit (n+1)^2) = s at *
  rw [← he]
  ring

theorem profile_defect (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ x : ℝ, |op (profile B) n x| ≤ C*unit (n+1)^3 := by
  obtain ⟨C,hC,h⟩ := cancellation amplitude B
  refine ⟨C,hC,fun n hn x => ?_⟩
  rw [profile_step B hn]
  apply h _ _ (unit_pos (by omega))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [unit_sq, inv_le_comm₀ (by positivity) (by norm_num)]
  push_cast
  linarith

end
end Energy.Edge

/-! A decaying supersolution. It absorbs an arbitrary bounded discrepancy
on a compact part of one initial row. -/

namespace Energy.Edge
open Real Height Filter Topology
noncomputable section

def kernel (t y : ℝ) : ℝ := t^(7/8:ℝ)/(5*t+y^2)

def pulse (n : ℕ) (x : ℝ) : ℝ := kernel (n+64) (loc n x)

lemma concave_ratio {t : ℝ} (ht : 64 ≤ t) :
    (t-1)^(7/8:ℝ) ≤ t^(7/8:ℝ) * (1-7/(8*t)) := by
  have hp : 0 < t := by linarith
  have he := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ -(1/t) by rw [neg_le_neg_iff,div_le_iff₀ hp]; linarith)
    (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)
  rw [show 1 + -(1/t)=(t-1)/t by field_simp;ring,
    div_rpow (by linarith) hp.le,div_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)

lemma rational_drop {t : ℝ} (ht : 64 ≤ t) (y : ℝ) :
    1/(5*t+(y+3/2)^2) + 3*(1-7/(8*t))/(5*(t-1)+(y-1/2)^2) ≤
      4/(5*t+y^2) := by
  have hp : 0 < t := by linarith
  have h1 : 0 < t-1 := by linarith
  have hq : 0 ≤ 45*t^2/8 + 9*t*y^2/4 - 213*t*y/8 - 423*t/32
      + 21*y^4/8 + 63*y^3/8 + 189*y^2/32 := by
    linarith only [mul_nonneg hp.le (sq_nonneg (y-213/16)),
      mul_nonneg (sq_nonneg y) (sq_nonneg (y+2)), mul_le_mul_of_nonneg_right ht hp.le,
      mul_le_mul_of_nonneg_right ht (sq_nonneg y),hp.le,sq_nonneg y,
      show 0 ≤ y^4 by positivity]
  field_simp
  linarith only [hq]

theorem kernel_barrier {t : ℝ} (ht : 64 ≤ t) (y : ℝ) :
    kernel t (y+3/2) + 3*kernel (t-1) (y-1/2) ≤ 4*kernel t y := by
  have hp : 0 < t := by linarith
  have h1 : 0 < t-1 := by linarith
  have h := mul_le_mul_of_nonneg_left (rational_drop ht y)
    (show 0 ≤ t^(7/8:ℝ) by positivity)
  unfold kernel
  apply le_trans _ (h.trans_eq (by ring))
  rw [mul_add,mul_one_div]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (concave_ratio ht) (by positivity :
      0 ≤ 5*(t-1)+(y-1/2)^2)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
  ring

theorem pulse_barrier (n : ℕ) (x : ℝ) : 0 ≤ op pulse n x := by
  unfold op pulse
  rw [loc_right,loc_down]
  have h := kernel_barrier (show 64 ≤ ((n+1:ℕ):ℝ)+64 by push_cast;linarith) (loc (n+1) x)
  rw [show ((n+1:ℕ):ℝ)+64-1=n+64 by push_cast;ring] at h
  linarith

theorem pulse_pos (n : ℕ) (x : ℝ) : 0 < pulse n x := by
  unfold pulse kernel
  positivity

theorem pulse_ct (n : ℕ) : Continuous (pulse n) := by
  unfold pulse kernel loc
  exact continuous_const.div (continuous_const.add
    (((continuous_id.sub continuous_const).div_const _).pow 2)) (fun _ => by positivity)

lemma pulse_explicit (n : ℕ) (x : ℝ) : pulse n x ≤ ((n:ℝ)+64)^(-(1/8):ℝ)/5 := by
  let t : ℝ := n+64
  have ht : 0 < t := by unfold t; positivity
  unfold pulse kernel
  apply le_trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ t^(7/8:ℝ))
    (by positivity : 0 < 5*t) (le_add_of_nonneg_right (sq_nonneg _)))
  rw [mul_comm (5:ℝ),← div_div,← Real.rpow_sub_one ht.ne' (7/8),
    show (7/8:ℝ)-1= -(1/8) by norm_num]

lemma pulse_bound (n : ℕ) (x : ℝ) : pulse n x ≤ ((n:ℝ)+64)^(-(1/8):ℝ) := by
  exact (pulse_explicit n x).trans (div_le_self (by positivity) (by norm_num))

theorem pulse_vanishes {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, pulse n x ≤ ε := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+64) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hl := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp ht
  filter_upwards [hl.eventually_lt_const he] with n hn x
  exact (pulse_bound n x).trans hn.le

end
end Energy.Edge

/-! The comparison principle allows a different right endpoint in
every row. All bounds on the observation strip are uniform. -/

namespace Energy.Edge
open Real Height Filter Topology
noncomputable section

theorem strip_compare (f : ℕ → ℝ → ℝ) {N : ℕ} {X : ℝ}
    (base : ∀ x, X-b ≤ x → f N x ≤ 0)
    (strip : ∀ n ≥ N, ∀ x, X-b ≤ x → x ≤ X → f n x ≤ 0)
    (far : ∀ n ≥ N, ∀ᶠ x in atTop, f n x ≤ 0)
    (step : ∀ n ≥ N, ∀ x, X ≤ x → op f n x ≤ 0) :
    ∀ n ≥ N, ∀ x, X-b ≤ x → f n x ≤ 0 := by
  intro n hn
  induction hn with
  | refl => exact base
  | @step n hn ih =>
    intro x hx
    rcases le_total x X with h|h
    · exact strip (n+1) (Nat.le.step hn) x hx h
    by_contra! hp
    have ht (j : ℕ) : 0 < f (n+1) (x+j*a) := by
      induction j with
      | zero => simpa
      | succ j hj =>
        have h1 : X ≤ x+j*a := h.trans (le_add_of_nonneg_right
          (mul_nonneg (by positivity) a_pos.le))
        have h2 := step n hn _ h1
        have h3 := ih (x+j*a-b) (by linarith)
        rw [op] at h2
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
        linarith
    obtain ⟨R,hR⟩ := eventually_atTop.1 (far (n+1) (Nat.le.step hn))
    obtain ⟨j,hj⟩ := exists_nat_gt ((R-x)/a)
    exact (ht j).not_ge (hR _ (by linarith [(div_lt_iff₀ a_pos).mp hj]))

lemma unit_vanishes : Tendsto unit atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma unit_drop {n : ℕ} (hn : 0 < n) :
    (unit (n+1))^3 ≤ 3*(unit n - unit (n+1)) := by
  let v := √(n:ℝ)
  let w := √((n+1:ℕ):ℝ)
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < w := by unfold w; positivity
  have he : w^2-v^2 = 1 := by
    unfold w v
    rw [sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _)]
    push_cast; ring
  have hu : v ≤ w := by nlinarith
  have hi : v ≤ 3*w^2*(w-v) := by
    apply le_of_mul_le_mul_right _ (add_pos hw hv)
    rw [mul_assoc (3*w^2),mul_comm (w-v) (w+v),← sq_sub_sq,he]
    nlinarith [mul_le_mul_of_nonneg_right hu hw.le]
  change (w⁻¹)^3 ≤ 3*(v⁻¹-w⁻¹)
  field_simp
  linarith

lemma abs_op (f : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    op (fun j t => |f j t|) n x ≤ |op f n x| := by
  have h := (abs_add_le (op f n x) (f (n+1) (x+a) + 3*f n (x-b))).trans
    (add_le_add le_rfl (abs_add_le _ _))
  rw [show op f n x + (f (n+1) (x+a) + 3*f n (x-b)) = 4*f (n+1) x by unfold op; ring,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 3)] at h
  rw [op]
  linarith

end
end Energy.Edge

/-! Small boundary data up to an arbitrary compact interval in one row. -/

namespace Energy.Edge
open Height Filter Topology Set
noncomputable section

/-- Uniformity when both the row and the logarithmic threshold tend to infinity. -/
def Vanishes (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x ≥ X, |f n x| ≤ ε

theorem Vanishes.tendsto {f : ℕ → ℝ → ℝ} (hf : Vanishes f) :
    Tendsto (fun p : ℕ × ℝ => f p.1 p.2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨X,h⟩ := hf (ε/2) (half_pos he)
  obtain ⟨N,hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N,X)] with p hp
  rw [Real.dist_eq,sub_zero]
  exact (hn p.1 hp.1 p.2 hp.2).trans_lt (half_lt_self he)

theorem initial_bound {v : ℝ → ℝ} {L X : ℝ} (N : ℕ)
    (hc : Continuous v) (hf : ∀ᶠ x in atTop, v x ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ≥ X, v x ≤ L + K*pulse N x := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp hf
  have h : Continuous (fun x => (v x-L)/pulse N x) :=
    (hc.sub continuous_const).div (pulse_ct N) (fun _ => (pulse_pos _ _).ne')
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := X) (b := R)).bddAbove_image h.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x hx => ?_⟩
  rcases le_total x R with h'|h'
  · have hu : (v x-L)/pulse N x ≤ B := hB ⟨x,⟨hx,h'⟩,rfl⟩
    linarith [(div_le_iff₀ (pulse_pos N x)).mp (hu.trans (le_max_left B 0))]
  exact (hR x h').trans (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _)
    (pulse_pos _ _).le))

theorem wash_out {f v : ℕ → ℝ → ℝ} (hle : ∀ n x, |f n x| ≤ v n x)
    (hc : ∀ n, Continuous (v n))
    (hop : ∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 ≤ x → op v n x ≤ 0)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 0 ≤ X ∧ ∀ᶠ n : ℕ in atTop,
      (∀ x, X-b ≤ x → x ≤ X → v n x ≤ ε) ∧ (∀ᶠ x in atTop, v n x ≤ ε)) :
    Vanishes f := by
  intro ε he
  obtain ⟨X,hX,h⟩ := hs (ε/2) (half_pos he)
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and h)
  obtain ⟨K,hK,h0⟩ := initial_bound (X := X-b) N (hc N) (hn N le_rfl).2.2
  let F (n : ℕ) (x : ℝ) := v n x - ε/2 - K*pulse n x
  have hF (n : ℕ) (x : ℝ) (hx : v n x ≤ ε/2) : F n x ≤ 0 :=
    sub_nonpos.mpr ((sub_nonpos.mpr hx).trans (mul_nonneg hK (pulse_pos _ _).le))
  have hu : ∀ n ≥ N, ∀ x, X-b ≤ x → F n x ≤ 0 := by
    apply strip_compare (X := X)
    · intro x hx
      unfold F
      linarith [h0 x hx]
    · intro n h' x hx hx'
      exact hF n x ((hn _ h').2.1 _ hx hx')
    · intro n h'
      exact ((hn _ h').2.2).mono (hF n)
    intro n h' x hx
    have hi := hop n (hn _ h').1 x (hX.trans hx)
    have hp := mul_nonneg hK (pulse_barrier n x)
    unfold op at hi hp ⊢
    unfold F
    linarith
  have hk : 0 < K+1 := by positivity
  refine ⟨X-b,?_⟩
  filter_upwards [eventually_ge_atTop N,pulse_vanishes (div_pos (half_pos he) hk)] with n h1 h2
  intro x hx
  have hi := (le_div_iff₀ hk).mp (h2 x)
  have ht := hu n h1 x hx
  unfold F at ht
  exact (hle n x).trans (by linarith [(pulse_pos n x)])

end
end Energy.Edge
