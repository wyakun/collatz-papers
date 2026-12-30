module

public import Energy.Increment.Probe

@[expose] public section

/-! Expectations in centered, unscaled coordinates. The adjoint step
fixes the identity, so subtracting a linear function keeps precisely
the same Taylor error. -/

namespace Energy.Increment
open Height Edge Gaussian Real
noncomputable section

def value (m v : ℕ) := loc m (log (rho m v))

def avg (d m : ℕ) (f : ℝ → ℝ) := rowMean m (fun v => weight d m v * f (value m v))

lemma avg_const (d m : ℕ) (a : ℝ) : avg d m (fun _ => a) = a := by
  rw [avg,mean_mul_right,weight_mean,one_mul]

lemma avg_sub (d m : ℕ) (f g : ℝ → ℝ) :
    avg d m (fun z => f z - g z) = avg d m f - avg d m g := by
  simp only [avg,mul_sub,mean_sub]

lemma avg_mul (d m : ℕ) (a : ℝ) (g : ℝ → ℝ) :
    avg d m (fun z => a * g z) = a * avg d m g := by
  rw [avg,avg,← mean_mul]
  congr 1
  funext v
  exact mul_left_comm _ _ _

lemma avg_bound (d m : ℕ) {g : ℝ → ℝ} {A : ℝ} (h : ∀ z, |g z| ≤ A) :
    |avg d m g| ≤ A := by
  refine (abs_mean _ _).trans (le_trans (b := rowMean m (fun v => weight d m v * A)) ?_ ?_)
  · apply mean_le
    intro v
    rw [abs_mul,abs_of_nonneg (weight_nn _ _ _)]
    exact mul_le_mul_of_nonneg_left (h _) (weight_nn _ _ _)
  rw [mean_mul_right,weight_mean,one_mul]

lemma avg_zero (d : ℕ) (g : ℝ → ℝ) : avg d 0 g = g 0 := by
  have h (v : ℕ) : value 0 v = 0 := by simp [value,loc,rho,table]
  simpa only [avg,h] using avg_const d 0 (g 0)

def step (g : ℝ → ℝ) (z : ℝ) := (4*g (z-1/2) - g (z-2))/3

def deviation (d m : ℕ) (f : ℝ → ℝ) := avg d (m+1) (step f) - avg d m f

lemma step_linear (g : ℝ → ℝ) (a : ℝ) :
    step (fun z => g z - a*z) = fun z => step g z - a*z := by
  funext z
  unfold step
  ring

def centered (m : ℕ) (f : ℝ → ℝ) (y : ℝ) := f (loc m (y-b)) - f 0

lemma centered_step (d m : ℕ) (f : ℝ → ℝ) :
    4*probe d (m+1) (centered m f) - probe d (m+1) (leftShift (centered m f)) -
      3*probe d m (rightShift (centered m f)) = 3 * deviation d m f := by
  have h₁ : (fun z => loc m (z-a-b)) = fun z => loc (m+1) z - 2 := by
    funext z
    rw [loc_down]
    linarith [show loc (m+1) z = loc (m+1) (z-a) + 3/2 by
      simpa only [sub_add_cancel] using loc_right (m+1) (z-a)]
  have he : rightShift (centered m f) = fun y => f (loc m y) - f 0 := by
    funext y
    rw [rightShift,centered,add_sub_cancel_right]
  have h : 4*probe d (m+1) (centered m f) - probe d (m+1) (leftShift (centered m f)) =
      3 * avg d (m+1) (fun z => step f z - f 0) := by
    rw [probe,probe,avg,← mean_mul,← mean_sub,← mean_mul]
    congr 1
    funext v
    simp only [observedAt,leftShift,centered,congrFun h₁,loc_down,value,step]
    ring
  rw [h,he,show probe d m (fun y => f (loc m y) - f 0) =
    avg d m (fun z => f z - f 0) by rfl,avg_sub,avg_sub,avg_const,avg_const,deviation]
  ring

def rangeSlope := (5+a+2*b+drift)/sigma

lemma rangeSlope_pos : 0 < rangeSlope :=
  div_pos (by linarith [a_pos,b_pos,drift_pos]) sigma_pos

lemma in_range {m : ℕ} {y : ℝ} (hy : |y| ≤ radius m) :
    |loc m (y-b)| ≤ rangeSlope*scale m := by
  rw [loc,rangeSlope,abs_div,abs_of_pos sigma_pos,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ sigma_pos.le
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add_left (abs_sub _ _) _)
  rw [abs_of_pos b_pos,abs_of_nonneg (mul_nonneg drift_pos.le (Nat.cast_nonneg _))]
  have h := mul_le_mul_of_nonneg_left (scale_one m) b_pos.le
  unfold radius scale at *
  linarith [drift_pos]

def factor := rangeSlope + 1/sigma

lemma factor_pos : 0 < factor := add_pos rangeSlope_pos (one_div_pos.mpr sigma_pos)

def SlopeBound (m : ℕ) (f : ℝ → ℝ) (A : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ z, HasDerivAt f (g z) z) ∧
    ∀ z, |z| ≤ rangeSlope * scale m → |g z| ≤ A

lemma slope_lip {m : ℕ} {f : ℝ → ℝ} {A : ℝ} (h : SlopeBound m f A)
    {s t : ℝ} (hs : |s| ≤ rangeSlope*scale m) (ht : |t| ≤ rangeSlope*scale m) :
    |f s - f t| ≤ A * |s-t| := by
  obtain ⟨g,hd,hg⟩ := h
  have hu (x y : ℝ) (hxy : x ≤ y) (hx : |x| ≤ rangeSlope*scale m)
      (hy : |y| ≤ rangeSlope*scale m) : |f y - f x| ≤ A * |y-x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact segment_bound hxy (fun z _ => hd z) fun z hz =>
      hg z (abs_le.mpr ⟨(abs_le.mp hx).1.trans hz.1,hz.2.trans (abs_le.mp hy).2⟩)
  rcases le_total t s with hl|hl
  · exact hu t s hl ht hs
  rw [abs_sub_comm,abs_sub_comm s]
  exact hu s t hl hs ht

lemma centered_lip {m : ℕ} {f : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ {s t}, |s| ≤ rangeSlope*scale m → |t| ≤ rangeSlope*scale m →
       |f s - f t| ≤ A*|s-t|) :
    Control (centered m f) m (A * (factor * scale m)) := by
  have hs := sigma_pos
  have hr := rangeSlope_pos
  have hu := factor_pos
  have hk := scale_pos m
  refine ⟨by positivity,?_,?_⟩
  · intro y hy
    have hb := in_range hy
    apply (h hb (show |(0:ℝ)| ≤ rangeSlope * scale m by rw [abs_zero]; positivity)).trans
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hk.le)) hA
  intro y z hy hz
  rw [centered,centered,sub_sub_sub_cancel_right]
  apply (h (in_range hy) (in_range hz)).trans
  have he : loc m (y-b) - loc m (z-b) = (y-z)/sigma := by unfold loc; ring
  rw [he,abs_div,abs_of_pos hs,show A * (|y-z| / sigma) = A * (1/sigma) * |y-z| by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left hr.le).trans (le_mul_of_one_le_right hu.le (scale_one _))) hA)
    (abs_nonneg _)

lemma centered_control {m : ℕ} {f : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : SlopeBound m f A) :
    Control (centered m f) m (A * (factor * scale m)) :=
  centered_lip hA (fun hs ht => slope_lip h hs ht)

theorem deviations (hm : Mixing) (hp : PairMoment) :
    ∃ e : ℕ → ℝ, Rapid e ∧ (∀ m, 0 ≤ e m) ∧ ∀ d m : ℕ, ∀ f : ℝ → ℝ,
      ∀ A : ℝ, 0 ≤ A → SlopeBound m f (A*scale m) → |deviation d m f| ≤ A*e m := by
  obtain ⟨K,hK⟩ := uniform hm hp
  let e (m : ℕ) := factor * (|budget K m| * scale m ^ 2)
  have he : Rapid e := by
    apply Rapid.mul_left
    intro k
    obtain ⟨C,hC,h⟩ := budget_rapid hm hp K (2+k)
    refine ⟨C,hC,fun n => ?_⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ |budget K n| * scale n ^ 2),mul_assoc,← pow_add]
    exact h _
  have hu := factor_pos
  refine ⟨e,he,fun m => by unfold e; positivity,fun d m f A hA hf => ?_⟩
  have hs := scale_pos m
  have h := probe_step hm hp hK d m (centered_control (by positivity) hf)
  rw [centered_step,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  apply le_trans (b := 3 * |deviation d m f|) (by linarith [abs_nonneg (deviation d m f)])
  exact h'.trans_eq (by unfold e;ring)

end
end Energy.Increment
