module

public import Energy.Increment.Center
public import Energy.Increment.Predict

@[expose] public section

/-! The initial part of the distribution can be any of the increment
weights, including the tilted limit. -/

namespace Energy.Increment.Grid
open Height Edge Gaussian Real Filter Topology
noncomputable section

def integrate (p : ℕ → Row) (k : ℕ) (g : Row) := rowMean k (fun v => p k v * g v)

variable {p : ℕ → Row}

lemma mass_nn (hp : Family p) (k v : ℕ) : 0 ≤ p k v := by
  rcases hp with rfl|⟨d,rfl⟩
  · exact tilt_nonneg _ _
  exact weight_nn _ _ _

lemma mass_one (hp : Family p) (k : ℕ) : rowMean k (p k) = 1 := by
  rcases hp with rfl|⟨d,rfl⟩
  · exact tilt_mean _
  exact weight_mean _ _

lemma const (hp : Family p) (k : ℕ) (x : ℝ) : integrate p k (fun _ => x) = x := by
  rw [integrate,mean_mul_right,mass_one hp,one_mul]

lemma mono (hp : Family p) {k : ℕ} {f g : Row} (h : ∀ v, f v ≤ g v) :
    integrate p k f ≤ integrate p k g :=
  mean_le _ fun v => mul_le_mul_of_nonneg_left (h v) (mass_nn hp k v)

lemma interval (hp : Family p) (k : ℕ) {g : Row} (h : ∀ v, 0 ≤ g v ∧ g v ≤ 1) :
    0 ≤ integrate p k g ∧ integrate p k g ≤ 1 :=
  ⟨(const hp _ _).symm.le.trans (mono hp fun v => (h v).1),
    (mono hp fun v => (h v).2).trans_eq (const hp _ _)⟩

lemma abs_int (hp : Family p) (k : ℕ) {g : Row} {R : ℝ} (h : ∀ v, |g v| ≤ R) :
    |integrate p k g| ≤ R :=
  abs_le.mpr ⟨(const hp _ _).symm.le.trans (mono hp fun v => (abs_le.mp (h v)).1),
    (mono hp fun v => (abs_le.mp (h v)).2).trans_eq (const hp _ _)⟩

lemma sub (p : ℕ → Row) (k : ℕ) (f g : Row) :
    integrate p k (fun v => f v - g v) = integrate p k f - integrate p k g := by
  simp only [integrate,mul_sub,mean_sub]

lemma add (p : ℕ → Row) (k : ℕ) (f g : Row) :
    integrate p k (fun v => f v + g v) = integrate p k f + integrate p k g := by
  simp only [integrate,mul_add,mean_add]

lemma mul (p : ℕ → Row) (k : ℕ) (c : ℝ) (f : Row) :
    integrate p k (fun v => c * f v) = c * integrate p k f := by
  rw [integrate,integrate,← mean_mul]
  congr 1
  funext v
  exact mul_left_comm _ _ _

lemma int_error (hp : Family p) (k : ℕ) {f g : Row} {R : ℝ} (h : ∀ v, |f v-g v| ≤ R) :
    |integrate p k f - integrate p k g| ≤ R := by
  rw [← sub]
  exact abs_int hp k h

lemma int_gap (k d : ℕ) {g : Row} {R : ℝ} (h : ∀ v, |g v| ≤ R) :
    |integrate (weight d) k g - integrate tilt k g| ≤ gap k (weight d k) (tilt k) * R := by
  rw [integrate,integrate,← mean_sub,gap,← mean_mul_right]
  apply (abs_mean _ _).trans
  apply mean_le
  intro i
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

def observe (p : ℕ → Row) (m : ℕ) (f : ℝ → ℝ) :=
  integrate p m (fun v => f (log (rho m v)))

def height (p : ℕ → Row) (m : ℕ) (x : ℝ) := observe p m (flag x)

lemma height_interval (hp : Family p) (m : ℕ) (x : ℝ) :
    0 ≤ height p m x ∧ height p m x ≤ 1 :=
  interval hp m fun _ => flag_bounds _ _

lemma step_all (hm : Mixing) (hP : PairMoment) {K : ℝ} (hK : Uniform K)
    (hp : Family p) {m : ℕ} {f : ℝ → ℝ} {R : ℝ} (hf : Control f m R) :
    |4*observe p (m+1) f - observe p (m+1) (leftShift f) - 3*observe p m (rightShift f)| ≤
      R * budget K m := by
  rcases hp with rfl|⟨d,rfl⟩
  · have he (j : ℕ) (g : ℝ → ℝ) :
        Tendsto (fun d => observe (weight d) j g) atTop (𝓝 (observe tilt j g)) :=
      row_limit hm hP _ _
    apply le_of_tendsto (((((he _ _).const_mul 4).sub (he _ _)).sub
      ((he _ _).const_mul 3)).abs)
    exact Eventually.of_forall fun d => probe_step hm hP hK d m hf
  exact probe_step hm hP hK d m hf

end
end Energy.Increment.Grid

