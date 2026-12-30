module

public import Energy.Entropy.Orbit

@[expose] public section

/-! The auxiliary geometric law in finite rows. The moment bound compares
its weights with those of the tilted law via convexity. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

variable {θ : ℝ}

def row (θ : ℝ) (k : ℕ) : Row := walk (1-θ) 0 k (fun _ => 1)

def Regular (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ n ≥ k,
    rowMean n (fun v => |row θ k v - row θ n v|) ≤ ε

def divergence (θ : ℝ) := log (4*θ/3) + (1-θ)/θ * log (4*(1-θ))

lemma row_zero (v : ℕ) : row θ 0 v = 1 := rfl

lemma row_succ (θ : ℝ) (k : ℕ) :
    row θ (k+1) = send (1-θ) k (row θ k) := by rw [row,walk,Nat.zero_add,row]

lemma row_level (θ : ℝ) (k : ℕ) : Level k (row θ k) := by
  induction k with
  | zero => intro v; rfl
  | succ k ih => rw [row_succ]; exact send_level _ ih

lemma row_nn (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (k v : ℕ) : 0 ≤ row θ k v :=
  walk_nonneg (sub_nonneg.mpr hθ.2.le) (sub_lt_self _ hθ.1) 0 k (fun _ => zero_le_one) v

lemma row_mean (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (k : ℕ) : rowMean k (row θ k) = 1 := by
  induction k with
  | zero => simp [rowMean,row_zero]
  | succ k ih =>
    rw [row_succ,mean_send (sub_nonneg.mpr hθ.2.le) (sub_lt_self _ hθ.1) (row_level _ _),ih]

lemma row_step (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (k v : ℕ) :
    row θ (k+1) v = (1-θ)*row θ (k+1) (2*v) + 3*θ*branch (row θ k) v := by
  have h : Step (1-θ) (row θ k) (row θ (k+1)) := by
    rw [row_succ]
    exact send_step (sub_nonneg.mpr hθ.2.le) (sub_lt_self _ hθ.1) (row_level _ _)
  simpa only [sub_sub_cancel] using h v

lemma row_nonunit (θ : ℝ) (k : ℕ) {v : ℕ} (h : v%3 = 0) :
    row θ (k+1) v = 0 := by
  rw [row_succ,send]
  have hv (j : ℕ) : branch (row θ k) (2^j*v) = 0 := by simp [branch,units_double h]
  simp [hv]

lemma row_of_zero {n v : ℕ} (h : tilt n v = 0) : row θ n v = 0 := by
  rcases n with _|k
  · simp [tilt_zero] at h
  by_cases hv : v%3 = 0
  · exact row_nonunit _ _ hv
  exact False.elim ((ternary_unit_pos (k+1) hv).ne' (Overlap.rho_of_tilt_zero h))

open Overlap (cost cost_add)

def charge (θ u : ℝ) (k v : ℕ) := cost u (row θ k v) (tilt k v)
def waitFactor (θ u : ℝ) := (1-θ)*(4*(1-θ))^u
def hitFactor (θ u : ℝ) := θ*(4*θ/3)^u
def factor (θ u : ℝ) := hitFactor θ u / (1-waitFactor θ u)

lemma charge_level (θ u : ℝ) (k : ℕ) : Level k (charge θ u k) := by
  intro v
  rw [charge,charge,row_level,tilt_level]

lemma charge_nn (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (u : ℝ) (k v : ℕ) :
    0 ≤ charge θ u k v := Overlap.cost_nonneg _ (row_nn hθ _ _) (tilt_nonneg _ _)

lemma cost_mul (u : ℝ) {x z c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hx : 0 ≤ x) (hz : 0 ≤ z) :
    cost u (c*x) (d*z) = c*(c/d)^u * cost u x z := by
  rw [cost,cost,mul_div_mul_comm,mul_rpow (by positivity) (div_nonneg hx hz)]
  ring

lemma charge_step (hθ : θ ∈ Set.Ioo (0:ℝ) 1) {u : ℝ} (hu : 0 < u) (n v : ℕ) :
    charge θ u (n+1) v ≤ waitFactor θ u * charge θ u (n+1) (2*v) +
      3*hitFactor θ u * branch (charge θ u n) v := by
  have ht := hθ.1
  have hq := sub_pos.mpr hθ.2
  have hx := row_nn hθ (n+1) (2*v)
  have hz := tilt_nonneg (n+1) (2*v)
  have hy : 0 ≤ branch (row θ n) v := by
    unfold branch
    split
    · exact row_nn hθ _ _
    exact le_rfl
  have hw : 0 ≤ branch (tilt n) v := by
    unfold branch
    split
    · exact tilt_nonneg _ _
    exact le_rfl
  have he : branch (tilt n) v = 0 → branch (row θ n) v = 0 := by
    unfold branch
    split
    · exact fun h => row_of_zero h
    simp
  rw [charge,row_step hθ n v,tilt_step n v,show (3:ℝ)*(1-1/4) = 9/4 by norm_num]
  apply (cost_add hu (by positivity) (by positivity) (by positivity) (by positivity)
    (by simp only [mul_eq_zero];intro h;right;exact row_of_zero (h.resolve_left (by norm_num)))
    (by simp only [mul_eq_zero];intro h;right;exact he (h.resolve_left (by norm_num)))).trans
  have hb : cost u (branch (row θ n) v) (branch (tilt n) v) = branch (charge θ u n) v := by
    unfold branch
    split
    · rfl
    simp [cost]
  rw [cost_mul u hq (by norm_num) hx hz,cost_mul u (by positivity) (by norm_num) hy hw,hb,
    show (1-θ)/(1/4)=4*(1-θ) by ring,show 3*θ/(9/4)=4*θ/3 by ring,waitFactor,hitFactor,charge]
  exact le_of_eq (by ring)

theorem charge_mean (hθ : θ ∈ Set.Ioo (0:ℝ) 1) {u : ℝ} (hu : 0 < u)
    (hw : waitFactor θ u < 1) (n : ℕ) :
    rowMean n (charge θ u n) ≤ factor θ u ^ n := by
  induction n with
  | zero => simp [rowMean,charge,cost,tilt_zero,row_zero]
  | succ n ih =>
    have he := mean_le (n+1) (charge_step hθ hu n)
    rw [mean_add,mean_mul,mean_mul,mean_double (charge_level _ _ _),
      mean_branch (charge_level _ _ _)] at he
    have hh : 0 ≤ hitFactor θ u := by unfold hitFactor; have ht := hθ.1; positivity
    rw [pow_succ',factor,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hw)]
    unfold factor at ih
    linarith only [he,mul_le_mul_of_nonneg_left ih hh]

end
end Energy.Entropy
