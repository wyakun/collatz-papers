module

public import Records.Gauge

/-! First-passage induction for the joint weak survival, terminal height and depth event, with no imported survival or renewal hypothesis. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open Collatz.Bridge (decay decay_pos)

variable {a h R b y C : ℝ} {n j : ℕ}

lemma through_tail {u : Bits j} {v : Bits n}
    (hd : dropAt R u) (hw : through a h y b (Fin.append u v)) :
    through a (flow h u j) (y-level u j) (b+level u j) v := by
  obtain ⟨hl,he,i,hi,hh⟩ := hw
  rw [level_right u v le_rfl] at he
  refine ⟨(live_append.mp hl).2,by linarith,?_⟩
  rcases lt_or_ge i j with ht|ht
  · refine ⟨0,by omega,?_⟩
    rw [level_left u v ht.le] at hh
    have hz : level v 0 = 0 := by simp [level]
    linarith [hd.2 i ht,hd.1]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [level_right u v (by omega)] at hh
  exact ⟨k,by omega,by linarith⟩

def Gauge.step (g : Gauge a) := exp (g.κ*(2*(g.R+1)))

lemma Gauge.step_pos (g : Gauge a) : 0 < g.step := exp_pos _

def Gauge.factor (g : Gauge a) (y b : ℝ) := exp (g.κ*(y-b))

lemma Gauge.moves (g : Gauge a) {x : Bits j} (hx : dropAt g.R x) (y b : ℝ) :
    g.factor (y-level x j) (b+level x j) ≤ g.factor y b * g.step := by
  rw [Gauge.factor,Gauge.factor,Gauge.step,← exp_add,exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ g.hκ.le
  linarith [(hx.before g.hR).2.1]

def Gauge.cost (g : Gauge a) := baseCost g.R g.κ g.M / (1-g.step*g.δ)

lemma Gauge.cost_pos (g : Gauge a) : 0 < g.cost :=
  div_pos (base_pos g.hR g.hκ g.M) (sub_pos.mpr g.slack)

lemma Gauge.budget (g : Gauge a) :
    baseCost g.R g.κ g.M + g.cost * g.step * g.δ = g.cost := by
  have he : g.cost * (1-g.step*g.δ) = baseCost g.R g.κ g.M :=
    div_mul_cancel₀ _ (sub_pos.mpr g.slack).ne'
  linarith only [he]

def Gauge.claim (g : Gauge a) (n : ℕ) :=
  ∀ h y b : ℝ, 0 ≤ h → prob slope (through a h y b (n := n)) ≤
    g.cost * g.factor y b * (g.L+h) * decay (n+g.M)

lemma Gauge.piece (g : Gauge a) (hh : 0 ≤ h) (hj : j ≤ n)
    (ih : ∀ k < n, g.claim k) (y b : ℝ) :
    prob slope (fun w : Bits n => through a h y b w ∧ dropAt g.R (front j w)) ≤
      (g.cost * g.factor y b * g.step) *
        (toll g.R a g.L h j * decay (n-j+g.M)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left,mul_comm (toll _ _ _ _ _),← mul_assoc]
  apply stop_step _ (fun _ _ _ hw => (live_append.mp hw.1).1)
  intro u hu
  have h₀ := flow_nn hh u j
  have hl := add_nonneg (zero_le_one.trans g.hL) h₀
  have hd := decay_pos (k+g.M)
  apply (prob_mono slope_bias (fun v hw => through_tail hu.1 hw)).trans
  have hj' := (hu.1.before g.hR).1
  apply (ih k (by omega) _ _ _ h₀).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (g.moves hu.1 y b) g.cost_pos.le) hl) hd.le).trans
  exact le_of_eq (by ring)

theorem Gauge.survival (g : Gauge a) (n : ℕ) : g.claim n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h y b hh
    have hf : 0 < g.factor y b := exp_pos _
    have hd := decay_pos (n+g.M)
    have hc := g.cost_pos
    have hs := g.step_pos
    have hb : 0 ≤ baseCost g.R g.κ g.M * g.factor y b := mul_nonneg
      (base_pos g.hR g.hκ g.M).le hf.le
    have hl : 1 ≤ g.L+h := g.hL.trans (le_add_of_nonneg_right hh)
    apply (stop_cover g.R _).trans
    apply (add_le_add (base_bound g.hR g.hκ n g.M)
      (sum_le_sum (fun j hj => g.piece hh (Nat.le_of_lt_succ (mem_range.mp hj)) ih y b))).trans
    rw [← mul_sum]
    apply (add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb hl) hd.le)
      (mul_le_mul_of_nonneg_left (g.weak h hh n) (by positivity))).trans
    have he := congrArg (fun t => t*g.factor y b*(g.L+h)*decay (n+g.M)) g.budget
    linarith only [he]


lemma decay_antitone : Antitone decay := by
  intro i j hij
  exact one_div_le_one_div_of_le (pow_pos (rt_pos i) _) (pow_le_pow_left₀
    (rt_pos i).le (rt_mono hij) 3)

lemma potential_le {L : ℝ} (hl : 1 ≤ L) (hh : 0 ≤ h) : L+h ≤ L*(1+h) := by
  linarith [le_mul_of_one_le_left hh hl]

/-- Uniform in the exact terminal height, the initial intercept and the depth. -/
theorem Gauge.endpoint (g : Gauge a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h y b : ℝ), 0 ≤ h →
      prob slope (through a h y b (n := n)) ≤ C*(1+h)*exp (g.κ*(y-b))*decay n := by
  have hl := one_pos.trans_le g.hL
  refine ⟨g.cost*g.L,mul_pos g.cost_pos hl,?_⟩
  intro n h y b hh
  have hc := g.cost_pos
  have hf : 0 < g.factor y b := exp_pos _
  have ht := potential_le g.hL hh
  apply (g.survival n h y b hh).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left ht (mul_pos hc hf).le)
    (decay_antitone (Nat.le_add_right n g.M)) (decay_pos _).le (by positivity)).trans
  exact le_of_eq (by unfold Gauge.factor; ring)

theorem weak_endpoint (ha : 0 < a) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (n : ℕ) (h y b : ℝ), 0 ≤ h →
      prob slope (through a h y b (n := n)) ≤ C*(1+h)*exp (κ*(y-b))*decay n := by
  obtain ⟨g⟩ := gauge_exists ha
  obtain ⟨C,hC,h⟩ := g.endpoint
  exact ⟨C,g.κ,hC,g.hκ,h⟩

end
end Collatz.B2
