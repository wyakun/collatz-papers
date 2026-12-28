module

public import Weights.Contract

/-! An endpoint estimate uniform in the observed level and the depth below the starting point. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)

variable {n m j r : ℕ} {h y b a ε : ℝ}

def event (r : ℕ) (h y b : ℝ) (w : Bits n) :=
  test r h w ∧ level w n = y ∧ ∃ i ≤ n, level w i ≤ -b

lemma event.tail {u : Bits j} {v : Bits n} (hd : dropAt 2 u)
    (hw : event r h y b (Fin.append u v)) :
    event (route r u j) (flow h u j) (y-level u j) (b+level u j) v :=
  ⟨(test_append.mp hw.1).2,(through_tail hd (show through (1/4) h y b (Fin.append u v) from
    ⟨hw.1.live,hw.2⟩)).2⟩

def factor (a ε y b : ℝ) := exp (a*y-ε*b)

lemma factor_pos (a ε y b : ℝ) : 0 < factor a ε y b := exp_pos _

def baseRate (a ε : ℝ) (M : ℕ) := baseCost 2 a M * exp (2*ε)

lemma baseRate_pos (ha : 0 < a) (ε : ℝ) (M : ℕ) : 0 < baseRate a ε M :=
  mul_pos (base_pos (by norm_num) ha M) (exp_pos _)

lemma first_part (ha : 0 < a) (he : 0 < ε) (n M : ℕ) :
    prob slope (fun w : Bits n => event r h y b w ∧ Above slope 1 2 w) ≤
      baseRate a ε M * factor a ε y b * decay (n+M) := by
  have ht := baseRate_pos ha ε M
  have hf := factor_pos a ε y b
  have hd := decay_pos (n+M)
  by_cases hb : b ≤ 2
  · apply le_trans _ ((base_bound (a := 1/4) (h := h) (y := y) (b := 0)
      (by norm_num : (0:ℝ) ≤ 2) ha n M).trans _)
    · exact prob_mono slope_bias fun w hw =>
        ⟨⟨hw.1.1.live,hw.1.2.1,0,by omega,by simp [level]⟩,hw.2⟩
    rw [baseRate,mul_assoc (baseCost _ _ M) (exp (2*ε)),factor,← exp_add]
    apply mul_le_mul_of_nonneg_right _ hd.le
    apply mul_le_mul_of_nonneg_left _ (base_pos (by norm_num) ha M).le
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hb he.le]
  have hn (w : Bits n) : ¬(event r h y b w ∧ Above slope 1 2 w) := by
    rintro ⟨⟨_,_,i,hi,hl⟩,hu⟩
    have hm : 0 ≤ 2 + level w i := hu i hi
    linarith
  rw [prob_empty _ hn]
  positivity

lemma factor_step (ha : a ≤ P) (he : 0 < ε) {w : Bits n} (hw : dropAt 2 w) (y b : ℝ) :
    factor a ε (y-level w n) (b+level w n) ≤
      factor a ε y b * exp (3*ε) * exp (-P*level w n) := by
  rw [factor,factor,← exp_add,← exp_add,exp_le_exp]
  have h₁ := mul_le_mul_of_nonpos_right ha (show level w n ≤ 0 by linarith [hw.1])
  have h₂ := mul_lt_mul_of_pos_left (hw.before (by norm_num)).2.1 he
  linarith only [h₁,h₂]

structure Tilted (a : ℝ) extends Renewal where
  ε : ℝ
  he : 0 < ε
  slack : exp (3*ε)*δ < 1
  ha : 0 < a
  haP : a ≤ P

theorem Renewal.tilted (g : Renewal) :
    ∃ e : ℝ, 0 < e ∧ ∀ a : ℝ, 0 < a → a ≤ P → ∃ f : Tilted a, f.ε = e := by
  obtain ⟨e,he,hc⟩ := right_choice (f := fun x : ℝ => exp (3*x)*g.δ) (b := 0)
    (by fun_prop) (by simpa using g.hδ.2)
  exact ⟨e,he,fun _ ha haP => ⟨⟨g,e,he,hc,ha,haP⟩,rfl⟩⟩

namespace Tilted
variable (g : Tilted a)

def cost := baseRate a g.ε g.M / (1-exp (3*g.ε)*g.δ)

lemma cost_pos : 0 < g.cost :=
  div_pos (baseRate_pos g.ha _ _) (sub_pos.mpr g.slack)

lemma budget : baseRate a g.ε g.M + g.cost*exp (3*g.ε)*g.δ = g.cost := by
  have he : g.cost * (1-exp (3*g.ε)*g.δ) = baseRate a g.ε g.M :=
    div_mul_cancel₀ _ (sub_pos.mpr g.slack).ne'
  linarith only [he]

def claim (n : ℕ) :=
  ∀ r h y b, pass r h → prob slope (event r h y b (n := n)) ≤
    g.cost * factor a g.ε y b * g.F r h * decay (n+g.M)

lemma piece (hj : j ≤ n) (ih : ∀ k < n, g.claim k) (r : ℕ) (h y b : ℝ) :
    prob slope (fun w : Bits n => event r h y b w ∧ dropAt 2 (front j w)) ≤
      g.cost * factor a g.ε y b * exp (3*g.ε) *
        (stopped g.F r h j * decay (n-j+g.M)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left,mul_comm (stopped _ _ _ _),← mul_assoc,prob,E_append,
    stopped,← E_mul]
  apply E_mono slope_bias
  intro x
  simp only [front_append]
  by_cases hx : dropAt 2 x ∧ test r h x
  · have hj' := (hx.1.before (by norm_num)).1
    have ht := hx.2.last
    have hf := zero_le_one.trans (g.bounds _ _ ht).1
    have hd := decay_pos (k+g.M)
    simp only [hx.1,and_true,gain,hx.2,ite_true]
    apply (prob_mono slope_bias (fun v hw => event.tail hx.1 hw)).trans
    apply (ih k (by omega) _ _ _ _ ht).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (factor_step g.haP g.he hx.1 y b) g.cost_pos.le) hf) hd.le).trans
    exact le_of_eq (by ring)
  have hn (v : Bits k) : ¬ (event r h y b (Fin.append x v) ∧ dropAt 2 x) :=
    fun hw => hx ⟨hw.2,(test_append.mp hw.1.1).1⟩
  simp only [hn,ite_false,E_const]
  by_cases ht : dropAt 2 x
  · simp [ht,gain,show ¬test r h x from fun a => hx ⟨ht,a⟩]
  simp [ht]

theorem survival (n : ℕ) : g.claim n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r h y b ht
    have hf := factor_pos a g.ε y b
    have hd := decay_pos (n+g.M)
    have hc := g.cost_pos
    have hb := mul_nonneg (baseRate_pos g.ha g.ε g.M).le hf.le
    apply (stop_cover 2 _).trans
    apply (add_le_add (first_part g.ha g.he n g.M)
      (sum_le_sum fun j hj => g.piece (Nat.le_of_lt_succ (mem_range.mp hj)) ih r h y b)).trans
    rw [← mul_sum]
    apply (add_le_add (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hb (g.bounds _ _ ht).1) hd.le)
      (mul_le_mul_of_nonneg_left (g.convolution r h ht n) (by positivity))).trans
    have he := congrArg (fun t => t*factor a g.ε y b*g.F r h*decay (n+g.M)) g.budget
    linarith only [he]

theorem endpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ (n r : ℕ) (h y b : ℝ), 0 ≤ h →
      prob slope (event r h y b (n := n)) ≤ C*h*factor a g.ε y b*decay n := by
  have hc := g.cost_pos
  have hk := g.hK
  refine ⟨g.cost*g.K,mul_pos hc hk,?_⟩
  intro n r h y b hh
  have hd := decay_pos n
  have hf := factor_pos a g.ε y b
  by_cases ht : pass r h
  · apply (g.survival n r h y b ht).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (g.bounds r h ht).2.2 (mul_pos hc hf).le)
      (decay_antitone (Nat.le_add_right n g.M)) (decay_pos _).le (by positivity)).trans
    exact le_of_eq (by ring)
  rw [prob_empty _ fun w hw => ht hw.1.start]
  positivity

end Tilted

end
end Collatz.Weights
