module

public import Energy.Increment.Peak

@[expose] public section

/-! A smoothed staircase preserves both translations of the adjoint
operator. At a break point the unsmoothed value is the lower one. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
noncomputable section

lemma stair_bounds (k : ℕ) (u x : ℝ) : x ≤ phaseSum k u x ∧ phaseSum k u x < x+3/2 := by
  rw [phaseSum]
  exact ⟨le_add_of_nonneg_right (phase_bounds _).1,
    add_lt_add_right (phase_bounds _).2 _⟩

lemma stair_order (k : ℕ) (u : ℝ) {x y : ℝ} (h : x ≤ y) :
    phaseSum k u x = phaseSum k u y ∨ phaseSum k u x + 3/2 ≤ phaseSum k u y := by
  let i (z : ℝ) := ⌊(u+((k:ℝ)/2-z))/(3/2)⌋
  have he (z : ℝ) : phaseSum k u z = u+(k:ℝ)/2-3/2*(i z:ℝ) := by
    unfold phaseSum phase i Int.fract
    ring
  have hi : i y ≤ i x := Int.floor_mono (by linarith)
  rw [he,he]
  rcases hi.eq_or_lt with ha|ha
  · left;rw [ha]
  have hb : (i y:ℝ)+1 ≤ i x := by exact_mod_cast (show i y+1 ≤ i x by omega)
  right;linarith

def soft (δ : ℝ) (k : ℕ) (u x : ℝ) :=
  phaseSum k u x + (3/2/δ)*max 0 (x+δ-phaseSum k u x)

lemma soft_translate (δ : ℝ) (k : ℕ) (u x : ℝ) :
    soft δ k u (x-1/2) = soft δ (k+1) u x - 1/2 ∧
    soft δ k u (x-2) = soft δ (k+1) u x - 2 := by
  have h₀ : phaseSum k u (x-1/2) = phaseSum (k+1) u x-1/2 := by
    unfold phaseSum
    push_cast
    rw [show (k:ℝ)/2-(x-1/2) = (k+1)/2-x by ring]
    ring
  have h₁ : phaseSum k u (x-2) = phaseSum (k+1) u x-2 := by
    have ha (y : ℝ) : phase (y+3/2) = phase y := by simpa using phase_translate y 1
    unfold phaseSum
    push_cast
    rw [show u+((k:ℝ)/2-(x-2)) = u+((k+1)/2-x)+3/2 by ring,ha]
    ring
  unfold soft
  rw [h₀,h₁,show ∀ r c : ℝ, x-c+δ-(r-c) = x+δ-r from fun r c => by ring]
  constructor <;> ring_nf

lemma soft_bracket {δ : ℝ} (hd : 0 < δ) (k : ℕ) (u x : ℝ) :
    phaseSum k u x ≤ soft δ k u x ∧ soft δ k u x ≤ phaseSum k (u-δ) x + δ := by
  have hr : 0 < (3/2:ℝ)/δ := by positivity
  refine ⟨le_add_of_nonneg_right (by positivity : 0 ≤ (3/2/δ)*max 0 (x+δ-phaseSum k u x)),?_⟩
  have he : phaseSum k (u-δ) x + δ = phaseSum k u (x+δ) := by
    unfold phaseSum
    rw [show u-δ+((k:ℝ)/2-x)=u+((k:ℝ)/2-(x+δ)) by ring]
    ring
  rw [he,soft]
  rcases stair_order k u (le_add_of_nonneg_right (a := x) hd.le) with hh|hh
  · rw [hh,max_eq_left (sub_nonpos.mpr (stair_bounds _ _ _).1),mul_zero,add_zero]
  have hb : max 0 (x+δ-phaseSum k u x) ≤ δ :=
    max_le hd.le (by linarith [(stair_bounds k u x).1])
  have ht := mul_le_mul_of_nonneg_left hb hr.le
  rw [div_mul_cancel₀ _ hd.ne'] at ht
  linarith

lemma soft_ordered {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (k : ℕ) (u : ℝ) {x y : ℝ}
    (h : x ≤ y) : |soft δ k u y - soft δ k u x| ≤ 3/2/δ * |y-x| := by
  have hr : (1:ℝ) ≤ 3/2/δ := (le_div_iff₀ hd).mpr (by linarith)
  have ht := zero_le_one.trans hr
  have hm : 3/2/δ * δ = 3/2 := div_mul_cancel₀ _ hd.ne'
  unfold soft
  rcases stair_order k u h with he|he
  · rw [he,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg ht]
    apply mul_le_mul_of_nonneg_left _ ht
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    simp only [sub_self,abs_zero,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
    exact max_le (abs_nonneg _) le_rfl
  have hx : max 0 (x+δ-phaseSum k u x) ≤ δ :=
    max_le hd.le (by linarith [(stair_bounds k u x).1])
  have hy : max 0 (y+δ-phaseSum k u y) ≤ y+3/2-phaseSum k u y :=
    max_le (by linarith [(stair_bounds k u y).2]) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  apply abs_le.mpr
  constructor
  · linarith only [he,hm,mul_le_mul_of_nonneg_left hx ht,
      mul_nonneg ht (le_max_left 0 (y+δ-phaseSum k u y)),mul_nonneg ht (sub_nonneg.mpr h)]
  linarith only [hm,mul_le_mul_of_nonneg_left hy ht,
    mul_le_mul_of_nonneg_left (le_max_right 0 (x+δ-phaseSum k u x)) ht,
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr he)]

lemma soft_lip {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (k : ℕ) (u x y : ℝ) :
    |soft δ k u y - soft δ k u x| ≤ 3/2/δ * |y-x| := by
  rcases le_total x y with h|h
  · exact soft_ordered hd hu k u h
  rw [abs_sub_comm,abs_sub_comm y]
  exact soft_ordered hd hu k u h

lemma soft_size {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (k : ℕ) (u x : ℝ) :
    |soft δ k u x| ≤ |x|+3 := by
  obtain ⟨hl,hr⟩ := soft_bracket hd k u x
  apply abs_le.mpr
  constructor
  · linarith [(stair_bounds k u x).1,neg_le_abs x]
  linarith [(stair_bounds k (u-δ) x).2,le_abs_self x]

end
end Energy.Increment.Grid
