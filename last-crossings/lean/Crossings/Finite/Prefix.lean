module
public import Crossings.Finite.Observation
public import Crossings.Geometry.Finite
public import Crossings.Arithmetic.Height

/-! Inverse prefixes, changes of observation date and coefficient
heights. A single pair of rationals describes the change for both
the state and the prefix coordinates. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {x i j : ℕ}

theorem px_pos (x i : ℕ) : 0 < px x i := by unfold px; positivity
theorem px_ne (x i : ℕ) : px x i ≠ 0 := (px_pos x i).ne'

@[simp] theorem px_zero (x : ℕ) : px x 0 = 1 := by simp [px,ones]
@[simp] theorem ps_zero (x : ℕ) : ps x 0 = 0 := by simp [ps]

theorem px_add (x i l : ℕ) : px x (i+l) = px x i * px (step^[i] x) l := by
  unfold px
  rw [split_ones,pow_add,pow_add,mul_div_mul_comm]

theorem ps_add (x i l : ℕ) :
    ps x (i+l) = ps x i + px x i * ps (step^[i] x) l := by
  unfold ps
  rw [px_add,show step^[i+l] x = step^[l] (step^[i] x) by
    rw [Nat.add_comm, iterate_add_apply]]
  ring

theorem ps_word (x i : ℕ) :
    ps x i = intercept i (word i x) / (3:ℚ)^ones (word i x) := by
  have e : (2:ℚ)^i * step^[i] x = 3^ones (word i x) * x + intercept i (word i x) :=
    by exact_mod_cast affine_word i x
  unfold ps px
  field_simp
  linarith

theorem along_eq (x : ℕ) (u : ℚ) (i : ℕ) : along x u i = step^[i] x + u / px x i := by
  unfold along px
  field_simp

theorem along_prefix (x : ℕ) (b : ℚ) (i : ℕ) :
    px x i * along x (-b) i = x + ps x i - b := by
  rw [along_eq,ps]
  have := px_ne x i
  field_simp
  ring

theorem along_height (x : ℕ) (u : ℚ) (i j : ℕ) :
    ratHeight (along x u i) ≤ |(i:ℝ)-j| * Real.log 4 + ratHeight (along x u j) := by
  have p (r : ℚ) : 0 < (ratSize r : ℝ) := by
    exact_mod_cast r.den_pos.trans_le (le_max_right r.num.natAbs r.den)
  have lim : (ratSize (along x u i):ℝ) ≤
      4^(i-j+(j-i)) * (ratSize (along x u j):ℝ) := by exact_mod_cast along_size x u i j
  have l := Real.log_le_log (p _) lim
  rw [Real.log_mul (by positivity) (p _).ne',Real.log_pow] at l
  have e : ((i-j+(j-i):ℕ):ℝ) = |(i:ℝ)-j| := by
    rcases le_total i j with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rwa [e] at l

theorem px_height (x i : ℕ) :
    ratHeight (px x i) ≤ i * (Real.log 2 + Real.log 3) := by
  unfold px
  apply (Arithmetic.ht_div _ _).trans
  have h : (ones (word i x):ℝ) ≤ i := by exact_mod_cast ones_le i x
  have h2 : ratHeight 2 = Real.log 2 := by simpa using Arithmetic.ht_nat 2
  have h3 : ratHeight 3 = Real.log 3 := by simpa using Arithmetic.ht_nat 3
  rw [Arithmetic.ht_pow,Arithmetic.ht_pow,h2,h3,mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h log_three_pos.le)

theorem ratio_height (x i j : ℕ) :
    ratHeight (px x j / px x i) ≤ |(j:ℝ)-i| * (Real.log 2 + Real.log 3) := by
  wlog le : i ≤ j generalizing i j
  · rw [abs_sub_comm,← Arithmetic.ht_inv,inv_div]
    exact this j i (le_of_not_ge le)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [px_add,mul_div_cancel_left₀ _ (px_ne _ _),Nat.cast_add,add_sub_cancel_left,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact px_height _ _

theorem shift_height (x i j : ℕ) :
    ratHeight (px x j / px x i * step^[j] x - step^[i] x) ≤
      |(j:ℝ)-i| * Real.log 4 := by
  let u : ℚ := -(px x j * step^[j] x)
  have h := along_height x u i j
  have z : along x u j = 0 := by
    rw [along_eq]
    unfold u
    have := px_ne x j
    field_simp
    ring
  have e : along x u i = -(px x j / px x i * step^[j] x - step^[i] x) := by
    rw [along_eq]
    unfold u
    ring
  simpa only [z,e,Arithmetic.ht_zero,Arithmetic.ht_neg,add_zero,abs_sub_comm (i:ℝ)]
    using h

/-- A single invertible action on the observation, with a logarithmic
height budget h. -/
def Jump (h : ℝ) (p q : Point) : Prop :=
  ∃ a b : ℚ, a ≠ 0 ∧ ratHeight a ≤ h ∧ ratHeight b ≤ h ∧
    q.x = p.x*a ∧ q.s = p.s + p.x*b ∧ a*q.n = (p.n:ℚ) + b

def cost : ℝ := Real.log 2 + Real.log 3 + Real.log 4
theorem cost_pos : 0 < cost := add_pos (add_pos log_two_pos log_three_pos)
  (Real.log_pos (by norm_num))

theorem shortcut_jump (x i j : ℕ) :
    Jump (|(j:ℝ)-i| * cost) (shortcut x i) (shortcut x j) := by
  let a := px x j / px x i
  let b := a*step^[j] x - step^[i] x
  refine ⟨a,b,div_ne_zero (px_ne _ _) (px_ne _ _),
    (ratio_height x i j).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.log_nonneg (by norm_num))) (abs_nonneg _)),
    (shift_height x i j).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (add_pos log_two_pos log_three_pos).le) (abs_nonneg _)),?_,?_,?_⟩
  · exact (mul_div_cancel₀ _ (px_ne _ _)).symm
  · dsimp [shortcut,ps,b,a]
    have := px_ne x i
    field_simp
    ring
  · dsimp [shortcut,b]
    ring

theorem Jump.mono {p q : Point} {h h' : ℝ} (e : Jump h p q) (l : h ≤ h') : Jump h' p q := by
  obtain ⟨a,b,nz,ha,hb,rest⟩ := e
  exact ⟨a,b,nz,ha.trans l,hb.trans l,rest⟩

theorem Jump.refl (p : Point) : Jump 0 p p := by
  refine ⟨1,0,one_ne_zero,?_,?_,?_,?_,?_⟩ <;> simp

theorem Jump.trans {p q r : Point} {h l : ℝ} (u : Jump h p q) (v : Jump l q r) :
    Jump (2*h+l+Real.log 2) p r := by
  obtain ⟨a,b,na,ha,hb,x,s,n⟩ := u
  obtain ⟨c,d,nc,hc,hd,x',s',n'⟩ := v
  refine ⟨a*c,b+a*d,mul_ne_zero na nc,?_,?_,?_,?_,?_⟩
  · linarith [Arithmetic.ht_mul a c,Arithmetic.ht_nonneg a,log_two_pos]
  · linarith [Arithmetic.ht_add b (a*d),Arithmetic.ht_mul a d]
  · rw [x',x,mul_assoc]
  · rw [s',s,x]
    ring
  · rw [mul_assoc,n',mul_add,n,add_assoc]

/-- The point inserted after an odd date in the ordinary clock. -/
def attached (p : Point) : Point := ⟨3*p.n+1,p.s+p.x/3,p.x/3⟩

theorem attached_jump (p : Point) : Jump (Real.log 3) p (attached p) := by
  have h : ratHeight (1/3) = Real.log 3 := by
    rw [one_div,Arithmetic.ht_inv]
    simpa using Arithmetic.ht_nat 3
  refine ⟨1/3,1/3,by norm_num,h.le,h.le,?_,?_,?_⟩ <;>
    dsimp [attached] <;> push_cast <;> ring


end Finite
end Crossings
