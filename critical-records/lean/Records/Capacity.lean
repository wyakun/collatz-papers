module

public import Records.Shells

/-! A common linear range for shell depth and future bits. Any fixed number of additional free bits is harmless once the depth is large enough. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def reach (v : ℝ) := min (1/2) (v/2)
lemma reach_pos (hv : 0 < v) : 0 < reach v := by unfold reach; positivity

structure Capacity (D v : ℝ) (n p : ℕ) : Prop where
  hd : 0 ≤ D
  hn : 4 ≤ n
  hx : 1 ≤ Scale.x n
  band : ∀ S ∈ Band.slots D n, n ≤ S
  room : D+p+1 ≤ (v/2)*n

lemma capacity (hd : 0 ≤ D) (hv : 0 < v) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, Capacity D v n p := by
  filter_upwards [eventually_ge_atTop 4,Scale.x_large 1,Band.slots_large hd,
    Scale.log_small (by positivity : 0 < v/2) (D+p+1) 0] with n hn hx hb hr
  exact ⟨hd,hn,hx,fun S hS => (hb S hS).1,by simpa using hr⟩

lemma short (hj : (j:ℝ) ≤ reach v*n) : 2*j ≤ n := by
  have h := hj.trans (mul_le_mul_of_nonneg_right
    (min_le_left (1/2:ℝ) (v/2)) (Nat.cast_nonneg n))
  exact_mod_cast (show 2*(j:ℝ) ≤ n by linarith)

lemma Capacity.enough (h : Capacity D v n p) (hs : S ∈ Band.slots D n)
    (hj : (j:ℝ) ≤ reach v*n) : j ≤ S :=
  le_trans (show j ≤ n by have := short hj; omega) (h.band S hs)

lemma Capacity.small (h : Capacity D v n p) (hs : S ∈ Band.slots D n)
    (hj : (j:ℝ) ≤ reach v*n) : 1/(side S j:ℝ) ≤ err n := by
  have hn := h.hn
  have hx := h.hx
  have hh := short hj
  have hl : S-j < side S j := Nat.lt_two_pow_self
  have hs' := h.band S hs
  have ht : (n:ℝ) ≤ 2*side S j := by exact_mod_cast (show n ≤ 2 * side S j by omega)
  have h₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : √(n:ℝ) ≤ (side S j:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hp : 0 < (n:ℝ) := by linarith
  rw [err]
  exact div_le_div₀ (zero_le_one.trans (one_le_pow₀ hx)) (one_le_pow₀ hx) (by positivity) h₂

lemma Capacity.pay (h : Capacity D v n p) (hs : S ∈ Band.slots D n)
    (hj : (j:ℝ) ≤ reach v*n) (hm : (j:ℝ)+k ≤ reach v*n+p) (a : ℝ) :
    (blank a (side S j)).need n (k+1) ≤ v*n := by
  have hS := h.enough hs hj
  have hl := (abs_le.mp (Band.in_slots.mp hs)).1
  have hr := h.room
  have hd := h.hd
  have hv := mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (v/2))
    (Nat.cast_nonneg (α := ℝ) n)
  have he : log (side S j:ℝ)/log 2 = (S:ℝ)-j := by
    rw [side,power_two,Real.log_exp,mul_div_cancel_left₀ _ log2.ne',Nat.cast_sub hS]
  rw [blank_need,he,Nat.cast_add,Nat.cast_one]
  unfold reach at hm
  apply le_trans (add_le_add_right (max_le
    (show 0 ≤ D+j by positivity) (by linarith only [hl])) _)
  linarith only [hm,hv,hr]

lemma Capacity.strip (h : Capacity D v n p) (hs : S ∈ Band.slots D n)
    (hj : (j:ℝ) ≤ reach v*n) : Strip D v n S (side S j) :=
  ⟨hs,side_pos _ _,side_limit _ _,h.pay (k := 0) hs hj (by push_cast; linarith) 0,
    h.small hs hj⟩

lemma Capacity.budget (h : Capacity D v n p)
    (hj : (j:ℝ) ≤ reach v*n) (hm : (j:ℝ)+k ≤ reach v*n+p) (α : ℝ) :
    Budget (window j) α D v n k :=
  fun _ hs => ⟨blank_valid (side_real _ _).le (side_real _ _),h.pay hs hj hm _⟩

theorem shell_law (h : Ready α D v δ u c B C n) (r : Capacity D v n p)
    (hj : (j:ℝ) ≤ reach v*n) (hm : (j:ℝ)+k ≤ reach v*n+p)
    (ht : 0 ≤ t) (hu : t ≤ u) :
    Law (shell D n j t) n k (portionSize j * Band.mass D n t) (C*ratio D c) δ :=
  h.flat (r.budget hj hm α) (part_pos j) (fun _ hs => side_weight (r.enough hs hj)) ht hu

end Energy

end
end Collatz.B2
