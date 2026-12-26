module

public import Records.InitialScales
public import Records.Trials

/-! Simultaneous parameter choice for both replacements. The choices are made before the cell and the time horizon are supplied. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale

/-- Numerical data for a fixed n. No entry depends on the cell, the margin
or the duration. -/
structure Params where
  B : ℝ
  U : ℝ
  ε : ℝ
  k : ℕ
  L : ℕ
  E : ℕ
  R : ℕ
  W : ℕ
  Q : ℕ
  g : ℕ

def Params.H (z : Params) := z.L + z.E
def Params.u (z : Params) (J : ℕ) := 2*J+z.E

structure Good (δ κ C : ℝ) (n : ℕ) (z : Params) : Prop where
  b0 : 0 ≤ z.B
  u0 : 0 ≤ z.U
  eps : 0 < z.ε
  ba : z.B ≤ C*x n
  ua : z.U ≤ C*x n
  depth : exp (-κ*z.B) ≤ unit n
  thin : slope^z.k ≤ unit n
  reserve : 4*z.ε < 1/3^z.k
  ksmall : (z.k:ℝ) ≤ δ*n
  Lsmall : (z.H:ℝ) ≤ δ*n
  positive : 0 < z.L
  leave : (z.Q:ℝ)*trial n ≤ δ*n
  lower : exp z.B ≤ 2^z.E
  upper : (2:ℝ)^z.L*(1+n)^2 < z.ε*exp z.U
  reverse : (2:ℝ)^z.L*exp z.B*(1+n)^2 ≤ 2^z.E*z.ε
  trunc : ∀ S : ℕ, (S:ℝ) ≤ 3*n → S*exp (-z.U)/3 ≤ z.ε
  offset : ∀ S : ℕ, (S:ℝ) ≤ 3*n → spanCost n S z.B z.ε ≤ z.W
  span : ∀ S : ℕ, (S:ℝ) ≤ 3*n → 2^z.L*spanCost n S z.B z.ε ≤ z.R
  diagonal : ∀ S l : ℕ, (S:ℝ) ≤ 3*n → l ≤ n →
    exp (4*a n*l*log 3) * (peakBudget S z.B + 2^z.L*exp z.B/3) < 2^trial n
  large : ∀ S : ℕ, (S:ℝ) ≤ 3*n → largePrice S n z.W z.L ≤ unit n
  run : ∀ l : ℕ, δ*n ≤ l → l ≤ n →
    warningPrice (a n) l z.H z.R (trial n) z.Q ≤ 2*unit n ∧
    ((candidates l z.H z.R).card:ℝ)*(driftPrice z.H z.g z.Q+odds^z.g) ≤ 2*unit n

variable {κ δ : ℝ}
/-- A single polynomial bound for the factors which precede the three
exponential tails and the factor in the diagonal size bound. -/
def work (n H R L : ℕ) (B : ℝ) :=
  2*((n:ℝ)+1) + size n H R * (((n:ℝ)+1)*3^H) + size n H R * exp (tilt*H) +
    (3*n*exp B + 2^L*exp B)

set_option maxHeartbeats 1200000 in
theorem choose_bounded (hκ : 0 < κ) (hd : 0 < δ) :
    ∃ C F : ℝ, 0 < C ∧ 0 < F ∧ ∀ᶠ n : ℕ in atTop, ∃ z : Params,
      Good δ κ C n z ∧ work n z.H z.R z.L z.B ≤ exp (F*x n) := by
  obtain ⟨B,T,k,L,hb,ht,hk,hl,h₀⟩ := initial hκ
  have hw := box_poly hb ht
  let W := fun n => box n (B n) (T n)
  let R := fun n => 2^L n * W n
  have h₂ := hl.power (by norm_num : (1:ℝ)<2)
  have hr : Poly (fun n => R n) := by simpa only [R,W,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h₂.mul hw
  have hn := ((poly_const zero_le_one).add poly_id).pow 2
  have hs := (poly_const (by norm_num : (0:ℝ) ≤ 3)).mul poly_id
  obtain ⟨E,hE,h₁⟩ := (hb.exponential.add
    (((h₂.mul hb.exponential).mul hn).mul ht.exponential)).double
  obtain ⟨v,hv,h₃⟩ := (((h₂.mul hn).add hs).mul ht.exponential).raise
  have h₄ := diag_small ((hs.mul hb.exponential).add (h₂.mul hb.exponential))
  have hH : Slow (fun n => ((L n+E n:ℕ):ℝ)) := by simpa only [Nat.cast_add] using hl.add hE
  obtain ⟨Q,g,h₅⟩ := trials hH hr hd
  have hsize := size_poly hH hr
  have htilt : 0 < tilt := by unfold tilt; linarith [slope_bounds.1]
  have ho := poly_id.add (poly_const zero_le_one)
  have ht₁ := (poly_const (show (0:ℝ)≤2 by norm_num)).mul ho
  have ht₂ := hsize.mul (ho.mul (hH.power (by norm_num : (1:ℝ)<3)))
  have ht₃ := hsize.mul (hH.scale htilt).exponential
  have ht₄ := (hs.mul hb.exponential).add (h₂.mul hb.exponential)
  obtain ⟨F,hF,hwork⟩ := (((ht₁.add ht₂).add ht₃).add ht₄).raise
  obtain ⟨c,hc,hb'⟩ := hb
  refine ⟨c+v,F,by positivity,hF,?_⟩
  filter_upwards [h₀,h₁,h₃,h₄,h₅,hb',hk.small hd,hH.small hd,x_large 1,hwork] with
    n h₀ h₁ h₃ h₄ h₅ hb' hk' hH' hx hw'
  obtain ⟨hB,hT,hgl,hth,hres,hL,hlong⟩ := h₀
  have hp := zero_lt_one.trans_le hx
  let z : Params := ⟨B n,v*x n,exp (-T n),k n,L n,E n,R n,W n,Q n,g n⟩
  refine ⟨z,?_,hw'.le⟩
  refine ⟨hB,show 0 ≤ v*x n by positivity,exp_pos _,
    hb'.2.trans (by gcongr; linarith),show v*x n ≤ (c+v)*x n by gcongr; linarith,
    hgl,hth,hres,hk',hH',hL,h₅.1,?_,?_,?_,?_,?_,?_,?_,hlong,h₅.2⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans h₁
  · dsimp [z]
    rw [exp_neg,inv_mul_eq_div,lt_div_iff₀ (exp_pos _)]
    apply lt_of_le_of_lt _ h₃
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · dsimp [z]
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact (le_add_of_nonneg_left (exp_pos _).le).trans h₁
  · intro S hS
    dsimp [z]
    rw [exp_neg,exp_neg]
    have hh : S*exp (T n) ≤ exp (v*x n) := by
        apply le_trans _ h₃.le
        exact mul_le_mul_of_nonneg_right (hS.trans (le_add_of_nonneg_left (by positivity))) (exp_pos _).le
    field_simp
    linarith only [hh,exp_pos (v*x n)]
  · exact fun S hS => span_box hS
  · intro S hS
    dsimp [z,R,W]
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (span_box hS) (by positivity)
  intro S l hS hl'
  apply lt_of_le_of_lt _ (h₄ l hl')
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  dsimp [z,peakBudget]
  linarith only [mul_le_mul_of_nonneg_right hS (exp_pos (B n)).le,
    show (0:ℝ) ≤ n*exp (B n) by positivity,show (0:ℝ) ≤ 2^L n*exp (B n) by positivity]

theorem choose (hκ : 0 < κ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ z : Params, Good δ κ C n z := by
  obtain ⟨C,F,hC,_,h⟩ := choose_bounded hκ hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n h
  obtain ⟨z,hz,_⟩ := h
  exact ⟨z,hz⟩
end Scale

end
end Collatz.B2
