module
public import Crossings.Orbit.CutWeights
public import Crossings.Geometry.Packing

/-! The real-place error and cost of one intervening piece with arbitrary time representatives. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

variable {a b : ℝ} {o : ℕ → ℕ}

/-- Distinct representatives of a single time may appear in either
order. Their slope is a unit of K and their translation lies in K. -/
theorem ordered_piece (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) (le : t ≤ u) (m : 0 < low W.p t u) :
    W.scale.w none (W.R i j) = W.p u - W.p t ∧
    low W.p t u - W.p t ≤ W.scale.w none (W.D i j) ∧
    W.scale.e (W.D i j)⁻¹ ≤ (u-t)*log 2 + W.p u - low W.p t u := by
  rcases le.eq_or_lt with rfl|lt
  · obtain ⟨r,d⟩ := W.same_time hi hj li lj
    simp only [W.scale.w_small _ r,W.scale.w_small _ d,
      W.scale.e_small (W.scale.K.inv_mem d),low_const,sub_self,zero_mul,zero_add,le_refl,
      and_self]
  · have h := ((W.lim_lt li lj lt).mono (fun _ e => e.le)).and hj
    exact ⟨W.R_inf h li lj m,W.D_inf h li lj m,W.D_lambda h li lj m⟩

/-- Intercept contribution in coordinates based at o. -/
def piece (o i j : ℕ → ℕ) : W.scale.L := W.D o j - W.D o i

theorem piece_product (o i j : ℕ → ℕ) :
    W.piece o i j = W.R o i * W.D i j := by
  apply mul_left_cancel₀ (W.X_ne o)
  rw [piece,mul_sub,W.D_mul,W.D_mul,← mul_assoc,W.R_mul,W.D_mul]
  ring

theorem piece_integral (o i j : ℕ → ℕ) : W.piece o i j ∈ W.scale.O :=
  W.scale.O.sub_mem (W.D_int o j) (W.D_int o i)

theorem piece_base (o : ℕ → ℕ) (h : W.BClass t u) :
    W.piece o (W.date t) (W.date u) ∈ W.scale.B := by
  have e : W.X o * W.piece o (W.date t) (W.date u) = W.S (W.date u) - W.S (W.date t) := by
    rw [piece,mul_sub,W.D_mul,W.D_mul]
    ring
  rw [← mul_div_cancel_left₀ (W.piece o _ _) (W.X_ne o),e]
  exact W.scale.B.div_mem h (W.X_B _)

/-- A zero contribution is permitted and carries no cost. -/
def Saving (a : ℝ) (g : W.scale.L) : Prop :=
  g ∈ W.scale.O ∧ (g ≠ 0 → -W.p a < W.scale.w none g)

theorem piece_estimate (ho : Within U J o) (hi : Within U J i) (hj : Within U J j)
    (lo : Lim U H o a) (li : Lim U H i t) (lj : Lim U H j u)
    (at_ : a ≤ t) (tu : t ≤ u) (ub : u ≤ b) (m : 0 < low W.p a b) :
    W.Saving a (W.piece o i j) ∧
      W.scale.e (W.piece o i j)⁻¹ ≤ (u-t)*log 2 + W.p u - low W.p t u := by
  have mt := m.trans_le (low_mono W.p_cont le_rfl at_ (tu.trans ub))
  have mu := m.trans_le (low_mono W.p_cont at_ tu ub)
  obtain ⟨_,w,cost⟩ := W.ordered_piece hi hj li lj tu mu
  constructor
  · refine ⟨W.piece_integral o i j,?_⟩
    rw [W.piece_product]
    intro ne
    rw [W.scale.w_mul _ (W.R_ne _ _) (right_ne_zero_of_mul ne),
      (W.ordered_piece ho hi lo li at_ mt).1]
    linarith
  · rw [W.piece_product,mul_inv]
    apply (W.scale.e_mul _ _).trans
    rw [(W.scale.mem_O _).mp (W.R_unit o i).inv.mem,zero_add]
    exact cost

theorem Saving.add {W : Window U H J x} {a : ℝ} {f g : W.scale.L}
    (hf : W.Saving a f) (hg : W.Saving a g) : W.Saving a (f+g) := by
  refine ⟨W.scale.O.add_mem hf.1 hg.1,?_⟩
  by_cases e : f = 0
  · rw [e,zero_add]
    exact hg.2
  by_cases d : g = 0
  · rw [d,add_zero]
    exact hf.2
  exact fun h => (lt_min (hf.2 e) (hg.2 d)).trans_le (W.scale.w_add none e d h)

theorem Saving.neg {W : Window U H J x} {a : ℝ} {f : W.scale.L}
    (hf : W.Saving a f) : W.Saving a (-f) := by
  refine ⟨W.scale.O.neg_mem hf.1,?_⟩
  intro h
  rw [W.scale.w_neg]
  exact hf.2 (neg_ne_zero.mp h)

theorem zero_saving (a : ℝ) : W.Saving a 0 := ⟨W.scale.O.zero_mem,fun h => False.elim (h rfl)⟩

/-- The initial adjustment need only be integral and exponentially
smaller than the initial state. -/
theorem adjusted_start (hi : Within U J i) (li : Lim U H i a)
    {c : W.scale.L} (hc : W.Saving a c) :
    W.N i + c ≠ 0 ∧ W.N i + c ∈ W.scale.O ∧ W.scale.w none (W.N i + c) = -W.p a := by
  have y := W.N_inf hi li
  by_cases h : c = 0
  · rw [h,add_zero]
    exact ⟨W.N_ne i,W.N_int i,y⟩
  have tiny := hc.2 h
  have ne : W.N i + c ≠ 0 := by
    intro e
    have t := eq_neg_of_add_eq_zero_left e
    rw [t,W.scale.w_neg] at y
    exact tiny.ne y.symm
  refine ⟨ne,W.scale.O.add_mem (W.N_int _) hc.1,le_antisymm ?_ ?_⟩
  · have z : W.N i + c + -c = W.N i := by ring
    have g := W.scale.w_add none ne (neg_ne_zero.mpr h) (z.trans_ne (W.N_ne i))
    rw [z,y,W.scale.w_neg] at g
    exact (min_le_iff.mp g).resolve_right tiny.not_ge
  · exact (le_min y.ge tiny.le).trans (W.scale.w_add _ (W.N_ne i) h ne)

theorem terminal_weight (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i a) (lj : Lim U H j b) :
    W.scale.w v2 (W.R i j * W.N j) = (b-a)*log 2 + W.scale.w v2 (W.N j) := by
  rw [W.scale.w_mul _ (W.R_ne _ _) (W.N_ne _),W.R_two hi hj li lj]

theorem B_sum_piece (h : t ≤ u) (ht : 0 ≤ t) (hu : u ≤ W.T)
    (m : 0 < low W.p t u) :
    W.Saving t (W.D (W.date t) (W.date u)) := by
  have lt := W.date_lim ⟨ht,h.trans hu⟩
  have lu := W.date_lim ⟨ht.trans h,hu⟩
  have r := W.ordered_piece (W.at_date t) (W.at_date u) lt lu h m
  exact ⟨W.D_int _ _,fun _ => by linarith [r.2.1]⟩

end Crossings.Geometry.Window
