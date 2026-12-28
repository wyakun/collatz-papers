module
public import Crossings.Orbit.Setup
public import Crossings.Orbit.Classes
public import Crossings.Orbit.Approx
public import Crossings.Gap.Exchange

/-! Packing and the geometric parts of the crossing theorem, specialized to the rational scale. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

/-- Specialized exchange has only the general rational Subspace
Theorem as input. -/
theorem exchange (st : Schlickewei) : W.Exchange := by
  intro Y Z f n G hy hz hyO hzO hfB hfO hG hf hg eq
  exact (W.scale.data st).shorterr none v2 (by simp) Finset.univ G hy hz hyO hzO hfB hfO
    (fun i _ => hG i) hf (fun i _ => hg i) eq

/-- Proposition 4.3 with an arbitrary subwindow and any representatives
of its endpoints, keeping the actual terminal two-adic value. -/
theorem packing (st : Schlickewei) (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) (m : 0 < low W.p t u)
    {L : Family} (P : Packed W.BClass t u L) :
    log 2 * len L + W.scale.w v2 (W.N j) ≤ W.p t + gaps W.p t u L :=
  W.pack_bound (W.exchange st) hi hj li lj m P

theorem budget (st : Schlickewei) : Budget W.p W.T W.BClass W.p :=
  W.budget_of_exchange (W.exchange st)

/-- All fixed odd prime valuations appear with their actual limiting
multiplicities, with the same terminal term as before. -/
theorem prime_discount (st : Schlickewei) (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) (m : 0 < low W.p t u)
    {L : Family} (P : Packed W.BClass t u L) {c : W.scale.L}
    (hc : c ∈ W.scale.B) (saving : W.Saving t c) :
    log 2 * len L + W.scale.w v2 (W.N j) ≤
      W.p t - W.oddMass (W.N i + c) + gaps W.p t u L :=
  W.pack_prime_discount (W.exchange st) hi hj li lj m P hc saving

/-- The odd-unit refinement uses the very same surviving set. -/
theorem odd_crossings (st : Schlickewei) (h : 0 < W.h₀) {c : W.scale.L}
    (hc : c ∈ W.scale.B) (saving : W.Saving 0 c)
    (unit : (W.N 0 + c)⁻¹ ∈ W.scale.O) {y : ℕ → ℕ}
    (hy : seq U (fun n => (y n : ℚ)) = (W.N 0 + c).val)
    (odd : ∀ᶠ n in (U : Filter ℕ), Odd (y n)) : W.RefinedCrossings W.Shadow :=
  W.refined_crossings (W.budget_odd (W.exchange st) hc saving unit hy odd) W.link h
    W.discounted_zero

/-- Geometric and sampling conclusions for any arithmetic event satisfying
the stated measurable sections and dependence on each removed component. -/
theorem crossing_event (st : Schlickewei) {P : Event}
    (event : EventData W.T W.BClass P) (dep : W.Dependent W.Shadow P) :
    W.LastCrossings W.Shadow P :=
  W.last_crossings (W.budget st) W.link event (W.light st) dep

theorem full_packing (st : Schlickewei) (h : 0 < W.h₀) {L : Family}
    (P : Packed W.BClass 0 W.T L) :
    log 2 * len L + W.scale.w v2 (W.N J) ≤ W.p₀ + gaps W.p 0 W.T L := by
  rw [← W.p_zero]
  exact W.packing st (i := 0) (Eventually.of_forall fun _ => Nat.zero_le _)
    (Eventually.of_forall fun _ => le_rfl) (W.lim_const 0) W.duration h P

/-- The level packing estimate applies to arbitrary pairs in single
classes. The condition of staying in a removed interval is unnecessary. -/
theorem shortmass (st : Schlickewei) {a b : ℝ} {L : Family}
    (ha : a ∈ W.band) (hb : b ∈ W.band)
    (P : Packed (fun c d => W.BClass (W.q c) (W.q d)) a b L) :
    gamma / (gamma-1) * len L ≤ len L + log 2 * len (mapped W.q L) ∧
    len L + log 2 * len (mapped W.q L) ≤ b ∧
    gamma / (gamma-1) * (len L + log 2 * weight W.e L) =
      len L + log 2 * len (mapped W.q L) := by
  have T : Packed (fun c d => c ∈ W.band ∧ d ∈ W.band) a b L :=
    P.mono (fun _ _ l h r _ => ⟨W.closed_band ha hb ⟨l,h.trans r⟩,
      W.closed_band ha hb ⟨l.trans h,r⟩⟩)
  have M : Packed W.BClass (W.q a) (W.q b) (mapped W.q L) :=
    P.map W.q_mono (fun _ _ _ h => h)
  have sum := W.budget st _ _ (W.q_mem _).1 M.le (W.q_mem b).2 (W.cuts_pos ha P.le) _ M
  rw [W.p_q ha,W.q_gaps ha hb T] at sum
  have g : 0 < gamma-1 := sub_pos.mpr gamma_range.1
  have h : 0 ≤ weight W.e L ∧ gamma * (len L + log 2 * weight W.e L) =
      (gamma-1) * (len L + log 2 * len (mapped W.q L)) := by
    clear M P sum ha
    induction L generalizing a with
    | nil => simp
    | cons p L ih =>
      obtain ⟨l,r⟩ := p
      rw [Packed] at T
      obtain ⟨ne,eq⟩ := ih T.2.2.2
      rw [mapped_cons,weight_cons,len_cons,len_cons]
      exact ⟨add_nonneg (W.e_nonneg T.2.1) ne,
        by linarith [W.e_gain T.2.2.1.1 T.2.2.1.2 T.2.1]⟩
  have m : gamma / (gamma-1) * (len L + log 2 * weight W.e L) =
      len L + log 2 * len (mapped W.q L) := by
    rw [div_mul_eq_mul_div,h.2,mul_div_cancel_left₀ _ g.ne']
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg log_two_pos.le h.1))
    (div_nonneg (zero_lt_one.trans gamma_range.1).le g.le)).trans_eq m,by linarith,m⟩

/-- Endpoint version using the unscaled bit inequalities. -/
theorem time_event (V : Window U (Finite.size J) J x) (st : Schlickewei)
    {P : Event} {ε : ℝ} (classes : TimeClasses V.T V.BClass)
    (event : EventData V.T V.BClass P) (eps : 0 < ε)
    (e : ∀ᶠ n in (U : Filter ℕ), Finite.endpointHyp ε (x n) (J n)) :
    V.TimeCrossings V.BClass P ε :=
  V.time_scaled (V.budget st) classes event eps e

end Crossings.Geometry.Window
