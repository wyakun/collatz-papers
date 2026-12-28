module
public import Crossings.Orbit.Piece

/-! The selected and intervening columns in Proposition 4.3. Repeated and endpoint cuts are allowed. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

variable {a b : ℝ} {o : ℕ → ℕ} {L : Family}

/-- Split an interval, writing the contribution of all selected pieces as
one member of B. The finite vector records every intervening piece,
including a possible zero at either endpoint. -/
theorem decompose (ho : Within U J o) (hi : Within U J i) (hj : Within U J j)
    (lo : Lim U H o a) (li : Lim U H i t) (lj : Lim U H j b)
    (at_ : a ≤ t) (m : 0 < low W.p a b) (P : Packed W.BClass t b L) :
    ∃ (f : W.scale.L) (n : ℕ) (G : Fin n → W.scale.L),
      f ∈ W.scale.B ∧ W.Saving a f ∧ (∀ k, W.Saving a (G k)) ∧
      W.piece o i j = f + ∑ k, G k ∧
      ∑ k, W.scale.e (G k)⁻¹ ≤ (b-t-len L)*log 2 + gaps W.p t b L := by
  have ha := (W.lim_mem ho lo).1
  have hb := (W.lim_mem hj lj).2
  induction L generalizing t i with
  | nil =>
    obtain ⟨h,g⟩ := W.piece_estimate ho hi hj lo li lj at_ P.le le_rfl m
    refine ⟨0,1,fun _ => W.piece o i j,W.scale.B.zero_mem,W.zero_saving _,fun _ => h,
      by simp,?_⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul,len_nil,sub_zero,gaps]
    linarith
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    have rb := P.2.2.2.le
    have al := at_.trans P.1
    have ar := al.trans P.2.1
    have ll := W.date_lim (t := l) ⟨ha.trans al,(P.2.1.trans rb).trans hb⟩
    have lr := W.date_lim (t := r) ⟨ha.trans ar,rb.trans hb⟩
    obtain ⟨f,n,G,hf,sf,sg,eq,cost⟩ := ih (W.at_date r) lr ar P.2.2.2
    obtain ⟨h,g⟩ := W.piece_estimate ho hi (W.at_date l) lo li ll at_ P.1 (P.2.1.trans rb) m
    have h' := (W.piece_estimate ho (W.at_date l) (W.at_date r) lo ll lr al P.2.1 rb m).1
    refine ⟨W.piece o (W.date l) (W.date r) + f,n+1,
      Fin.cons (W.piece o i (W.date l)) G,W.scale.B.add_mem (W.piece_base o P.2.2.1) hf,
      h'.add sf,?_,?_,?_⟩
    · intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa using h
      · simpa using sg j
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ]
      have e : W.piece o i j = W.piece o i (W.date l) + W.piece o (W.date l) (W.date r) +
          W.piece o (W.date r) j := by unfold piece; ring
      rw [e,eq]
      ring
    · rw [Fin.sum_univ_succ,Fin.cons_zero,len_cons,gaps]
      simp only [Fin.cons_succ]
      linarith

/-- The local basis inequality specialized to the real place and the
place above two. It is discharged by the arithmetic data for the scale. -/
def Exchange : Prop :=
  ∀ {Y Z f : W.scale.L} {n : ℕ} (G : Fin n → W.scale.L),
    Y ≠ 0 → Z ≠ 0 → Y ∈ W.scale.O → Z ∈ W.scale.O →
    f ∈ W.scale.B → f ∈ W.scale.O → (∀ k, G k ∈ W.scale.O) →
    (f ≠ 0 → W.scale.w none Y < W.scale.w none f) →
    (∀ k, G k ≠ 0 → W.scale.w none Y < W.scale.w none (G k)) →
    Z = Y + f + ∑ k, G k →
    W.scale.w v2 Z - W.scale.w v2 Y ≤ W.scale.e Y⁻¹ + ∑ k, W.scale.e (G k)⁻¹

/-- Keep the exact terminal multiplicity. The start may be adjusted by
any sufficiently small element of the integral part of B. -/
theorem pack_adjusted (exchange : W.Exchange)
    (hi : Within U J i) (hj : Within U J j) (li : Lim U H i a) (lj : Lim U H j b)
    (m : 0 < low W.p a b) (P : Packed W.BClass a b L)
    {c : W.scale.L} (hc : c ∈ W.scale.B) (saving : W.Saving a c) :
    log 2 * len L + W.scale.w v2 (W.N j) ≤
      W.scale.w v2 (W.N i+c) + W.scale.e (W.N i+c)⁻¹ + gaps W.p a b L := by
  obtain ⟨f,n,G,hf,sf,sg,eq,cost⟩ := W.decompose hi hi hj li li lj le_rfl m P
  obtain ⟨nz,integ,level⟩ := W.adjusted_start hi li saving
  have sf' := sf.add saving.neg
  have nz' := mul_ne_zero (W.R_ne i j) (W.N_ne j)
  have integral := W.scale.O.mul_mem (W.R_unit i j).mem (W.N_int j)
  have s : W.R i j * W.N j = W.N i+c+(f + -c) + ∑ k, G k := by
    have d : W.piece i i j = W.R i j * W.N j - W.N i := by
      rw [piece,W.D_eq i j,D,sub_self,zero_div,sub_zero]
    rw [d] at eq
    rw [← sub_add_cancel (W.R i j * W.N j) (W.N i), eq]
    ring
  have h := exchange G nz nz' integ integral (W.scale.B.add_mem hf (W.scale.B.neg_mem hc))
    sf'.1 (fun k => (sg k).1) (by rw [level]; exact sf'.2)
    (fun k => by rw [level]; exact (sg k).2) s
  rw [W.terminal_weight hi hj li lj] at h
  linarith

theorem pack_bound (exchange : W.Exchange)
    (hi : Within U J i) (hj : Within U J j) (li : Lim U H i a) (lj : Lim U H j b)
    (m : 0 < low W.p a b) (P : Packed W.BClass a b L) :
    log 2 * len L + W.scale.w v2 (W.N j) ≤ W.p a + gaps W.p a b L := by
  have e := W.pack_adjusted exchange hi hj li lj m P W.scale.B.zero_mem (W.zero_saving _)
  rw [add_zero] at e
  exact e.trans (add_le_add (W.N_start hi li) le_rfl)

theorem budget_of_exchange (exchange : W.Exchange) : Budget W.p W.T W.BClass W.p := by
  intro a b ha hab hb m L P
  have la := W.date_lim (t := a) ⟨ha,hab.trans hb⟩
  have lb := W.date_lim (t := b) ⟨ha.trans hab,hb⟩
  exact (le_add_of_nonneg_right (W.N_fin _ two)).trans
    (W.pack_bound exchange (W.at_date a) (W.at_date b) la lb m P)

end Crossings.Geometry.Window
