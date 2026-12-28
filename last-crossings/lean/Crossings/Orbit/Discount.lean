module
public import Crossings.Orbit.Decompose

/-! Discounts from fixed odd primes at the beginning of a packing. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

/-- The remaining places after deleting the real place and 2 are
precisely the odd primes. The sum also converges for non-integers. -/
def oddMass (Y : W.scale.L) :=
  ∑' v : {v : Place // v ∉ ({none,v2} : Finset Place)}, W.scale.w v.val Y

theorem oddMass_nonneg {Y : W.scale.L} {y : ℕ → ℕ}
    (hy : seq U (fun n => (y n : ℚ)) = Y.val) : 0 ≤ W.oddMass Y := by
  refine tsum_nonneg ?_
  rintro ⟨_|p,hp⟩
  · simp at hp
  · exact W.scale.w_nat hy p

/-- Exact start cost identity. -/
theorem odd_cost {c : W.scale.L} (hi : Within U J i) (li : Lim U H i t)
    (saving : W.Saving t c) :
    W.scale.w v2 (W.N i + c) + W.scale.e (W.N i + c)⁻¹ =
      W.p t - W.oddMass (W.N i + c) := by
  obtain ⟨_,hO,hinf⟩ := W.adjusted_start hi li saving
  rw [W.scale.e_inv hO,← (W.scale.summable _).sum_add_tsum_subtype_compl {none,v2},
    Finset.sum_insert (by simp [v2]),Finset.sum_singleton,hinf]
  unfold oddMass
  ring

theorem pack_prime_discount (exchange : W.Exchange)
    (hi : Within U J i) (hj : Within U J j) (li : Lim U H i t) (lj : Lim U H j u)
    (m : 0 < low W.p t u) {L : Family} (P : Packed W.BClass t u L)
    {c : W.scale.L} (hc : c ∈ W.scale.B) (saving : W.Saving t c) :
    log 2 * len L + W.scale.w v2 (W.N j) ≤
      W.p t - W.oddMass (W.N i + c) + gaps W.p t u L := by
  rw [← W.odd_cost hi li saving]
  exact W.pack_adjusted exchange hi hj li lj m P hc saving

theorem odd_weight {Y : W.scale.L} {y : ℕ → ℕ}
    (hy : seq U (fun n => (y n : ℚ)) = Y.val)
    (odd : ∀ᶠ n in (U : Filter ℕ), Odd (y n)) : W.scale.w v2 Y = 0 := by
  have h := W.scale.w_spec' v2 (x := Y) hy
  refine neg_eq_zero.mp (h.unique ((W.scale.rate_const 0).congr ?_))
  filter_upwards [odd] with n hn
  have a := (padicNorm.nat_eq_one_iff (p := 2) (y n)).mpr (Nat.not_even_iff_odd.mpr hn ∘
    even_iff_two_dvd.mpr)
  simp [lv,two,localAbs,a]

/-- The start charge vanishes only at the original date in this
version. All other intervals retain their ordinary estimate. -/
def discounted (t : ℝ) : ℝ := if t = 0 then 0 else W.p t

@[simp] theorem discounted_zero : W.discounted 0 = 0 := by simp [discounted]

theorem budget_adjusted (exchange : W.Exchange) {c : W.scale.L}
    (hc : c ∈ W.scale.B) (saving : W.Saving 0 c)
    (cost : W.scale.w v2 (W.N 0 + c) + W.scale.e (W.N 0 + c)⁻¹ = 0) :
    Budget W.p W.T W.BClass W.discounted := by
  intro a b ha hab hb m L P
  rw [discounted]
  split_ifs with h
  · subst a
    have lb := W.date_lim (t := b) ⟨hab,hb⟩
    have bound := W.pack_adjusted exchange (i := 0) (Eventually.of_forall fun _ => Nat.zero_le _)
      (W.at_date b) (W.lim_const 0) lb m P hc saving
    rw [cost] at bound
    exact (le_add_of_nonneg_right (W.N_fin _ two)).trans bound
  · exact W.budget_of_exchange exchange a b ha hab hb m L P

theorem budget_odd (exchange : W.Exchange) {c : W.scale.L}
    (hc : c ∈ W.scale.B) (saving : W.Saving 0 c)
    (unit : (W.N 0 + c)⁻¹ ∈ W.scale.O) {y : ℕ → ℕ}
    (hy : seq U (fun n => (y n : ℚ)) = (W.N 0 + c).val)
    (odd : ∀ᶠ n in (U : Filter ℕ), Odd (y n)) :
    Budget W.p W.T W.BClass W.discounted := by
  apply W.budget_adjusted exchange hc saving
  rw [W.odd_weight hy odd,(W.scale.mem_O _).mp unit,add_zero]

end Crossings.Geometry.Window
