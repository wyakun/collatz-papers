module

public import Records.CutGap
public import Records.Fibre
public import Records.Local

/-! Section 8. A common exponent for the two terminal estimates, including negative exteriors and arbitrary conventions at the ends of arcs. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Rees Exchange
open GapLaw (radius)
variable {δ K B v : ℝ} {n D u a L : ℕ} {cs : List Cut}

/-- The exterior is reduced at each test modulus. Both parameters may
depend on the total count of the remaining bits. -/
def signed_tests (o : Sides) (cs : List Cut) (u a : ℕ)
    (c : ℕ → ℕ) (z : ℕ → ℤ) (x : Bits L) :=
  ∀ i ∈ cs, o.test i (a + count x + c (count x))
    ((z (count x) % (N i.b:ℤ)).toNat + N u * M (c (count x)) * num x)

lemma signed_flexible (free : ∀ j ≥ D, FreeAt B v j)
    (fit : Fits B v D u a L cs) (o : Sides) (c : ℕ → ℕ) (z : ℕ → ℤ) :
    prob slope (signed_tests (L := L) o cs u a c z) ≤ cost cs := by
  choose W hW using fun k => signed_exterior cs (z k)
  apply le_trans _ (flexible_peel free fit c W)
  apply prob_mono slope_bias
  intro x hx
  refine ⟨rfl,?_⟩
  intro i hi
  have hn : 0 < (N i.b : ℤ) := by exact_mod_cast N_pos i.b
  have he : (z (count x) % (N i.b:ℤ)).toNat ≡ W (count x) [MOD N i.b] := by
    rw [← Int.natCast_modEq_iff,Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
    exact (Int.mod_modEq _ _).trans (hW _ i hi)
  have ht := o.outer i _ (hx i hi)
  rw [Interior.angle_congr (he.add_right (N u * M (c (count x)) * num x))] at ht
  exact ht

/-- Both estimates are uniform in the exterior and in the chosen count.
The fixed-count event is obtained by restriction, with no local probability
in the denominator. -/
theorem signed_peel (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n : ℕ in atTop, ∀ {u a L : ℕ} {cs : List Cut},
      Windows δ K n (u+L) cs → (∀ i ∈ cs, (u:ℝ)+δ*n ≤ (min i.b (u+L) : ℕ)) →
      1/radius e n ≤ volume cs → a ≤ u → ∀ (o : Sides),
      (∀ (k c : ℕ) (z : ℤ), prob slope (fun x : Bits L =>
        count x = k ∧ signed_tests o cs u a (fun _ => c) (fun _ => z) x) ≤
          3^cs.length * volume cs) ∧
      (∀ (c : ℕ → ℕ) (z : ℕ → ℤ), prob slope (signed_tests (L := L) o cs u a c z) ≤
          3^cs.length * volume cs) := by
  obtain ⟨v,hv,h⟩ := free_at_large lines logs (show 0 < 2*K/δ by positivity)
  obtain ⟨D,hD⟩ := eventually_atTop.mp h
  refine ⟨min v (1/3600)*δ,by positivity,?_⟩
  obtain ⟨T,hT⟩ := exists_nat_gt (((max D 3600:ℕ):ℝ)/δ)
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop 0] with n hn hn'
  intro u a L cs win gap hw ha o
  have ht : ((max D 3600:ℕ):ℝ) ≤ δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hT.le.trans (by exact_mod_cast hn))
  have fit := ((win.from_gap hδ hn' gap).fit hv hδ hK ht hw).lower ha
  have hb := signed_flexible hD fit o
  refine ⟨?_,hb⟩
  intro k c z
  exact (prob_mono slope_bias (fun _ h => h.2)).trans (hb (fun _ => c) (fun _ => z))

end
end Collatz.B2
