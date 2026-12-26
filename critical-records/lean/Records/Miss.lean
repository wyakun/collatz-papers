module

public import Records.Frame

/-! All terms on the missed-record side are explicit. This estimate involves no Diophantine input and no cell conditioning. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open Collatz.Bridge (decay)

def missCost (A κ : ℝ) (S n p k J m : ℕ) (B U : ℝ) :=
  A * exp (-κ*B) * decay S + (middlePrice S n J m B U + (rare p + rare p + slope^k))

theorem miss_price :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : ℝ, 0 ≤ D → ∃ A : ℝ, 0 < A ∧
      ∀ {S n : ℕ} {cs : List Cut} (g : Layout S cs) (M : MatchingAt)
        (p m J k : ℕ) (t B U ε : ℝ), Valid M → g.Fixed p → 0 < m → m < n → J ≤ m →
        k ≤ S → k+m ≤ n → 4*(m+1) ≤ p → S*exp (-U)/3 ≤ ε → 4*ε < 1/3^k → 0 ≤ B → 0 ≤ U →
        |n*log 3-S*log 2| ≤ D →
      prob slope (g.missed M n (actual n t) (screen n p m J t B U ε)) ≤
        missCost A κ S n p k J m B U := by
  obtain ⟨κ,hk,H⟩ := global_bound
  refine ⟨κ,hk,?_⟩
  intro D hD
  obtain ⟨A,ha,H⟩ := H D hD
  refine ⟨A,ha,?_⟩
  intro S n cs g M p m J k t B U ε hv hg hm hn hj hks hkn hp hε ht hb hu hd
  have hl : 0 < log 3 := log_pos (by norm_num)
  have hth : prob slope (thin n m t (-ε) (3*ε) (S := S)) ≤ slope^k := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hks
    exact thin_bound hkn (by linarith) t
  unfold missCost
  apply (missed_split g M n t B _).trans
  apply add_le_add (H g M t B hv (by omega) hd)
  apply le_trans _ (add_le_add (middle_bound (div_nonneg hb hl.le)
    (show 0 ≤ U/log 3+1 by positivity) S J m (n-S*slope)) (add_le_add (reserve_bad hg.1 hp) hth))
  apply (remove_event _ _).trans
  apply add_le_add le_rfl
  apply (remove_event _ _).trans
  apply add_le_add le_rfl
  apply prob_mono slope_bias
  rintro x ⟨⟨hx,hu'⟩,hr⟩
  exact thin_cover g hv hg hm hn hj hε hx hu' (not_not.mp hr)

end
end Collatz.B2
