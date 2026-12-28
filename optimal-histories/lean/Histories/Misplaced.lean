module

public import Histories.Groups
public import Histories.Missing

/-! A quantitative comparison for the observed array. The misplacement term uses limiting rather than current mass and is dominated by the summable limiting measure. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

/-- Only limiting mass that is present and sent to a different pair. -/
def misplacedAt (n x : ℕ) :=
  if x ∈ labels n ∧ seen n x ≠ tag x then atom x else 0

def misplaced (n : ℕ) := ∑' x, misplacedAt n x

def matchedAt (n x : ℕ) := if x ∈ labels n ∧ seen n x = tag x then atom x else 0

lemma misplaced_bounds (n x : ℕ) : 0 ≤ misplacedAt n x ∧ misplacedAt n x ≤ atom x := by
  unfold misplacedAt
  split <;> simp [atom_nn]

lemma misplaced_summable (n : ℕ) : Summable (misplacedAt n) :=
  Summable.of_nonneg_of_le (fun _ => (misplaced_bounds _ _).1)
    (fun _ => (misplaced_bounds _ _).2) atom_summable

theorem misplaced_finite (n : ℕ) :
    misplaced n = ∑ x ∈ labels n, if seen n x ≠ tag x then atom x else 0 := by
  rw [misplaced,tsum_eq_sum (s := labels n)]
  · exact sum_congr rfl fun x hx => by simp [misplacedAt,hx]
  exact fun x hx => by simp [misplacedAt,hx]

theorem misplaced_zero : Tendsto misplaced atTop (𝓝 0) := by
  have h : ∀ x, Tendsto (fun n => misplacedAt n x) atTop (𝓝 0) := by
    intro x
    by_cases hx : Permanent x
    · apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [seen_eventual x hx] with n hn
      simp [misplacedAt,hn]
    simp [misplacedAt,atom_zero hx]
  have he := tendsto_tsum_of_dominated_convergence (f := misplacedAt) (g := fun _ => 0)
    atom_summable h (Eventually.of_forall fun n x => by
      rw [Real.norm_of_nonneg (misplaced_bounds n x).1]
      exact (misplaced_bounds _ _).2)
  change Tendsto (fun n => ∑' x, misplacedAt n x) atTop (𝓝 0)
  simpa using he

lemma matched_bounds (n x : ℕ) : 0 ≤ matchedAt n x ∧ matchedAt n x ≤ atom x := by
  unfold matchedAt
  split <;> simp [atom_nn]

lemma matched_summable (n : ℕ) : Summable (matchedAt n) :=
  Summable.of_nonneg_of_le (fun _ => (matched_bounds _ _).1)
    (fun _ => (matched_bounds _ _).2) atom_summable

lemma matched_sum (n : ℕ) : ∑' x, matchedAt n x = total - missing n - misplaced n := by
  rw [total,missing,misplaced,← atom_summable.tsum_sub (unseen_summable n),
    ← (atom_summable.sub (unseen_summable n)).tsum_sub (misplaced_summable n)]
  apply tsum_congr
  intro x
  by_cases hp : x ∈ labels n <;> by_cases ht : seen n x = tag x <;>
    simp [matchedAt,unseen,misplacedAt,hp,ht]

lemma matched_lower (hn : 0 < n) (p : ℕ × ℕ) :
    grouped (matchedAt n) tag p ≤ min (observed n p) (limitArray p) := by
  have hs {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (ht : Summable f) (g : ℕ → ℕ × ℕ) :
      Summable (fun x => put (g x) (f x) p) :=
    Summable.of_nonneg_of_le (fun _ => put_nn (hf _) _ _) (fun _ => put_le (hf _) _ _) ht
  have hm := hs (fun x => (matched_bounds n x).1) (matched_summable n) tag
  apply le_min
  · rw [show observed n p = grouped (mass n) (seen n) p from (grouped_finite _ _ _).symm]
    apply hm.tsum_le_tsum _ (hs (mass_nn n) (mass_summable n) (seen n))
    intro x
    by_cases hx : x ∈ labels n ∧ seen n x = tag x
    · rw [matchedAt,ite_eq_left hx,mass_eq hx.1,hx.2]
      unfold put
      split
      · exact atom_le x hn
      exact le_rfl
    rw [matchedAt,ite_eq_right hx,show put (tag x) 0 p = 0 by simp [put]]
    exact put_nn (mass_nn n x) _ _
  apply hm.tsum_le_tsum _ (hs atom_nn atom_summable tag)
  intro x
  unfold put
  split
  · exact (matched_bounds n x).2
  exact le_rfl

theorem array_error (hn : 0 < n) :
    ∑' p, |observed n p - limitArray p| ≤
      (∑' x, |mass n x - atom x|) + 2*misplaced n := by
  have he : observed n = grouped (mass n) (seen n) :=
    funext fun p => (grouped_finite _ _ p).symm
  have hN : ∀ p, 0 ≤ observed n p := he ▸ grouped_nn (mass_nn n) (seen n)
  have hL : ∀ p, 0 ≤ limitArray p := grouped_nn atom_nn tag
  have ho : Summable (observed n) ∧ ∑' p, observed n p = board n := by
    rw [he,board_tsum]; exact grouped_sum (mass_nn n) (mass_summable n) _
  have hm : Summable fun p => min (observed n p) (limitArray p) :=
    Summable.of_nonneg_of_le (fun p => le_min (hN p) (hL p)) (fun _ => min_le_right _ _) array_sum.1
  obtain ⟨hg,ht⟩ := grouped_sum (fun x => (matched_bounds n x).1) (matched_summable n) tag
  have hb := hg.tsum_le_tsum (matched_lower hn) hm
  rw [ht,matched_sum] at hb
  rw [l1_identity ho.1 array_sum.1 hN hL,ho.2,array_sum.2,error_identity hn]
  linarith only [hb]

theorem array_recovery_bound :
    Tendsto (fun n => (∑' x, |mass n x - atom x|) + 2*misplaced n) atTop (𝓝 0) := by
  simpa using mass_l1.add (misplaced_zero.const_mul 2)

end
end Collatz.Histories
