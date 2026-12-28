module
public import Crossings.Finite.Mass

/-! The marked-step clock. An unmarked odd input followed by an
even input has no positive total gain over the two steps. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}

def IsOdd (x i : ℕ) : Prop := step^[i] x % 2 = 1
def Twice (x i : ℕ) : Prop := IsOdd x i ∧ IsOdd x (i+1)
def runWeight (x i : ℕ) : ℝ := if Twice x i then gamma else 1

theorem run_bounded (x : ℕ) : Bounded (runWeight x) := by
  intro i
  unfold runWeight
  split
  · exact ⟨gamma_range.1.le,gamma_range.2.le⟩
  · norm_num

theorem extra_zero (w : ℕ → ℝ) : extra w 0 = 0 := by simp [extra,mass]
theorem extra_succ (w : ℕ → ℝ) (i : ℕ) :
    extra w (i+1) = extra w i + (w i - 1) := by
  simp only [extra,mass,sum_range_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem extra_mono {w : ℕ → ℝ} (h : Bounded w) : Monotone (extra w) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [extra_succ]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (h i).1)

theorem bit_nonodd {x i : ℕ} (e : ¬ IsOdd x i) :
    bits (step^[i+1] x) ≤ bits (step^[i] x) := by
  have h (n : ℕ) (ne : n%2 ≠ 1) : step n ≤ n := by
    unfold step
    split <;> omega
  rw [iterate_succ_apply']
  exact bits_mono (h _ e)

theorem bit_pair {x i : ℕ} (o : IsOdd x i) (e : ¬ IsOdd x (i+1)) :
    bits (step^[i+2] x) ≤ bits (step^[i] x) := by
  have h (n : ℕ) (p : n%2 = 1) (ne : step n % 2 ≠ 1) : step (step n) ≤ n := by
    have a := shortcut_step n
    have b := shortcut_step (step n)
    rw [p] at a
    rw [show step n % 2 = 0 by omega] at b
    simp at a b
    omega
  unfold IsOdd at e
  rw [iterate_succ_apply'] at e
  rw [iterate_succ_apply',iterate_succ_apply']
  exact bits_mono (h _ o e)

theorem run_gain (x : ℕ) {i j : ℕ} (le : i ≤ j) :
    bits (step^[j] x) - bits (step^[i] x) ≤
      extra (runWeight x) j - extra (runWeight x) i + (gamma-1) := by
  have inc := extra_mono (run_bounded x)
  have g := gamma_range.1
  suffices ∀ n : ℕ, ∀ i j : ℕ, i ≤ j → j-i = n →
      bits (step^[j] x) - bits (step^[i] x) ≤
        extra (runWeight x) j - extra (runWeight x) i + (gamma-1) from
    this _ i j le rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j le diff
    by_cases l : i+2 ≤ j
    · by_cases e : Twice x i
      · have h := ih (j-(i+1)) (by omega) (i+1) j (by omega) rfl
        rw [extra_succ,show runWeight x i = gamma by rw [runWeight,ite_eq_left e]] at h
        linarith [(bits_step x i).2]
      · by_cases o : IsOdd x i
        · have h := ih (j-(i+2)) (by omega) (i+2) j l rfl
          linarith [bit_pair o (fun b => e ⟨o,b⟩),
            inc (show i ≤ i+2 by omega)]
        · have h := ih (j-(i+1)) (by omega) (i+1) j (by omega) rfl
          linarith [bit_nonodd o,inc (show i ≤ i+1 by omega)]
    · rcases (show j=i ∨ j=i+1 by omega) with rfl|rfl
      · linarith
      · linarith [(bits_step x i).2,inc le]

theorem run_gap (x : ℕ) {i j : ℕ} (le : i ≤ j) :
    ht x j - sInf (ht x '' Set.Icc i j) ≤
      (extra (runWeight x) j - extra (runWeight x) i + (gamma-1))*Real.log 2 := by
  obtain ⟨k,hk,eq⟩ := ht_min x le
  rw [← eq,ht_eq_bits,ht_eq_bits,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ log_two_pos.le
  linarith [run_gain x hk.2,extra_mono (run_bounded x) hk.1]

variable (W : Window U H J x)

theorem stock_zero {w : ℕ → ℕ → ℝ} (hw : ∀ᶠ n in (U : Filter ℕ), Bounded (w n)) :
    stock W w 0 = 0 := by
  have e := stock_lim W hw ⟨le_rfl,W.T_nonneg⟩ (W.lim_const 0)
  exact tendsto_nhds_unique e (by simp [extra_zero])

theorem run_gap_limit {s t : ℝ} (a : 0 ≤ s) (l : s ≤ t) (b : t ≤ W.T) :
    W.p t - low W.p s t ≤
      (stock W (fun n => runWeight (x n)) t - stock W (fun n => runWeight (x n)) s) *
        Real.log 2 := by
  let w := fun n => runWeight (x n)
  have hw : ∀ᶠ n in (U : Filter ℕ), Bounded (w n) :=
    Eventually.of_forall fun _ => run_bounded _
  have le : ∀ᶠ n in (U : Filter ℕ), W.date s n ≤ W.date t n ∧ W.date t n ≤ J n := by
    filter_upwards [W.grow_pos] with n g
    exact ⟨min_le_min le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_right l g.le)),
      W.date_le _ _⟩
  have lowt := W.low_lim le (W.date_lim ⟨a,l.trans b⟩) (W.date_lim ⟨a.trans l,b⟩)
  have d := (W.p_date t).sub lowt
  have u := ((((stock_date W hw t).sub (stock_date W hw s)).add
    (W.grow.inv_tendsto_atTop.const_mul (gamma-1))).mul_const (Real.log 2))
  rw [mul_zero,add_zero] at u
  refine le_of_tendsto_of_tendsto d u ?_
  filter_upwards [W.grow_pos,le] with n g hn
  have e := div_le_div_of_nonneg_right (run_gap (x n) hn.1) g.le
  rw [sub_div,mul_div_right_comm _ (Real.log 2),add_div,sub_div] at e
  simpa only [w,div_eq_mul_inv,Pi.inv_apply] using e

theorem run_charges {K : Set ℝ} (sub : K ⊆ Set.Icc 0 W.T) :
    Charges W K (stock W (fun n => runWeight (x n))) 0
      (stock W (fun n => runWeight (x n)) W.T) := by
  have z := stock_zero W (w:=fun n => runWeight (x n))
    (Eventually.of_forall fun _ => run_bounded _)
  constructor
  · simpa only [z] using run_gap_limit W le_rfl W.T_nonneg le_rfl
  · intro t ht
    simpa only [z] using run_gap_limit W le_rfl (sub ht).1 (sub ht).2
  · intro s hs t ht le
    exact run_gap_limit W (sub hs).1 le (sub ht).2
  · intro t ht
    exact run_gap_limit W (sub ht).1 (sub ht).2 le_rfl


end Finite
end Crossings
