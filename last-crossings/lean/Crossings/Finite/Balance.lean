module
public import Crossings.Finite.Records

/-! Parity counts. The errors on the even steps are dominated by a
telescoping logarithmic sequence, summed over the distinct states. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {x N i : ℕ} {D : Finset ℕ}

def odds (x N : ℕ) : Finset ℕ := (range N).filter (IsOdd x)
def runs (x N : ℕ) : Finset ℕ := (range N).filter (Twice x)

@[simp] theorem mem_odds : i ∈ odds x N ↔ i < N ∧ IsOdd x i := by simp [odds]
@[simp] theorem mem_runs : i ∈ runs x N ↔ i < N ∧ Twice x i := by simp [runs]

theorem odds_sub (x N : ℕ) : odds x N ⊆ range N := filter_subset _ _
theorem runs_sub (x N : ℕ) : runs x N ⊆ odds x N := by
  intro i hi
  exact mem_odds.mpr ⟨(mem_runs.mp hi).1,(mem_runs.mp hi).2.1⟩

theorem odds_le (x N : ℕ) : (odds x N).card ≤ N :=
  (card_le_card (odds_sub _ _)).trans (card_range _).le

theorem runs_le (x N : ℕ) : (runs x N).card ≤ N :=
  (card_le_card (runs_sub _ _)).trans (odds_le _ _)

theorem odds_succ (x N : ℕ) :
    (odds x (N+1)).card = (odds x N).card + if IsOdd x N then 1 else 0 := by
  unfold odds
  rw [range_add_one,filter_insert]
  split <;> simp_all

theorem runs_succ (x N : ℕ) :
    (runs x (N+1)).card = (runs x N).card + if Twice x N then 1 else 0 := by
  unfold runs
  rw [range_add_one,filter_insert]
  split <;> simp_all

theorem internal_pairs (x N : ℕ) :
    2*(odds x (N+1)).card ≤ (N+1)+(runs x N).card+(if IsOdd x N then 1 else 0) := by
  induction N with
  | zero =>
    rw [odds_succ]
    simp only [odds,runs,range_zero,filter_empty,card_empty]
    split <;> omega
  | succ N ih =>
    rw [odds_succ,runs_succ,Twice]
    by_cases p : IsOdd x N <;> by_cases q : IsOdd x (N+1) <;>
      simp only [p,q,and_true,and_false,ite_true,ite_false] at ih ⊢ <;> omega

theorem runs_many (x N : ℕ) :
    2*(odds x N).card ≤ N+(runs x N).card+1 := by
  cases N with
  | zero => simp [odds]
  | succ N =>
    have h := internal_pairs x N
    rw [runs_succ]
    split_ifs at * <;> omega

theorem runs_mass (x : ℕ) (D : Finset ℕ) :
    mass (runWeight x) D = D.card + (gamma-1)*(D.filter (Twice x)).card := by
  have e (i : ℕ) : runWeight x i = 1 + if Twice x i then gamma-1 else 0 := by
    unfold runWeight
    split <;> ring
  unfold mass
  simp only [e,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm (gamma-1)]

theorem runs_extra (x N : ℕ) :
    extra (runWeight x) N = (gamma-1)*(runs x N).card := by
  rw [extra,runs_mass,card_range,runs]
  ring

theorem runs_full_mass (l : D ⊆ range N) (r : runs x N ⊆ D) :
    mass (runWeight x) D = D.card + extra (runWeight x) N := by
  have e : D.filter (Twice x) = runs x N := by
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨l (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨r h,(mem_filter.mp h).2⟩⟩
  rw [runs_mass,e,runs_extra]

def rounding (n : ℕ) : ℝ := Real.log ((n:ℝ)+1+1) - Real.log ((n:ℝ)+1)

theorem rounding_pos (n : ℕ) : 0 ≤ rounding n :=
  sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))

theorem rounding_ratio (n : ℕ) :
    rounding n = Real.log (1 + 1/((n:ℝ)+1)) := by
  rw [rounding,← Real.log_div (by positivity) (by positivity),add_div,
    div_self (by positivity)]

theorem rounding_le (n : ℕ) : rounding n ≤ 1/((n:ℝ)+1) := by
  rw [rounding_ratio]
  simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/((n:ℝ)+1))

theorem rounding_mono : Antitone rounding := by
  intro m n l
  rw [rounding_ratio,rounding_ratio]
  apply Real.log_le_log (by positivity)
  gcongr

theorem rounding_sum (D : Finset ℕ) :
    ∑ n ∈ D, rounding n ≤ Real.log ((D.card:ℝ)+1) := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a s large ih =>
    have e : a ∉ s := fun m => (large a m).false
    have sub : s ⊆ range a := fun _ h => mem_range.mpr (large _ h)
    have h := rounding_mono ((card_le_card sub).trans (card_range _).le)
    rw [sum_insert e,card_insert_of_notMem e,Nat.cast_add,Nat.cast_one]
    unfold rounding at h ⊢
    unfold rounding at ih
    linarith

def correction (x i : ℕ) : ℝ :=
  if IsOdd x i then 0 else rounding (step^[i] x)

theorem correction_range (x i : ℕ) :
    0 ≤ correction x i ∧ correction x i ≤ rounding (step^[i] x) := by
  unfold correction
  split <;> simp [rounding_pos]

theorem correction_sum (inj : Set.InjOn (fun i => step^[i] x) ↑(range N)) :
    ∑ i ∈ range N, correction x i ≤ Real.log ((N:ℝ)+1) := by
  have e := rounding_sum ((range N).image fun i => step^[i] x)
  rw [sum_image inj,card_image_of_injOn inj,card_range] at e
  exact (sum_le_sum fun _ _ => (correction_range x _).2).trans e

theorem odd_gain (e : IsOdd x i) :
    ht x (i+1) = ht x i + Real.log 3 - Real.log 2 := by
  have a := shortcut_step (step^[i] x)
  unfold IsOdd at e
  rw [e] at a
  have d : 2*((step (step^[i] x):ℝ)+1) = 3*((step^[i] x:ℝ)+1) := by
    exact_mod_cast (show 2*(step (step^[i] x)+1) = 3*(step^[i] x+1) by simp at a; omega)
  have t := congrArg Real.log d
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity)] at t
  rw [ht,iterate_succ_apply',ht]
  linarith

theorem even_gain (e : ¬ IsOdd x i) :
    ht x (i+1) = ht x i - Real.log 2 + rounding (step^[i] x) := by
  have a := shortcut_step (step^[i] x)
  unfold IsOdd at e
  rw [show step^[i] x % 2 = 0 by omega] at a
  have d : 2*((step (step^[i] x):ℝ)+1) = (step^[i] x:ℝ)+1+1 := by
    exact_mod_cast (show 2*(step (step^[i] x)+1) = step^[i] x+1+1 by simp at a; omega)
  have t := congrArg Real.log d
  rw [Real.log_mul (by norm_num) (by positivity)] at t
  rw [ht,iterate_succ_apply',ht,rounding]
  linarith

theorem balance (x N : ℕ) :
    ht x N = ht x 0 + (odds x N).card*Real.log 3 - N*Real.log 2 +
      ∑ i ∈ range N, correction x i := by
  induction N with
  | zero => simp [odds]
  | succ N ih =>
    rw [odds_succ,sum_range_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    by_cases e : IsOdd x N
    · rw [odd_gain e,ih,ite_eq_left e,correction,ite_eq_left e,Nat.cast_one]
      ring
    · rw [even_gain e,ih,ite_eq_right e,correction,ite_eq_right e,Nat.cast_zero]
      ring

theorem balance_lower (x N : ℕ) :
    bits x + gamma*(odds x N).card - N ≤ levelAt x N := by
  have d := balance x N
  rw [ht_eq_bits,ht_eq_bits,iterate_zero,id_eq,← gamma_log_two] at d
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  unfold levelAt
  linarith [sum_nonneg (s:=range N) (fun i _ => (correction_range x i).1)]

theorem balance_upper (inj : Set.InjOn (fun i => step^[i] x) ↑(range N)) :
    levelAt x N ≤ bits x + gamma*(odds x N).card - N + bits N := by
  have d := balance x N
  rw [ht_eq_bits,ht_eq_bits,iterate_zero,id_eq,← gamma_log_two] at d
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  unfold levelAt
  rw [add_mul,show bits N * Real.log 2 = Real.log ((N:ℝ)+1) from
    div_mul_cancel₀ _ log_two_pos.ne']
  linarith [correction_sum inj]



theorem bits_small : Tendsto (fun n : ℕ => bits n / n) atTop (𝓝 0) := by
  have g : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have d : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) g
  have r : Tendsto (fun n : ℕ => ((n:ℝ)+1)/n) atTop (𝓝 1) := by
    have t := g.inv_tendsto_atTop.const_add 1
    rw [add_zero] at t
    apply t.congr'
    filter_upwards [g.eventually (eventually_gt_atTop 0)] with n hn
    rw [add_div,div_self hn.ne',one_div]
    rfl
  have l := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp d).mul r).div_const
    (Real.log 2)
  rw [zero_mul,zero_div] at l
  apply l.congr
  intro n
  dsimp only [comp_apply,id_eq,bits]
  rw [div_mul_div_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0),div_right_comm]

structure DistinctWindows (x N : ℕ → ℕ) : Prop where
  long : Tendsto N atTop atTop
  positive : ∀ᶠ j in atTop, 0 < x j
  distinct : ∀ᶠ j in atTop, Set.InjOn (fun i => step^[i] (x j)) ↑(range (N j))
  small : Tendsto (fun j => bits (x j) / N j) atTop (𝓝 0)

def abundance : ℝ := (2/gamma-1)/2

theorem gamma_pos : 0 < gamma := lt_trans zero_lt_one gamma_range.1
theorem abundance_pos : 0 < abundance := by
  rw [abundance]
  exact half_pos (sub_pos.mpr ((one_lt_div gamma_pos).mpr gamma_range.2))

variable {x N : ℕ → ℕ}

namespace DistinctWindows
variable (h : DistinctWindows x N)
include h

theorem grows : Tendsto (fun j => (N j:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.long

theorem tall : ∀ᶠ j in atTop, (0:ℝ) < N j :=
  h.grows.eventually (eventually_gt_atTop 0)

theorem upper {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ j in atTop, bits (x j) ≤ ε*N j := by
  filter_upwards [h.tall,h.small.eventually (gt_mem_nhds ep)] with j hj he
  exact ((div_lt_iff₀ hj).mp he).le

theorem low_odd {q : ℝ} (l : q < 1/gamma) :
    ∀ᶠ j in atTop, q*N j ≤ (odds (x j) (N j)).card := by
  have t := (((h.small.add (bits_small.comp h.long)).const_sub 1).div_const gamma)
  rw [zero_add,sub_zero] at t
  filter_upwards [h.tall,h.distinct,t.eventually (lt_mem_nhds l)] with j hj hd he
  change q < (1-(bits (x j)/N j + bits (N j)/N j))/gamma at he
  rw [lt_div_iff₀ gamma_pos,← add_div,lt_sub_iff_add_lt,add_comm,
    ← lt_sub_iff_add_lt,div_lt_iff₀ hj] at he
  have nn : 0 ≤ levelAt (x j) (N j) := bits_nonneg _
  apply (mul_le_mul_iff_right₀ gamma_pos).mp
  linarith only [he,nn,balance_upper hd]

theorem many : ∀ᶠ j in atTop, abundance*N j ≤ (runs (x j) (N j)).card := by
  have ep := abundance_pos
  unfold abundance at ep
  have q := h.low_odd (q:=1/gamma-abundance/4) (sub_lt_self _ (by linarith [abundance_pos]))
  filter_upwards [q,h.grows.eventually (eventually_ge_atTop (2/abundance))] with j a b
  have c : 2 ≤ abundance*N j := by rw [mul_comm]; exact (div_le_iff₀ abundance_pos).mp b
  have r : 2*((odds (x j) (N j)).card:ℝ) ≤ N j + (runs (x j) (N j)).card + 1 := by
    exact_mod_cast runs_many (x j) (N j)
  have d : 2*(1/gamma-abundance/4)*N j = (1+3*abundance/2)*N j := by
    unfold abundance
    ring
  linarith only [a,c,r,d]

theorem odd_limit
    (terminal : Tendsto (fun j => levelAt (x j) (N j) / N j) atTop (𝓝 0)) :
    Tendsto (fun j => ((odds (x j) (N j)).card:ℝ)/N j) atTop (𝓝 (1/gamma)) := by
  have hi := ((terminal.sub h.small).add_const 1).div_const gamma
  have lo := (((terminal.sub h.small).sub (bits_small.comp h.long)).add_const 1).div_const gamma
  simp only [sub_zero,zero_add] at hi lo
  refine Tendsto.squeeze' lo hi ?_ ?_
  · filter_upwards [h.tall,h.distinct] with j hj d
    dsimp only [comp_apply]
    rw [div_le_div_iff₀ gamma_pos hj,add_mul,sub_mul,sub_mul,
      div_mul_cancel₀ _ hj.ne',div_mul_cancel₀ _ hj.ne',div_mul_cancel₀ _ hj.ne']
    linarith [balance_upper d]
  · filter_upwards [h.tall] with j hj
    rw [div_le_div_iff₀ hj gamma_pos,add_mul,sub_mul,
      div_mul_cancel₀ _ hj.ne',div_mul_cancel₀ _ hj.ne']
    linarith [balance_lower (x j) (N j)]

end DistinctWindows

end Finite
end Crossings
