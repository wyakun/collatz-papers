module

public import Collatz.Local.Integer
public import Collatz.ShiftComparison.SquareOrder
public import Collatz.Rates.Recovery
public import Mathlib.Data.ENat.Basic

@[expose] public section

/-!
# The first descent time and the two conditional probabilities

This file connects the least strict descent time to each of the finite
tests used elsewhere. The quotient for an empty conditioning event is
totalized in Lean. The theorem `denominators` rules this out for both
shifts at every positive horizon.
-/

namespace Collatz.Passage

open Powers Rates Filter Finset Classical SquareProfile.Condition
open FixedPrefix Polynomial

noncomputable section

variable {y m d t : ℕ}

/-- The least positive time of a strict descent, with value infinity
    if no such time exists. -/
def first (y : ℕ) : ℕ∞ :=
  if h : ∃ j, 0 < j ∧ T^[j] y < y then (Nat.find h : ℕ∞) else ⊤

theorem after : (t : ℕ∞) < first y ↔ Survives y t := by
  unfold first Survives
  split
  next h =>
    rw [ENat.natCast_lt_natCast]
    constructor
    · intro ht i hi hit
      exact le_of_not_gt fun hy => Nat.find_min h (hit.trans_lt ht) ⟨hi,hy⟩
    intro hs
    obtain ⟨hj,hy⟩ := Nat.find_spec h
    exact lt_of_not_ge fun ht => hy.not_ge (hs _ hj ht)
  next h =>
    exact iff_of_true (ENat.natCast_lt_top _) fun i hi _ =>
      le_of_not_gt fun hy => h ⟨i,hi,hy⟩

theorem clock (hm : m ∈ block t) : Nat.log 2 m = t :=
  Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hm).1 (mem_Ico.mp hm).2

def fraction (t : ℕ) (A : ℕ → Prop) : ℝ :=
  ((block t).filter A).card / ((block t).card : ℝ)

theorem fraction_sum (t : ℕ) (A : ℕ → Prop) :
    fraction t A = (∑ m ∈ block t, if A m then (1:ℝ) else 0) / 2^t := by
  rw [fraction,block_card,card_filter]
  push_cast
  rfl

def path (Y : ℕ → ℕ) (t : ℕ) := fraction t fun m => (t : ℕ∞) < first (Y m)

def terminal (Y : ℕ → ℕ) (t : ℕ) := fraction t fun m => Y m < T^[t] (Y m)

/-- Condition on the terminal comparison by intersecting the two events. -/
def givenTerminal (Y : ℕ → ℕ) (t : ℕ) :=
  fraction t (fun m => (t : ℕ∞) < first (Y m) ∧ Y m < T^[t] (Y m)) / terminal Y t

theorem given_eq {Y : ℕ → ℕ}
    (h : ∀ m ∈ block t, Survives (Y m) t → Y m < T^[t] (Y m)) :
    givenTerminal Y t = path Y t / terminal Y t := by
  unfold givenTerminal path fraction
  congr 4
  ext m
  simp only [mem_filter,after]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun hx => ⟨hx.1,hx.2,h m hx.1 hx.2⟩⟩

theorem first_shift (d : ℕ) :
    path (fun m => m^d - 1) = survival d ∧ terminal (fun m => m^d - 1) = endpoint d := by
  constructor <;> funext t <;>
    simp [path,terminal,fraction,survival,endpoint,survivalCount,endpointCount,block_card,after]

theorem second_shift (d : ℕ) :
    path (fun m => m^d - 2) = surviveTwo d ∧ terminal (fun m => m^d - 2) = endTwo d := by
  constructor <;> funext t <;>
    simp [path,terminal,fraction,surviveTwo,endTwo,Second.survivalCount,block_card,after]

theorem first_condition (hd : 2 ≤ d) (ht : 0 < t) :
    givenTerminal (fun m => m^d - 1) t = conditional d t := by
  rw [given_eq,(first_shift d).1,(first_shift d).2,conditional]
  intro m hm h
  have h' := (mem_Ico.mp hm).1
  exact (actual_endpoint hd ht h').mpr (((actual_survival hd ht h').mp h).high ht)

theorem second_condition (hd : 2 ≤ d) (ht : 0 < t) :
    givenTerminal (fun m => m^d - 2) t = surviveTwo d t / endTwo d t := by
  rw [given_eq,(second_shift d).1,(second_shift d).2]
  intro m hm h
  have h' := (mem_Ico.mp hm).1
  exact (Second.actual_endpoint hd ht h').mpr (((Second.actual_survival hd ht h').mp h).high ht)

/-- For the polynomial results only sufficiently large blocks are used.
    `Local.Starts.large` ensures that conversion to a natural is then exact. -/
def input (f : ℤ[X]) (m : ℕ) := (f.eval (m:ℤ)).toNat

theorem polynomial (f : ℤ[X]) :
    path (input f) = Local.actual f safe ∧ terminal (input f) = Local.actual f high := by
  constructor <;> funext t <;>
    simp only [path,terminal,input,fraction_sum,Local.actual,Local.mean,Local.test,after] <;>
    congr 1

theorem polynomial_condition {f : ℤ[X]} (hf : Local.Starts f) :
    ∀ᶠ t in atTop, givenTerminal (input f) t = Local.actual f safe t / Local.actual f high t := by
  filter_upwards [hf.large,eventually_gt_atTop 0] with t ht ht'
  rw [given_eq,(polynomial f).1,(polynomial f).2]
  intro m hm h
  have hv := ht m hm
  have he : 3^t < input f m := by
    have hn : 0 ≤ f.eval (m:ℤ) := (by positivity : (0:ℤ) ≤ 3^t).trans hv.le
    rw [input]
    exact_mod_cast (show (3:ℤ)^t < (((f.eval (m:ℤ)).toNat:ℤ)) by
      rw [Int.toNat_of_nonneg hn]
      exact hv)
  exact lt_of_le_of_ne (h _ ht' le_rfl)
    (Ne.symm (sign_test ((Nat.sub_le _ _).trans_lt he) ht' le_rfl).2.2)

def recoveredAtBottom (d t : ℕ) := fraction t fun m =>
  let y := m^d - 1
  first y ≤ (t:ℕ∞) ∧ y < T^[t] y ∧ oddCount y t = bar t

theorem recovered_eq (hd : 2 ≤ d) (ht : 0 < t) :
    recoveredAtBottom d t = probability d t Lowest := by
  unfold recoveredAtBottom fraction probability eventCount
  rw [block_card,Nat.cast_pow,Nat.cast_ofNat]
  congr 3
  ext m
  simp only [mem_filter]
  by_cases hm : m ∈ block t
  · have h := (mem_Ico.mp hm).1
    have hw : count (wordAt d t m) = oddCount (m^d-1) t := ones_bits _ le_rfl
    rw [Lowest,Recovered,hw]
    simp only [wordAt,← actual_survival hd ht h,← actual_endpoint hd ht h,
      ← after,not_lt]
    tauto
  simp only [hm,false_and]

/-- Both ratios in the introduction have nonempty conditioning events,
    even at the shortest positive horizon. -/
theorem denominators (hd : 2 ≤ d) (ht : 0 < t) :
    0 < terminal (fun m => m^d - 1) t ∧ 0 < terminal (fun m => m^d - 2) t := by
  rw [(first_shift d).2,(second_shift d).2]
  have hh := probability_bounds hd ht
  refine ⟨hh.1.trans_le hh.2.1, ?_⟩
  have ht2 : 1 < 2^t := Nat.one_lt_pow ht.ne' (by decide)
  have hv : 1 < (2^t+1)^d := Nat.one_lt_pow (by omega) (by omega)
  have hm : 1 ≡ (2^t+1)^d [MOD 2^t] := by
    simpa using ((Nat.add_modEq_left (n := 2^t) (a := 1)).pow d).symm
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hv.le).mp hm
  have hw' : 0 < w := by
    by_contra! h
    rw [show w = 0 by omega,Nat.mul_zero] at hw
    omega
  unfold endTwo
  refine div_pos (Nat.cast_pos.mpr (card_pos.mpr ?_)) (by positivity)
  refine ⟨2^t+1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by rw [pow_succ]; omega⟩,?_⟩⟩
  rw [show (2^t+1)^d-2 = 2^t*w-1 by omega]
  have hr := run_ones hw' (le_refl t)
  rw [Nat.sub_self,pow_zero,one_mul] at hr
  have h3 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (show 2 < 3 by decide) ht.ne') hw'
  omega

private lemma transport {F G H : ℕ → ℝ} (h : SameOrder F H)
    (he : ∀ᶠ t in atTop, G t = F t) : SameOrder G H := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [h,he] with t ht he
  rwa [he]

/-- The four conditional estimates, stated using the first descent time
    and the actual endpoint inequality, for every fixed higher degree. -/
theorem introduction (hd : 3 ≤ d) :
    SameOrder (givenTerminal (fun m => m^2-1)) (fun t => 1/(t:ℝ)) ∧
    (∃ ε > (0:ℝ), ∀ᶠ t in atTop,
      ε ≤ givenTerminal (fun m => m^d-1) t ∧ givenTerminal (fun m => m^d-1) t ≤ 1-ε) ∧
    SameOrder (givenTerminal (fun m => m^2-2)) (fun t => 1/(t:ℝ)) ∧
    SameOrder (givenTerminal (fun m => m^d-2))
      (fun t => Real.exp (-(t:ℝ)*(rate 2-rate d)) / ((t:ℝ)*Real.sqrt t)) := by
  have hr : 2 ≤ d := by omega
  have ht := eventually_gt_atTop (0:ℕ)
  refine ⟨transport square_conditional (ht.mono fun _ h => first_condition le_rfl h), ?_,
    transport ShiftComparison.second_square_conditional
      (ht.mono fun _ h => second_condition le_rfl h),
    transport (ShiftComparison.conditional_order hd)
      (ht.mono fun _ h => second_condition hr h)⟩
  obtain ⟨ε,hε,hs⟩ := higher_separation hd
  refine ⟨ε,hε,?_⟩
  filter_upwards [hs,ht] with t hs ht
  rwa [first_condition hr ht]

end

end Collatz.Passage
