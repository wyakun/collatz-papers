module

public import Collatz.Local.Words

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

variable {n : ℕ} {x y : R}

def twiceNext (x : R) := if Agree 1 x 0 then x else 3*x+1

lemma twice_dvd (x : R) : (2:R) ∣ twiceNext x := by
  by_cases h : Agree 1 x 0
  · simpa [twiceNext,h] using (show (2:R)^1 ∣ x-0 from agree_dvd.mp h)
  obtain ⟨u,rfl⟩ := ((agree_one x).resolve_left h).offset
  rw [twiceNext,ite_eq_right h]
  exact ⟨2+3*u,by ring⟩

/-- The shortcut map on the 2-adic integers. -/
def step (x : R) : R := (twice_dvd x).choose

theorem twice_step (x : R) : 2 * step x = if Agree 1 x 0 then x else 3*x+1 :=
  (twice_dvd x).choose_spec.symm

lemma natural_parity (k : ℕ) : Agree 1 k 0 ↔ k%2 = 0 := by
  simpa [Nat.ModEq] using agree_nat k 0 1

theorem step_nat (k : ℕ) : step k = T k := by
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  rw [twice_step,natural_parity]
  split
  · rename_i he
    exact_mod_cast (double_T_even he).symm
  · rename_i ho
    exact_mod_cast (double_T_odd (show k%2 = 1 by omega)).symm

lemma Agree.next (h : Agree (n+1) x y) : Agree n (Local.step x) (Local.step y) := by
  rw [agree_dvd,← mul_dvd_mul_iff_left (show (2:R) ≠ 0 by norm_num),mul_sub,
    twice_step,twice_step,← pow_succ']
  have hp : Agree 1 x 0 ↔ Agree 1 y 0 := by
    have he := h.mono (by omega : 1 ≤ n+1)
    exact ⟨fun hu => he.symm.trans hu,fun hu => he.trans hu⟩
  rw [hp]
  split
  · exact agree_dvd.mp h
  rw [add_sub_add_right_eq_sub,← mul_sub]
  exact dvd_mul_of_dvd_right (agree_dvd.mp h) _

def parityStream (x : R) (i : ℕ) := decide (¬Agree 1 (step^[i] x) 0)

theorem parityStream_nat (k i : ℕ) : parityStream k i = decide (T^[i] k % 2 = 1) := by
  have he : step^[i] k = T^[i] k := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,step_nat,Function.iterate_succ_apply']
  simp only [parityStream,he,decide_eq_decide,natural_parity]
  omega

theorem Agree.stream (h : Agree n x y) {i : ℕ} (hi : i < n) :
    parityStream x i = parityStream y i := by
  have hh : Agree 1 (step^[i] x) (step^[i] y) := by
    replace h := h.mono (show i+1 ≤ n from hi)
    clear hi
    induction i generalizing x y with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
      exact ih h.next
  have he : Agree 1 (step^[i] x) 0 ↔ Agree 1 (step^[i] y) 0 :=
    ⟨fun h' => hh.symm.trans h',fun h' => hh.trans h'⟩
  simp only [parityStream,he]

theorem parity_prefix (x : R) (n : ℕ) :
    (fun i : Fin n => parityStream x i) = word x n := by
  funext i
  rw [(agree_appr x n).stream i.isLt,parityStream_nat]
  rfl

theorem parity_infinite : Function.Bijective parityStream := by
  constructor
  · intro x y h
    apply ext_of_toZModPow.mp
    intro n
    apply word_iff.mp
    rw [← parity_prefix,← parity_prefix,h]
  intro s
  let S : ℕ → Set R := fun n => {x | ∀ i < n, parityStream x i = s i}
  have hne (n) : (S n).Nonempty := by
    obtain ⟨i,hi⟩ := (parity_bijective n).surjective (fun j => s j)
    refine ⟨i.val,fun j hj => ?_⟩
    rw [parityStream_nat]
    exact congrFun hi ⟨j,hj⟩
  have hc (n) : IsClosed (S n) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    exact mem_of_superset ((agree_open n x).mem_nhds (Agree.refl _ _))
      fun y hy h => hx (fun i hi => (Agree.stream hy hi).symm.trans (h i hi))
  have hd (n) : S (n+1) ⊆ S n :=
    fun _ h i hi => h i (by omega)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hne (hc 0).isCompact hc
  exact ⟨x,funext fun i => Set.mem_iInter.mp hx (i+1) i (lt_add_one _)⟩

theorem parity_shift (x : R) (i : ℕ) : parityStream (step x) i = parityStream x (i+1) := by
  rw [parityStream,parityStream,Function.iterate_succ_apply]

end

end Collatz.Local
