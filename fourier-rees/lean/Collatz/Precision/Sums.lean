module

public import Collatz.Precision.Raw

/-!
# Taking unions of endpoint classes, with or without a prescribed start
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {s p : ℕ} {ε : ℝ} {d : Law} {Y : Finset ℕ}

def target (s p : ℕ) (Y : Finset ℕ) (G : Schedule) :=
  U^[s] (G.initial s) % N p ∈ Y

def start (s h a : ℕ) (G : Schedule) := G.initial s ≡ a [MOD M h]

theorem end_is_odd (hs : 0 < s) (G : Schedule) : U^[s] (G.initial s) % 2 = 1 := by
  cases s with
  | zero => omega
  | succ k =>
    rw [iterate_succ_apply']
    exact Squares.Distances.odd_part _

lemma indicator_end (hy : Y ⊆ range (N p)) (s : ℕ) (G : Schedule)
    (P : Schedule → Prop) :
    (if P G ∧ target s p Y G then (1:ℝ) else 0) =
      ∑ b ∈ Y, if P G ∧ Endpoint s p b G then (1:ℝ) else 0 := by
  by_cases h : P G
  · simp only [Endpoint,h,true_and,Nat.ModEq,target]
    have ht : (∑ b ∈ Y, if U^[s] (G.initial s) % N p = b % N p then (1:ℝ) else 0) =
        ∑ b ∈ Y, if U^[s] (G.initial s) % N p = b then (1:ℝ) else 0 := by
      exact sum_congr rfl (fun b hb => by rw [Nat.mod_eq_of_lt (mem_range.mp (hy hb))])
    rw [ht,sum_ite_eq]
  simp [h]

theorem class_sum (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s)
    (hy : Y ⊆ range (N p)) (P : Schedule → Prop) :
    prob hs d (fun G => P G ∧ target s p Y G) =
      ∑ b ∈ Y, prob hs d (fun G => P G ∧ Endpoint s p b G) := by
  let Q (b : ℕ) (G : Schedule) := P G ∧ Endpoint s p b G
  have H := hasSum_sum (s := Y) (fun b _ => value_sum he hs hd (Q b))
  refine (value_sum he hs hd _).unique (H.congr_fun ?_)
  intro n
  rw [← mul_sum]
  congr 1
  unfold value Sample.prob Q
  symm
  convert (Sample.mean_sum (GapLaw.uniform s hs n) Y (fun W b =>
    if P (schedule (s+n) W) ∧ Endpoint s p b (schedule (s+n) W) then 1 else 0)).symm.trans
    (congrArg (GapLaw.uniform s hs n).mean (funext fun W =>
      (indicator_end hy s (schedule (s+n) W) P).symm)) using 1
  · apply sum_congr rfl
    intro b _
    congr 1
    funext W
    split_ifs <;> rfl
  congr 1
  funext W
  split_ifs <;> rfl

theorem endpoint_sum (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s)
    (hy : Y ⊆ range (N p)) :
    prob hs d (target s p Y) = ∑ b ∈ Y, prob hs d (Endpoint s p b) := by
  simpa only [true_and] using class_sum he hs hd hy (fun _ => True)

theorem endpoint_empty (hs : 0 < s) (d : Law) (hp : 0 < p) {b : ℕ} (hb : b%2 ≠ 1) :
    prob hs d (Endpoint s p b) = 0 := by
  have h : Endpoint s p b = fun _ => False := by
    funext G
    apply eq_false
    intro H
    exact hb (Eq.trans (Nat.ModEq.of_dvd (dvd_pow_self 2 hp.ne') H).symm (end_is_odd hs G))
  simp [h,prob,value,Sample.prob,Sample.mean]

end

end Collatz.Precision
