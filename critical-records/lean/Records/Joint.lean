module

public import Records.Fibre

/-! Section 5. Integrating a tested block at the right of a real prefix.
All earlier tests remain present. The exterior may include an arbitrary
fixed suffix, including positions seen by the last test. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Exchange Exchange.FreeWord Matching Matching.Fibres
open Conditioning Fourier Filter Finset Classical
open GapLaw (radius radius_pos loss)

noncomputable section

variable {d m s p : ℕ} {cs : List Cut} {i : Cut} {J : MatchingAt} {B v δ : ℝ}

def checks (o : Sides) (cs : List Cut) (c Z : ℕ) (x : Bits m) :=
  ∀ i ∈ cs, o.test i (count x+c) (Z + M c*num x)

theorem checks_append (o : Sides) (cs : List Cut) (c Z : ℕ) (x : Bits m) (y : Bits d) :
    checks o cs c Z (Fin.append x y) ↔
      checks o cs (count y+c) (Z+N m*M c*num y) x := by
  unfold checks
  rw [count_append,num_append,add_assoc,show Z+M c*(M (count y)*num x+N m*num y) =
    Z+N m*M c*num y+M (count y+c)*num x by rw [M_add]; ring]

theorem checks_old (o : Sides) (old : ∀ j ∈ cs, j.b ≤ m) (c Z : ℕ)
    (x : Bits m) (y : Bits d) :
    checks o cs c Z (Fin.append x y) ↔ checks o cs (count y+c) Z x := by
  rw [checks_append]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (old j hj)
  have hh : N m*M c*num y = N j.b * (N t*M c*num y) := by rw [ht,N_add]; ring
  unfold Sides.test
  rw [add_right_comm Z,hh,Interior.invisible]

lemma split_count (P : Bits d → Prop) :
    prob slope P = ∑ s ∈ range (d+1), prob slope (fun y => count y=s ∧ P y) := by
  unfold prob
  rw [← E_sum]
  apply E_congr
  intro y
  rw [sum_eq_single_of_mem (count y) (mem_range.mpr (Nat.lt_succ_of_le (count_le y)))]
  · simp
  intro i _ hi
  simp [Ne.symm hi]

lemma last_fibre (hf : FibreAt J B v δ d) (hs : s ≤ d) (hc : central d s)
    (hd : 0 < d) (hb : i.b=m+d+p) (hm : ((m+i.h:ℕ):ℝ) ≤ B*d)
    (hp : (p:ℝ) ≤ B*d) (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1)
    (o : Sides) (x : Bits m) (c Z : ℕ) (P : Bits d → Prop) (hsP : frozen J P) :
    |prob slope (fun y : Bits d => count y=s ∧ P y ∧ checks o [i] c Z (Fin.append x y)) -
      i.width*prob slope (fun y : Bits d => count y=s ∧ P y)| ≤
      atom slope d s * (i.width*δ) := by
  have hx : ((count x+i.h:ℕ):ℝ) ≤ B*d := by
    apply le_trans _ hm
    exact_mod_cast Nat.add_le_add_right (count_le x) i.h
  have hs₀ : 0 < s := by
    have := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/4*d) hc.1
    exact_mod_cast this
  let Z' := Z+M (s+c)*num x
  let z := Interior.angle (count x+s+c+i.h) (m+d+p) Z'+i.shift
  have h := slice_law hf hs hc (count x+i.h) p hx hp o i hl hu z P hsP
  have he (y : Bits d) (hy : count y=s) :
      checks o [i] c Z (Fin.append x y) ↔
      o.inside i (Sample.rotate ((localWord d (pad y)).X s (count x+i.h) p) z) := by
    have ha : pad y ∈ words (s+1) (d+1) := hy ▸ pad_mem y
    have hc' : Z + M c * (M s * num x + N m * num y) = Z'+N m*M c*num y := by
      unfold Z'
      rw [M_add]
      ring
    simp only [checks,List.mem_singleton,forall_eq,Sides.test,count_append,hy,num_append,hc',hb]
    simp only [num,hy,Interior.block hs₀ (local_end ha),rotate_twice,z]
  have hr := prob_congr (n := d) slope (P := fun y => count y=s ∧ P y ∧
    checks o [i] c Z (Fin.append x y))
    (R := fun y => count y=s ∧ P y ∧
      o.inside i (Sample.rotate ((localWord d (pad y)).X s (count x+i.h) p) z))
    (fun y => by by_cases hy : count y=s <;> simp [hy,he y])
  rw [hr]
  exact h
lemma last_masked (hf : FibreAt J B v δ d) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hb : i.b=m+d+p) (hm : ((m+i.h:ℕ):ℝ) ≤ B*d)
    (hp : (p:ℝ) ≤ B*d) (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1)
    (o : Sides) (x : Bits m) (c Z : ℕ) (P : Bits d → Prop) (A : ℕ → Prop)
    (hsP : frozen J P) (hr : ∀ y, P y → central d (count y) ∧ A (count y)) :
    |prob slope (fun y : Bits d => P y ∧ checks o [i] c Z (Fin.append x y)) -
      i.width*prob slope P| ≤
        (i.width*δ) * prob slope (fun y : Bits d => A (count y)) := by
  have hw := (one_div_pos.mpr (radius_pos v d)).le.trans hl
  rw [split_count,split_count P,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let f (s : ℕ) := if A s then (1:ℝ) else 0
  change _ ≤ i.width*δ * E slope (fun y : Bits d => f (count y))
  rw [← atom_integral,mul_sum]
  apply sum_le_sum
  intro s hs
  have hn := atom_nonneg slope_bias d s
  by_cases h : central d s ∧ A s
  · rw [show f s = 1 by simp [f,h.2],mul_one,mul_comm (i.width*δ)]
    exact last_fibre hf (Nat.le_of_lt_succ (mem_range.mp hs)) h.1 hd hb hm hp hl hu o x c Z P hsP
  have he (y : Bits d) (hy : count y=s) : ¬ P y :=
    fun hP => h (hy ▸ hr y hP)
  rw [prob_empty _ (fun y hy => he y hy.1 hy.2.1),
      prob_empty _ (fun y hy => he y hy.1 hy.2),mul_zero,sub_zero,abs_zero]
  have : 0 ≤ f s := by unfold f; split <;> norm_num
  positivity

lemma mean_error {l : ℕ} (f g r : Bits l → ℝ)
    (h : ∀ x, |f x-g x| ≤ r x) :
    |E slope f - E slope g| ≤ E slope r := by
  rw [← E_sub,E,E]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [abs_mul,abs_of_pos (wt_pos slope_bias x)]
  exact mul_le_mul_of_nonneg_left (h x) (wt_pos slope_bias x).le

lemma double_expect {l : ℕ} (P : Bits (m+l) → Prop) :
    prob slope P = E slope (fun y : Bits l =>
      prob slope (fun x : Bits m => P (Fin.append x y))) := by
  rw [prob,E_append]
  exact E_swap (fun x y => if P (Fin.append x y) then 1 else 0)

def withTests (o : Sides) (cs : List Cut) (c Z : ℕ) (P : Bits m → Prop) :=
  prob slope (fun x => P x ∧ checks o cs c Z x)

def budget (r : ℕ) (δ : ℝ) := (1+δ)^r-1

def joint (o : Sides) (cs : List Cut) (P : Bits m → Prop) (δ : ℝ) :=
  ∀ c Z, |withTests o cs c Z P - volume cs * prob slope P| ≤ volume cs * budget cs.length δ

end
end Collatz.B2
