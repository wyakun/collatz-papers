module

public import Records.SignedSlice
public import Records.GroupMeasure

/-! Removing a fixed or random last block under the exact conditional distribution. The signed weight may depend on the observations of every block. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Groups
open Rees Exchange Exchange.FreeWord Matching Matching.Fibres Conditioning Fourier Fourier.Ordered
open GapLaw (radius radius_pos loss)

variable {m l d s p : ℕ} {i : Cut} {cs : List Cut} {J : MatchingAt} {v B δ : ℝ}

def controlled (o : Sides) (cs : List Cut) (P : Sample (Bits m))
    (f : Bits m → ℝ) (K : ℝ) :=
  ∀ c Z : ℕ, |P.mean (fun x => if checks o cs c Z x then f x else 0) -
    volume cs * P.mean f| ≤ volume cs * (K-1)

variable {o : Sides} {K : ℝ}

lemma no_weight (P : Sample (Bits m))
    (h : controlled o cs P (fun _ => 1) K) (c Z : ℕ) :
    P.prob (checks o cs c Z) ≤ volume cs * K := by
  have ht := (abs_le.mp (h c Z)).2
  rw [Sample.mean_const] at ht
  unfold Sample.prob
  linarith only [ht]

lemma controlled_tail (P : Sample (Bits m)) (Q : Sample (Bits d))
    (f : Bits (m+d) → ℝ)
    (h : ∀ y, controlled o cs P (fun x => f (Fin.append x y)) K) :
    controlled o cs (join P Q) f K := by
  intro c Z
  rw [joined,joined,interchange,interchange P,← mean_scale]
  apply section_bound
  intro y _
  simp only [checks_append]
  exact h y _ _

theorem last_signed (hf : FibreAt J B v δ d) (u : Bits d) (hc : central d (count u))
    (hd : 0 < d) (hb : i.b=m+d+p) (hm : ((m+i.h:ℕ):ℝ) ≤ B*d)
    (hp : (p:ℝ) ≤ B*d) (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1)
    (o : Sides) (x : Bits m) (c Z : ℕ) (f : Bits d → ℝ)
    (hfz : knows J f) (hunit : ∀ y, |f y| ≤ 1) :
    |(slice u).mean (fun y => if checks o [i] c Z (Fin.append x y) then f y else 0) -
      i.width*(slice u).mean f| ≤ i.width*δ := by
  let s := count u
  have hx : ((count x+i.h:ℕ):ℝ) ≤ B*d := by
    apply le_trans _ hm
    exact_mod_cast Nat.add_le_add_right (count_le x) i.h
  have hs₀ : 0 < s := by
    have := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/4*d) hc.1
    exact_mod_cast this
  let Z' := Z+M (s+c)*num x
  let z := Interior.angle (count x+s+c+i.h) (m+d+p) Z'+i.shift
  have h := signed_slice hf u hc (count x+i.h) p hx hp o i hl hu z f hfz hunit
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
  dsimp only at h
  convert h using 3
  apply sum_congr rfl
  intro y hy
  simp only [he y (mem_filter.mp hy).2,s]

lemma mask_last (hf : FibreAt J B v δ d) (u : Bits d) (hc : central d (count u))
    (hd : 0 < d) (hb : i.b=m+d+p) (hm : ((m+i.h:ℕ):ℝ) ≤ B*d)
    (hp : (p:ℝ) ≤ B*d) (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1)
    (old : ∀ j ∈ cs, j.b ≤ m) (o : Sides) (x : Bits m) (c Z : ℕ) (f : Bits d → ℝ)
    (hfz : knows J f) (hunit : ∀ y, |f y| ≤ 1) :
    |(slice u).mean (fun y => if checks o (i::cs) c Z (Fin.append x y) then f y else 0) -
      i.width*(slice u).mean (fun y => if checks o cs c Z (Fin.append x y) then f y else 0)| ≤
      i.width*δ * (if checks o cs (count u+c) Z x then 1 else 0) := by
  let Q := checks o cs (count u+c) Z x
  have eq (y : Bits d) (hy : y ∈ (slice u).labels) :
      checks o cs c Z (Fin.append x y) ↔ Q := by
    rw [checks_old o old,show count y = count u from (mem_filter.mp hy).2]
  have eq₁ (y : Bits d) (hy : y ∈ (slice u).labels) :
      checks o (i::cs) c Z (Fin.append x y) ↔ checks o [i] c Z (Fin.append x y) ∧ Q := by
    rw [← eq y hy]
    simp [checks]
  have h₁ : (slice u).mean (fun y =>
      if checks o (i::cs) c Z (Fin.append x y) then f y else 0) =
      (slice u).mean (fun y =>
        if checks o [i] c Z (Fin.append x y) ∧ Q then f y else 0) := by
    apply sum_congr rfl
    intro y hy
    simp only [eq₁ y hy]
  have h₂ : (slice u).mean (fun y => if checks o cs c Z (Fin.append x y) then f y else 0) =
      (slice u).mean (fun y => if Q then f y else 0) := by
    apply sum_congr rfl
    intro y hy
    simp only [eq y hy]
  rw [h₁,h₂]
  by_cases ht : Q
  · simpa only [Q,show checks o cs (count u+c) Z x from ht,and_true,ite_true,mul_one] using
      last_signed hf u hc hd hb hm hp hl hu o x c Z f hfz hunit
  simp [Sample.mean_const,Q,show ¬checks o cs (count u+c) Z x from ht]

end Groups

end
end Collatz.B2
