module

public import Records.Drawdown

/-! The local-event argument preserves the entire cell volume, including cuts in the short interval and cuts past the endpoint. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Tails
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

open Rees
open GapLaw (radius)
variable {α K c D B C κ : ℝ} {i j m n a b d L S : ℕ} {cs : List Cut}

def LocalLaw (α K c : ℝ) (n : ℕ) : Prop :=
  ∀ {a b d : ℕ} {cs ts : List Cut},
    Spaced (α/4) K n 0 a cs → Spaced (α/4) K n (a+b) d ts →
    (∀ i ∈ cs, i.b ≤ a+b ∨ d = 0) → 1/radius c n ≤ volume (ts ++ cs) →
    ∀ (F : Bits b → Prop) (P : Bits (a+b+d) → Prop),
    (∀ (x : Bits a) (z : Bits b) (y : Bits d), P (Fin.append (Fin.append x z) y) →
      F z ∧ full (ts ++ cs) n (Fin.append x z) y) →
    prob slope P ≤ 3^(ts ++ cs).length * volume (ts ++ cs) * prob slope F

def DeepLaw (C κ : ℝ) : Prop :=
  ∀ (n : ℕ) (h b : ℝ), 0 ≤ h →
    prob slope (deep (1/4) h b (n := n)) ≤ C*(1+h)*exp (-κ*b)

def seen (o : Sides) (cs : List Cut) (n m : ℕ) (B : ℝ) (i : ℕ) (x : Bits S) :=
  plunge m B i x ∧ count x = n ∧ tests o cs n x

lemma place_law (h : LocalLaw α K c n) (hdeep : DeepLaw C κ) (o : Sides)
    (hm : min m (S-a) ≤ b) (he : a+b+d=S)
    {es ts : List Cut} (h₁ : Spaced (α/4) K n 0 a es)
    (h₂ : Spaced (α/4) K n (a+b) d ts)
    (ho : ∀ i ∈ es, i.b ≤ a+b ∨ d = 0)
    (hw : 1/radius c n ≤ volume (ts ++ es)) (hp : 0 ≤ volume (ts ++ es)) (B : ℝ) :
    prob slope (seen o (ts ++ es) n m B a (S := S)) ≤
      3^(ts ++ es).length * volume (ts ++ es) * (C*(1+S)*exp (-κ*B)) := by
  subst S
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hdeep b (a+b+d:ℕ) B (by positivity)) (by positivity))
  apply h h₁ h₂ ho hw
  intro x z y hx
  exact ⟨read_plunge hm hx.1,by rw [← count_append]; exact hx.2.1,tests_cell hx.2.2⟩

lemma fixed_plunge (h : LocalLaw α K c n) (hdeep : DeepLaw C κ) (o : Sides)
    (hα : 0 < α) (hn : 0 < n) (hi : i ≤ S) (hm : (m:ℝ) ≤ α*n/4)
    (hwin : Windows α K n S cs) (hw : 1/radius c n ≤ volume cs) (B : ℝ) :
    prob slope (seen o cs n m B i (S := S)) ≤
      3^cs.length * volume cs * (C*(1+S)*exp (-κ*B)) := by
  let r := min m (S-i)
  let D := S-i-r
  have hr : (r:ℝ) ≤ α*n/4 := le_trans (by exact_mod_cast (show r ≤ m from min_le_left _ _)) hm
  have hs : i+(D+r)=S := by unfold D r; omega
  obtain ⟨e,d,es,ts,he,rfl,h₁,h₂,ho⟩ := hwin.split_gap hα hn hs hr
  rw [Nat.add_zero,Nat.add_assoc] at h₂
  simp only [Nat.add_zero,Nat.add_assoc] at ho
  exact place_law h hdeep o (b := r+e) (Nat.le_add_right _ _) (by omega) h₁ h₂ ho hw
    ((div_pos one_pos (GapLaw.radius_pos _ _)).le.trans hw) B

def large (o : Sides) (cs : List Cut) (n : ℕ) (H : ℝ) (x : Bits S) :=
  actual n 0 x ∧ tests o cs n x ∧ H < flow 0 x S

lemma height_bound {x : Bits S} (h : S ∈ Band.slots D n) (hn : count x=n) :
    |level x S| ≤ D := by
  have hh := duration_log (Band.in_slots.mp h)
  have hd := (abs_nonneg _).trans (Band.in_slots.mp h)
  rw [level_last,hn]
  apply (mul_le_mul_iff_left₀ Band.log3).mp
  rw [← abs_of_pos Band.log3,← abs_mul,abs_of_pos Band.log3,sub_mul,mul_assoc,
    show Rates.slope*log 3 = log 2 from div_mul_cancel₀ _ Band.log3.ne']
  exact hh.trans (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by norm_num)) hd)

theorem plunge_cost (h : LocalLaw α K c n) (hdeep : DeepLaw C κ) (o : Sides)
    (hα : 0 < α) (hn : 0 < n) (hs : S ∈ Band.slots D n) (hm : (m:ℝ) ≤ α*n/4)
    (hL : S ≤ L*m) (hwin : Windows α K n S cs) (hw : 1/radius c n ≤ volume cs)
    {H : ℝ} (hB : 0 ≤ B)
    (hh : S*exp (log 3*(D+L*(B+1))) ≤ H) :
    prob slope (large o cs n H (S := S)) ≤
      ((S:ℝ)+1)*(3^cs.length * volume cs * (C*(1+S)*exp (-κ*B))) := by
  have hu := union_price (range (S+1)) (seen o cs n m B (S := S))
    (fun _ hi => fixed_plunge h hdeep o hα hn (Nat.le_of_lt_succ (mem_range.mp hi))
      hm hwin hw B)
  rw [card_range,Nat.cast_add,Nat.cast_one] at hu
  apply le_trans _ hu
  apply prob_mono slope_bias
  rintro x ⟨ha,ht,he⟩
  obtain ⟨i,hi,hp⟩ := large_forces (actual_live hn ha) hB hL
    (le_trans (le_abs_self _) (height_bound hs ha.1)) (hh.trans_lt he)
  exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hp,ha.1,ht⟩

end Tails

end
end Collatz.B2
