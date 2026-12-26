module

public import Records.Precision

/-! A short middle interval may be fixed arbitrarily. No factor equal to
the number of possible counts is needed. The exterior and the number of
ones after the random word can both depend on its final count. -/

@[expose] public section

namespace Collatz.B2

open Finset Rates Rees Exchange Classical Filter
open GapLaw (radius radius_pos)

noncomputable section

variable {a b d D u m n : ℕ} {B v δ K : ℝ} {cs ts : List Cut}

def flexible (cs : List Cut) (u a : ℕ) (c Z : ℕ → ℕ) (x : Bits d) :=
  tested cs u a (c (count x)) (count x) (Z (count x)) x

theorem flexible_peel (free : ∀ j ≥ D, FreeAt B v j) (fit : Fits B v D u a m cs)
    (c Z : ℕ → ℕ) : prob slope (flexible (d := m) cs u a c Z) ≤ cost cs := by
  induction fit generalizing c Z with
  | nil l => simpa [cost,volume] using (prob_le_one slope_bias (flexible [] u a c Z (d := l)))
  | @tail m t cs prev old ih =>
    let f (x : Bits m) (y : Bits t) : ℝ :=
      if flexible cs u a c Z (Fin.append x y) then 1 else 0
    rw [prob,E_append]
    change E slope (fun x => E slope (f x)) ≤ _
    rw [E_swap f,← E_const (n := t) slope (cost cs)]
    apply E_mono slope_bias
    intro y
    apply le_trans _ (ih (fun k => count y+c (k+count y)) (fun k => Z (k+count y)))
    apply prob_mono slope_bias (P := fun x => flexible cs u a c Z (Fin.append x y))
    intro x hx
    have he := before_tail x y rfl old (show tested cs u a (c (count (Fin.append x y)))
      (count (Fin.append x y)) (Z (count (Fin.append x y))) (Fin.append x y) from hx)
    rw [count_append,Nat.add_sub_cancel] at he
    exact he
  | @step m d p i cs prev old hb hD hd ha hp hl hu hr ih =>
    rw [cost_cons,split_last]
    apply le_trans _ (mul_le_mul_of_nonneg_right (fee_sum d i.width hr) prev.cost_nonneg)
    rw [sum_mul]
    apply sum_le_sum
    intro s hs
    have hn := fee_nonneg d s ((one_div_pos.mpr (radius_pos v d)).le.trans hl)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (ih (fun k => s+c (k+s)) (fun k => Z (k+s))) hn)
    rw [prob,← E_mul]
    apply E_mono slope_bias
    intro x
    have h := last_slice (free d hD) (Nat.le_of_lt_succ (mem_range.mp hs)) hd
      old hb ha hp hl hu (Z (count x+s)) (c (count x+s)) (count x+s) x
    rw [Nat.add_sub_cancel] at h
    apply le_trans _ h
    apply prob_mono slope_bias
    rintro y ⟨hy,he⟩
    unfold flexible at he
    rw [count_append,hy] at he
    exact ⟨hy,he⟩

/-- Conditional upper bound with a deterministic middle string z. -/
theorem fixed_middle (free : ∀ j ≥ D, FreeAt B v j)
    (h₁ : Fits B v D 0 0 a cs) (h₂ : Fits B v D (a+b) (a+b) d ts)
    (ho : ∀ i ∈ cs, i.b ≤ a+b ∨ d = 0) (n : ℕ) (z : Bits b) :
    E slope (fun x : Bits a => prob slope (fun y : Bits d =>
      full (ts ++ cs) n (Fin.append x z) y)) ≤ cost (ts ++ cs) := by
  let c (s : ℕ) := n-s
  let Z (s : ℕ) := N a * M (n-(s+count z)) * num z
  rw [cost_append]
  apply le_trans _ (mul_le_mul_of_nonneg_left (flexible_peel free h₁ c Z) h₂.cost_nonneg)
  conv_rhs => rw [prob,← E_mul]
  apply E_mono slope_bias
  intro x
  split
  · rw [mul_one]
    apply le_trans _ (prefix_slice free h₂ n (Fin.append x z))
    apply prob_mono slope_bias
    rintro y ⟨hk,he⟩
    exact ⟨hk,fun i hi => he i (List.mem_append.mpr (Or.inl hi))⟩
  · rename_i h
    rw [mul_zero]
    apply le_of_eq
    apply prob_empty
    rintro y ⟨hk,he⟩
    rw [count_append] at hk
    apply h
    refine ⟨rfl,?_⟩
    intro i hi
    have ht := he i (List.mem_append.mpr (Or.inr hi))
    have ha : N (a+b) * num y = N i.b * (N (a+b-i.b) * num y) := by
      rcases ho i hi with hb|hb
      · rw [← mul_assoc,← N_add,Nat.add_sub_of_le hb]
      subst d
      obtain ⟨r,rfl⟩ := realize y
      rw [num_bits,offset,mul_zero,mul_zero,mul_zero]
    rw [Cut.hit,num_append,ha,Interior.invisible,num_append] at ht
    unfold Cut.hit c Z
    rw [show 0 + count x + (n-count x) = n by omega,show n-(count x+count z)=count y by omega,
      show n-count x=count y + count z by omega,M_add,show N 0 = 1 by rfl,one_mul]
    convert ht using 3
    ring

/-- An event depending on the middle interval pays its own probability,
times the volume of the full cell. -/
theorem local_event (free : ∀ j ≥ D, FreeAt B v j)
    (h₁ : Fits B v D 0 0 a cs) (h₂ : Fits B v D (a+b) (a+b) d ts)
    (ho : ∀ i ∈ cs, i.b ≤ a+b ∨ d = 0)
    (F : Bits b → Prop) (P : Bits (a+b+d) → Prop)
    (h : ∀ (x : Bits a) (z : Bits b) (y : Bits d), P (Fin.append (Fin.append x z) y) →
      F z ∧ full (ts ++ cs) n (Fin.append x z) y) :
    prob slope P ≤ cost (ts ++ cs) * prob slope F := by
  rw [prob,E_append,E_append a b]
  let f (x : Bits a) (z : Bits b) (y : Bits d) : ℝ :=
    if P (Fin.append (Fin.append x z) y) then 1 else 0
  change E slope (fun x => E slope (fun z => E slope (f x z))) ≤ _
  rw [E_swap (fun x z => E slope (f x z)),prob,← E_mul]
  apply E_mono slope_bias
  intro z
  by_cases hz : F z
  · rw [ite_eq_left hz,mul_one]
    apply le_trans _ (fixed_middle free h₁ h₂ ho n z)
    apply E_mono slope_bias
    intro x
    exact prob_mono slope_bias (fun y hy => (h x z y hy).2)
  have hn (x : Bits a) (y : Bits d) : ¬ P (Fin.append (Fin.append x z) y) :=
    fun hp => hz (h x z y hp).1
  simp [f,hn,hz]

theorem local_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {a b d : ℕ} {cs ts : List Cut},
      Spaced δ K n 0 a cs → Spaced δ K n (a+b) d ts →
      (∀ i ∈ cs, i.b ≤ a+b ∨ d = 0) → 1/radius c n ≤ volume (ts ++ cs) →
      ∀ (F : Bits b → Prop) (P : Bits (a+b+d) → Prop),
      (∀ (x : Bits a) (z : Bits b) (y : Bits d), P (Fin.append (Fin.append x z) y) →
        F z ∧ full (ts ++ cs) n (Fin.append x z) y) →
      prob slope P ≤ 3^(ts ++ cs).length * volume (ts ++ cs) * prob slope F := by
  obtain ⟨v,hv,h⟩ := free_at_large lines logs (show 0 < 2*K/δ by positivity)
  obtain ⟨D,hD⟩ := eventually_atTop.mp h
  refine ⟨min v (1/3600)*δ,by positivity,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (((max D 3600:ℕ):ℝ)/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro a b d cs ts h₁ h₂ ho hw F P hp
  have ht : ((max D 3600:ℕ):ℝ) ≤ δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hN.le.trans (by exact_mod_cast hn))
  rw [show volume (ts ++ cs) = volume ts * volume cs by simp [volume]] at hw
  exact local_event hD
    (h₁.fit hv hδ hK ht (hw.trans (mul_le_of_le_one_left h₁.vol.1.le h₂.vol.2)))
    (h₂.fit hv hδ hK ht (hw.trans (mul_le_of_le_one_right h₂.vol.1.le h₁.vol.2)))
    ho F P hp

end
end Collatz.B2
