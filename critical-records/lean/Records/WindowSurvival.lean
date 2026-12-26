module

public import Records.Weak

/-! Summation over the finitely many possible terminal counts. The final statement uses the unscaled logarithmic walk. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open Collatz.Bridge (decay decay_pos)
variable {a h D b : ℝ} {n : ℕ}

def bridgeEvent (a h D b : ℝ) (x : Bits n) :=
  live a h x ∧ |level x n| ≤ D ∧ ∃ i ≤ n, level x i ≤ -b

lemma partition_count (F : Bits n → Prop) (s : Finset ℕ) (ht : ∀ x, F x → count x ∈ s) :
    prob slope F = ∑ j ∈ s, prob slope (fun x => F x ∧ count x = j) := by
  let f (j : ℕ) (x : Bits n) : ℝ := if F x ∧ count x = j then 1 else 0
  have he : (∑ j ∈ s, prob slope (fun x => F x ∧ count x = j)) =
      E slope (fun x => ∑ j ∈ s, f j x) := by
    rw [E_sum]
    apply sum_congr rfl
    intro j _
    apply E_congr
    intro x
    by_cases hx : F x <;> by_cases hj : count x = j <;> simp [f,hx,hj]
  rw [he]
  apply E_congr
  intro x
  by_cases hx : F x
  · rw [sum_eq_single_of_mem (count x) (ht x hx)]
    · simp [f,hx]
    intro j _ hj
    simp [f,hj.symm]
  simp [f,hx]

theorem Gauge.window (g : Gauge a) :
    ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (h b : ℝ), 0 ≤ h →
      prob slope (bridgeEvent a h D b (n := n)) ≤ C*(1+h)*exp (-g.κ*b)*decay n := by
  obtain ⟨C,hc,H⟩ := g.endpoint
  have hk := g.hκ
  intro D hD
  let N := ⌊2*D⌋₊ + 1
  have hn : 0 < N := by unfold N; omega
  refine ⟨N*C*exp (g.κ*D),by positivity,?_⟩
  intro n h b hh
  let u := ⌊n*slope+D⌋₊
  let s := (range N).image (fun j => u-j)
  have hu : (u:ℝ) ≤ n*slope+D := Nat.floor_le (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) slope_bias.1.le) hD)
  have he (x : Bits n) (hx : bridgeEvent a h D b x) : count x ∈ s := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx.2.1
    rw [level_last] at h₁ h₂
    have h₃ : count x ≤ u := Nat.le_floor (by linarith)
    have h₄ : u-count x ≤ ⌊2*D⌋₊ := Nat.le_floor (by rw [Nat.cast_sub h₃]; linarith)
    exact mem_image.mpr ⟨u-count x,mem_range.mpr (Nat.lt_succ_of_le h₄),Nat.sub_sub_self h₃⟩
  rw [partition_count _ s he]
  let W := C*(1+h)*exp (g.κ*(D-b))*decay n
  have hd := decay_pos n
  have hw : 0 ≤ W := by unfold W; positivity
  calc
    _ ≤ ∑ _j ∈ s, W := by
      apply sum_le_sum
      intro j _
      by_cases ht : ∃ x : Bits n, bridgeEvent a h D b x ∧ count x = j
      · obtain ⟨x,hx,hj⟩ := ht
        apply le_trans _ ((H n h (level x n) b hh).trans _)
        · apply prob_mono slope_bias
          rintro z ⟨hz,hc'⟩
          exact ⟨hz.1,by rw [level_last,level_last,hj,hc'],hz.2.2⟩
        unfold W
        have h₁ := (abs_le.mp hx.2.1).2
        gcongr
      rw [prob_empty _ (fun x hx => ht ⟨x,hx⟩)]
      exact hw
    _ ≤ N * W := by
      rw [sum_const,nsmul_eq_mul]
      have hs : s.card ≤ N := card_image_le.trans (card_range N).le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hw
    _ = _ := by
      unfold W
      rw [mul_sub,sub_eq_add_neg,exp_add,neg_mul]
      ring

theorem weak_window (ha : 0 < a) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (h b : ℝ), 0 ≤ h →
      prob slope (bridgeEvent a h D b (n := n)) ≤ C*(1+h)*exp (-κ*b)*decay n := by
  obtain ⟨g⟩ := gauge_exists ha
  exact ⟨g.κ,g.hκ,g.window⟩

theorem Gauge.walk_window (g : Gauge a) :
    ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (h b : ℝ), 0 ≤ h →
      prob slope (fun x : Bits n => live a h x ∧ |walk x n| ≤ D ∧
        ∃ i ≤ n, walk x i ≤ -b) ≤ C*(1+h)*exp (-(g.κ/log 3)*b)*decay n := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  intro D hD
  obtain ⟨C,hc,H⟩ := g.window _ (div_nonneg hD hl.le)
  refine ⟨C,hc,?_⟩
  intro n h b hh
  rw [show -(g.κ/log 3)*b = -g.κ*(b/log 3) by ring]
  apply le_trans _ (H n h _ hh)
  apply prob_mono slope_bias
  rintro x ⟨hs,hd,i,hi,he⟩
  refine ⟨hs,?_,i,hi,?_⟩
  · rw [walk_eq,abs_mul,abs_of_pos hl] at hd
    exact (le_div_iff₀ hl).mpr hd
  rw [walk_eq] at he
  rw [← neg_div]
  exact (le_div_iff₀ hl).mpr he

theorem weak_survival (ha : 0 < a) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (h b : ℝ), 0 ≤ h →
      prob slope (fun x : Bits n => live a h x ∧ |walk x n| ≤ D ∧
        ∃ i ≤ n, walk x i ≤ -b) ≤ C*(1+h)*exp (-κ*b)*decay n := by
  obtain ⟨g⟩ := gauge_exists ha
  exact ⟨g.κ/log 3,div_pos g.hκ (log_pos (by norm_num)),g.walk_window⟩

end
end Collatz.B2
