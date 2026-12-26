module

public import Records.Competition
public import Records.Depth

/-! A common linear precision budget. The cell width, count-tail bound
and finite thresholds in Fits follow from geometric data alone. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Finset Classical Filter Real
open GapLaw (radius radius_eq radius_pos)

noncomputable section

/-- Cuts are listed last first. Each step assigns a fresh interval
[u+m,u+m+d) before its own cut and after every earlier cut. -/
inductive Spaced (δ K : ℝ) (n u : ℕ) : ℕ → List Cut → Prop
  | nil (l : ℕ) : Spaced δ K n u l []
  | tail {m t : ℕ} {cs : List Cut} (prev : Spaced δ K n u m cs)
    (old : ∀ j ∈ cs, j.b ≤ u+m) : Spaced δ K n u (m+t) cs
  | step {m d p : ℕ} {i : Cut} {cs : List Cut}
    (prev : Spaced δ K n u m cs)
    (old : ∀ j ∈ cs, j.b ≤ u+m)
    (endpt : i.b = u+m+d+p)
    (long : δ*n ≤ d) (bcap : (i.b:ℝ) ≤ K*n) (hcap : (i.h:ℝ) ≤ K*n)
    (hw : 0 < i.width) (hu : i.width ≤ 1) :
    Spaced δ K n u (m+d) (i :: cs)

variable {δ K v B c : ℝ} {D n u l d L : ℕ} {cs : List Cut}

lemma Spaced.vol (h : Spaced δ K n u L cs) : 0 < volume cs ∧ volume cs ≤ 1 := by
  induction h with
  | nil => simp [volume]
  | tail _ _ ih => exact ih
  | @step m d p i cs _ _ _ _ _ _ hw hu ih =>
    rw [show volume (i::cs) = i.width * volume cs by simp [volume]]
    exact ⟨mul_pos hw ih.1,(mul_le_of_le_one_right hw.le ih.2).trans hu⟩

lemma rare_small (hd : 3600 ≤ d) :
    rare d ≤ 1/radius (1/3600) d := by
  have hh : (3600:ℝ) ≤ d := by exact_mod_cast hd
  have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [rare,radius_eq,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  conv_rhs => rw [one_div,← exp_neg]
  conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
  rw [← exp_add,exp_le_exp]
  linarith only [ht,hh,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) d)]

lemma from_volume (h : 0 < v) (hd : δ*n ≤ d) (w : ℝ)
    (hw : 1/radius (min v (1/3600)*δ) n ≤ w) :
    1/radius v d ≤ w ∧ 1/radius (1/3600) d ≤ w := by
  have hv := le_min_iff.mp (le_refl (min v (1/3600:ℝ)))
  have hh : 0 ≤ min v (1/3600:ℝ) := by positivity
  have he : min v (1/3600:ℝ)*δ*n ≤ min v (1/3600:ℝ)*d := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd hh
  have hj (z : ℝ) (hz : min v (1/3600:ℝ) ≤ z) : 1/radius z d ≤ w := by
    refine le_trans (one_div_le_one_div_of_le (radius_pos _ _) ?_) hw
    rw [radius_eq,radius_eq]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (he.trans
      (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)))
  exact ⟨hj _ hv.1,hj _ hv.2⟩

theorem Spaced.fit (h : Spaced δ K n u L cs) (hv : 0 < v) (hδ : 0 < δ)
    (hK : 0 < K) (hn : ((max D 3600:ℕ):ℝ) ≤ δ*n)
    (hw : 1/radius (min v (1/3600)*δ) n ≤ volume cs) :
    Fits (2*K/δ) v D u u L cs := by
  induction h with
  | nil => exact .nil _
  | tail _ old ih => exact .tail (ih hw) old
  | @step m d p i cs old hprev he hl hb hh hi hu ih =>
    have hd : max D 3600 ≤ d := by exact_mod_cast hn.trans hl
    rw [show volume (i::cs) = i.width * volume cs by simp [volume]] at hw
    have ho := hw.trans (mul_le_of_le_one_left old.vol.1.le hu)
    have hw' := hw.trans (mul_le_of_le_one_right hi.le old.vol.2)
    have ht := from_volume hv hl i.width hw'
    have hup : 2*K*n ≤ 2*K/δ*d := by
      calc
        _ = 2*K/δ*(δ*n) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
    rw [he] at hb
    push_cast at hb
    refine .step (ih ho) hprev he (by omega) (by omega) ?_ ?_ ht.1 hu
      ((rare_small (by omega)).trans ht.2)
    · push_cast
      linarith only [hup,hb,hh,Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) p]
    linarith only [hup,hb,Nat.cast_nonneg (α := ℝ) u,Nat.cast_nonneg (α := ℝ) m,
      Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) p]

/-- The equal-duration estimate allows arbitrary functions of the past.
The threshold and width are common to all cuts, prefixes and states. -/
theorem displacement_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut},
      Spaced δ K n l d cs → 1/radius c n ≤ volume cs →
      ∀ {ι : Type} (S : Finset ι) (g : ι → Bits l → ℕ) (z : ι → Bits l → ℤ)
      (A : Bits l → Prop) (g₀ : ℕ) (P : Bits (l+d) → Prop),
      (∀ x y, P (Fin.append x y) → full cs n x y ∧ shiftCover cs S g z A n g₀ x y) →
      prob slope P ≤ (prob slope A + S.card * odds^g₀) * (3^cs.length * volume cs) := by
  obtain ⟨v,hv,h⟩ := free_at_large lines logs (show 0 < 2*K/δ by positivity)
  obtain ⟨D,hD⟩ := eventually_atTop.mp h
  refine ⟨min v (1/3600)*δ,by positivity,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (((max D 3600:ℕ):ℝ)/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro l d cs fit hw ι S g z A g₀ P hp
  have ht : ((max D 3600:ℕ):ℝ) ≤ δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hN.le.trans (by exact_mod_cast hn))
  exact displacement_bound hD (fit.fit hv hδ hK ht hw) S g z A n g₀ P hp

/-- The same precision applies to all state-based competitors. -/
theorem competition_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut},
      Spaced δ K n l d cs → 1/radius c n ≤ volume cs →
      ∀ {ι : Type} (S : Finset ι) (σ : ι → Bits l → State)
      (A : Bits l → Prop) (g₀ : ℕ) (P : Bits (l+d) → Prop),
      (∀ x y, P (Fin.append x y) → full cs n x y ∧ covered S σ A n g₀ x y) →
      prob slope P ≤ (prob slope A + S.card * odds^g₀) * (3^cs.length * volume cs) := by
  obtain ⟨c,hc,H⟩ := displacement_linear lines logs hδ hK
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn
  intro l d cs fit hw ι S σ A g₀ P hp
  apply hn fit hw S (fun i x => (σ i x).extra)
    (fun i x => (σ i x).displacement (n-count x)) A g₀
  intro x y h
  obtain ⟨hf,hm⟩ := hp x y h
  exact ⟨hf,shiftCover_of_meeting hf hm⟩

end
end Collatz.B2
