module

public import CollatzRank.PairCount

/-! The pair count gives a fourth-root bound in the dimension of the
periodic part of the state sequence. -/

@[expose] public section
namespace CollatzRank
open Real Polynomial
noncomputable section

private theorem log_le_root {x : ℝ} (hx : 0 < x) : log x ≤ √x := by
  have hs : 0 < √x := sqrt_pos.mpr hx
  have h := log_le_sub_one_of_pos (show 0 < √x/2 by positivity)
  rw [log_div hs.ne' (by norm_num),log_sqrt hx.le] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem small_cutoff {m : ℕ} (hm : 0 < m) :
    log (Nat.lcmUpto 4) ≤ 4 * √(√(2*(m:ℝ)) * log (2*(m:ℝ))) := by
  have hx : (2:ℝ) ≤ 2*m := by exact_mod_cast (show 2 ≤ 2*m by omega)
  have he : log 2 ≤ log (2*(m:ℝ)) := log_le_log (by norm_num) hx
  have hu : log (2*(m:ℝ)) ≤ √(√(2*(m:ℝ)) * log (2*(m:ℝ))) := by
    apply le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul_of_nonneg_right (log_le_root (by positivity)) (log_nonneg (by linarith))
  have hl : Nat.lcmUpto 4 ≤ 2^4 := by decide
  have hh := log_le_log (by exact_mod_cast Nat.lcmUpto_pos 4)
    (show (Nat.lcmUpto 4:ℝ) ≤ 2^4 by exact_mod_cast hl)
  rw [log_pow] at hh
  push_cast at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (he.trans hu) (by norm_num))

theorem PairSupport.log_bound {p m : ℕ} {D : Finset ℕ} (h : PairSupport D p)
    (hp : 0 < p) (hm : 0 < m) (ho : Orders D m) :
    log p ≤ 8 * √(√(2*(m:ℝ)) * log (2*(m:ℝ))) := by
  let L := log (2*(m:ℝ))
  let V := √(2*(m:ℝ))
  let W := √(V*L)
  let t := max 2 ⌊W/3⌋₊
  have hx : (2:ℝ) ≤ 2*m := by exact_mod_cast (show 2 ≤ 2*m by omega)
  have hL : 0 < L := log_pos (by linarith)
  have hV : 0 < V := by dsimp [V]; positivity
  have hW : 0 < W := sqrt_pos.mpr (by positivity)
  have hs : W^2 = V*L := sq_sqrt (by positivity)
  have hl : L ≤ W := le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_mul_of_nonneg_right (log_le_root (by positivity)) hL.le)
  have ht : 2 ≤ t := le_max_left _ _
  have ht' : W ≤ 3*((t:ℝ)+1) := by
    have he : (⌊W/3⌋₊:ℝ) ≤ t := by exact_mod_cast (le_max_right 2 ⌊W/3⌋₊)
    linarith [Nat.lt_floor_add_one (W/3)]
  have ha : log (Nat.lcmUpto (2*t)) ≤ 4*W := by
    rcases le_total ⌊W/3⌋₊ 2 with h₀|h₀
    · have hv : t = 2 := max_eq_left h₀
      rw [hv]
      exact small_cutoff hm
    · have hv : (t:ℝ) ≤ W/3 := by
        rw [show t = ⌊W/3⌋₊ from max_eq_right h₀]
        exact Nat.floor_le (by positivity)
      rw [← Chebyshev.psi_eq_log_lcmUpto]
      refine (Chebyshev.psi_le_const_mul_self (by positivity)).trans ?_
      have hfour : log 4 ≤ 2 := by
        rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
        linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hfour (Nat.cast_nonneg (α := ℝ) t)]
  let c := (heavy p t).card
  have hb : (c:ℝ)*L ≤ 4*W := by
    have hh : ((c:ℝ)-1)*(t+1) ≤ V := by
      have hh' := h.cutoff ho ht
      have he : (↑(c-1):ℝ)*((t:ℝ)+1) ≤ Nat.sqrt (2*m) := by exact_mod_cast hh'
      have hv : (Nat.sqrt (2*m):ℝ) ≤ V := le_sqrt_of_sq_le (by
        rw [sq]; exact_mod_cast Nat.sqrt_le (2*m))
      have hc : (c:ℝ)-1 ≤ ↑(c-1) := by
        rw [sub_le_iff_le_add]; exact_mod_cast (show c ≤ c-1+1 by omega)
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (he.trans hv)
    by_cases hc : (c:ℝ) ≤ 1
    · nlinarith
    have hu : ((c:ℝ)-1)*W ≤ 3*V := by
      nlinarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ (c:ℝ)-1 by linarith)]
    have hu' : ((c:ℝ)-1)*L ≤ 3*W := by
      apply le_of_mul_le_mul_right _ hW
      nlinarith [mul_le_mul_of_nonneg_right hu hL.le]
    linarith
  have hu : (p:ℝ) ≤ (Nat.lcmUpto (2*t):ℝ) * (2*(m:ℝ))^c := by
    exact_mod_cast h.state_bound hp ho t
  have hh := log_le_log (by exact_mod_cast hp) hu
  rw [log_mul (by exact_mod_cast Nat.lcmUpto_ne_zero (2*t)) (by positivity),log_pow] at hh
  change log (p:ℝ) ≤ 8 * W
  exact hh.trans ((add_le_add ha hb).trans_eq (by ring))

/-- At any positive cycle, take the order of the known state filter and
subtract its initial zero-root multiplicity. -/
theorem state_period_cost {x : ℤ} {a p : ℕ} {P : ℚ[X]} (hx : 0 < x)
    (hf : FirstReturn x a p) (hP : LeastFilter (fun i => (orbit x i:ℚ)) P) :
    let m := P.natDegree-a
    (∃ F D, P = X^a*F ∧ F ∣ X^p-1 ∧ Orders D m ∧
      (∀ j, j ∈ D ↔ j ∣ p ∧ cyclotomic j ℚ ∣ F) ∧ PairSupport D p) ∧
    (∀ t, 2 ≤ t →
      let c := (heavy p t).card
      (c*c-c)*(t+1)^2 ≤ 2*m ∧ p ≤ Nat.lcmUpto (2*t) * (2*m)^c) ∧
    log p ≤ 8 * √(√(2*(m:ℝ)) * log (2*(m:ℝ))) := by
  obtain ⟨_,F,c,he,hm,hk,hc,hd⟩ := transient_exact hx (states_read x) hP hf
  rw [hc.2 rfl,map_one] at hd
  have hn : F ≠ 0 := by intro h; simp [h] at hm
  have hF := hP.kills
  rw [he] at hF
  obtain ⟨D,ho,hdiv,_,hs⟩ := pair_support hf.pos hn hd (no_mixed_period hx hf hF)
  dsimp only
  rw [show P.natDegree-a = F.natDegree by omega]
  exact ⟨⟨F,D,he,hd,ho,hdiv,hs⟩,fun t ht => ⟨hs.count ho ht,hs.state_bound hf.pos ho t⟩,
    hs.log_bound hf.pos hm ho⟩

end
end CollatzRank
