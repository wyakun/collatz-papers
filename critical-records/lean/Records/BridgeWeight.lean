module

public import Records.Middle
public import Records.First

/-! Section 4. An exponentially discounted visit of a bridge, uniformly in the floor and the endpoint. This estimate also supplies the first moment in Section 8. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {j d S n i : ℕ} {R y t q : ℝ}

def series (i : ℕ) (q : ℝ) := ∑' r : ℕ, ((r:ℝ)+4)^i * q^r

lemma series_sum (i : ℕ) (hq : 0 ≤ q) (hu : q < 1) :
    Summable (fun r : ℕ => ((r:ℝ)+4)^i*q^r) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hq]
  have h := ((summable_pow_mul_geometric_of_norm_lt_one i hn).add
    (summable_geometric_of_norm_lt_one hn)).mul_left ((5:ℝ)^i)
  apply Summable.of_nonneg_of_le (fun r => by positivity) _ h
  intro r
  by_cases hr : r=0
  · subst r; simp only [Nat.cast_zero,zero_add,pow_zero,mul_one]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ)≤5) _).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity : (0:ℝ)≤5^i))
  rw [← mul_assoc,← mul_pow]
  gcongr
  linarith

lemma series_le (i : ℕ) (hq : 0 ≤ q) (hu : q < 1) (s : Finset ℕ) :
    ∑ r ∈ s, ((r:ℝ)+4)^i*q^r ≤ series i q :=
  (series_sum i hq hu).sum_le_tsum s fun _ _ => by positivity

lemma series_pos (i : ℕ) (hq : 0 < q) (hu : q < 1) : 0 < series i q :=
  (series_sum i hq.le hu).tsum_pos (fun _ => by positivity) 0 (by positivity)

def pinned (R y : ℝ) (x : Bits S) := Above slope 1 R x ∧ level x S = y

def visitAt (R y t : ℝ) (j : ℕ) (x : Bits S) :=
  if pinned R y x then exp (-t*(R+level x j)) else 0

def visitC (t : ℝ) := constantB^2 * series 2 (exp (-t))

lemma visitC_pos (ht : 0 < t) : 0 < visitC t :=
  mul_pos (pow_pos constantB_pos _) (series_pos _ (exp_pos _) (exp_lt_one_iff.mpr (by linarith)))

lemma pinned_split {x : Bits j} {z : Bits d} (h : pinned R y (Fin.append x z)) :
    Above slope 1 R x ∧ pinned (R+level x j) (y-level x j) z := by
  have he := h.2
  rw [level_right x z le_rfl] at he
  refine ⟨?_,?_,by linarith⟩
  · intro i hi
    change 0 ≤ R + level x i
    rw [← level_left x z hi]
    exact h.1 i (by omega)
  intro i hi
  change 0 ≤ (R + level x j) + level z i
  rw [add_assoc,← level_right x z hi]
  exact h.1 _ (by omega)

lemma pinned_cost (hR : 0 ≤ R) (hy : 0 ≤ R+y) (j : ℕ) :
    prob slope (pinned R y (S := j)) ≤ constantB*(R+1)*(R+y+2)*db j := by
  apply unit_cost hR hy
  intro x h
  exact ⟨h.1,by rw [h.2],by rw [h.2]; linarith⟩

lemma one_bin (hR : 0 ≤ R) (hy : 0 ≤ R+y) (ht : 0 < t) (l : ℕ) :
    E slope (fun x : Bits j => E slope (fun z : Bits d =>
      if bin R x=l then visitAt R y t j (Fin.append x z) else 0)) ≤
      constantB^2*(R+1)*(R+y+2)*db j*db d * (((l:ℝ)+4)^2*exp (-t)^l) := by
  let A := exp (-t)^l * (constantB*((l:ℝ)+4)*(R+y+2)*db d)
  have hc := constantB_pos
  have hd := decay_pos d
  have hj := decay_pos j
  have ha : 0 ≤ A := by unfold A; positivity
  have h (x : Bits j) : E slope (fun z : Bits d =>
      if bin R x=l then visitAt R y t j (Fin.append x z) else 0) ≤
      A*(if early R l x then 1 else 0) := by
    by_cases he : early R l x
    · rw [ite_eq_left he,mul_one]
      have hh := early_bounds he
      have hu := pinned_cost (show 0 ≤ R+level x j from he.1 _ le_rfl)
        (show 0 ≤ R+level x j+(y-level x j) by linarith) d
      have hv : prob slope (pinned (R+level x j) (y-level x j) (S := d)) ≤
          constantB*((l:ℝ)+4)*(R+y+2)*db d := by
        apply hu.trans
        rw [show R+level x j+(y-level x j)=R+y by ring]
        gcongr constantB * ?_ * (R+y+2) * db d
        linarith only [hh.2]
      apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ exp (-t)^l))
      rw [prob,← E_mul]
      apply E_mono slope_bias
      intro z
      rw [ite_eq_left he.2,visitAt]
      split
      · rename_i hz
        rw [ite_eq_left (pinned_split hz).2,mul_one,level_left x z le_rfl,
          ← exp_nat_mul,exp_le_exp,mul_comm (l:ℝ)]
        exact mul_le_mul_of_nonpos_left hh.1 (by linarith)
      split <;> positivity
    rw [ite_eq_right he,mul_zero,← E_const (n := d) slope 0]
    apply E_mono slope_bias
    intro z
    by_cases hb : bin R x=l
    · have hn : ¬pinned R y (Fin.append x z) := fun hz => he ⟨(pinned_split hz).1,hb⟩
      simp [hb,visitAt,hn]
    simp [hb]
  apply (E_mono slope_bias h).trans
  rw [E_mul]
  have h₀ := unit_cost hR (Nat.cast_nonneg (α := ℝ) l) (early R l (m := j))
    (fun _ h => ⟨h.1,early_bounds h⟩)
  apply le_trans (mul_le_mul_of_nonneg_left h₀ ha)
  apply le_trans (mul_le_mul_of_nonneg_left
    (show constantB*(R+1)*((l:ℝ)+2)*db j ≤ constantB*(R+1)*((l:ℝ)+4)*db j by
      gcongr; norm_num) ha)
  exact le_of_eq (by unfold A; ring)

theorem bridge_visit (hR : 0 ≤ R) (hy : 0 ≤ R+y) (ht : 0 < t) (hj : j ≤ S) :
    E slope (visitAt R y t j (S := S)) ≤ visitC t*(R+1)*(R+y+2)*db j*db (S-j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left,E_append]
  let I := (univ : Finset (Bits j)).image (bin R)
  have eq (x : Bits j) (z : Bits d) :
      visitAt R y t j (Fin.append x z) = ∑ l ∈ I,
        if bin R x=l then visitAt R y t j (Fin.append x z) else 0 := by
    rw [sum_eq_single_of_mem (bin R x) (mem_image_of_mem _ (mem_univ _))]
    · simp
    intro l _ hl
    simp [Ne.symm hl]
  rw [E_congr slope fun (x : Bits j) => E_congr slope (eq x)]
  let f (l : ℕ) (x : Bits j) (z : Bits d) :=
    if bin R x=l then visitAt R y t j (Fin.append x z) else 0
  apply (E_congr slope fun x => E_sum slope I (fun l z => f l x z)).le.trans
  apply (E_sum slope I (fun l x => E slope (f l x))).le.trans
  have hu := series_le 2 (exp_pos (-t)).le (exp_lt_one_iff.mpr (by linarith)) I
  have hd := decay_pos d
  have hj' := decay_pos j
  have hc := constantB_pos
  let A := constantB^2*(R+1)*(R+y+2)*db j*db d
  apply le_trans (b := A * ∑ r ∈ I, ((r:ℝ)+4)^2*exp (-t)^r)
  · rw [mul_sum]; exact sum_le_sum fun l _ => one_bin hR hy ht l
  apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ A by unfold A; positivity)).trans
  exact le_of_eq (by unfold A visitC; ring)

end Band

end
end Collatz.B2
