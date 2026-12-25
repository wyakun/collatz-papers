module

public import Collatz.Precision.Conclusions
public import Collatz.Continuation.Main

/-!
# Common widths and thresholds for the joint laws

The simultaneous statements take the smaller of two widths before the
choice of the sampling law or the residue tests. The last result gives
the absolute-sum criterion of Rees at h = 0, including precision zero.
-/

@[expose] public section

namespace Collatz.Precision.Conclusions

open Filter Finset Fourier Rees Matching GapLaw

noncomputable section

variable {ε A c : ℝ}

lemma trivial_sum {s : ℕ} (hs : 0 < s) (d : Law) : sigma hs d 0 0 = 0 := by
  have h : nonzero 0 0 = ∅ := by
    ext ⟨a,b⟩
    simp [nonzero,rect,N,M]
  rw [sigma,h,sum_empty]

/-- Increasing the error allowance preserves all clauses, including the
uniform estimate on a range of future descent times. -/
lemma predictions_mono {s m : ℕ} {hs : 0 < s} {d : Law} {E : Schedule → Prop} {η η' : ℝ}
    (ht : Continuation.Predictions hs d E m η) (h : η ≤ η') :
    Continuation.Predictions hs d E m η' := by
  obtain ⟨hpos,hword,hgaps,htv,hdec⟩ := ht
  refine ⟨hpos,?_,?_,?_,hdec⟩
  · intro n hn w
    exact (hword n hn w).trans
      (mul_le_mul_of_nonneg_right h (one_div_pos.mpr (N_real n)).le)
  · intro j hj z hz
    exact (hgaps j hj z hz).trans
      (mul_le_mul_of_nonneg_right h (Continuation.model_nn (by norm_num) z))
  · intro j hj hm P
    exact (htv j hj hm P).trans (add_le_add h le_rfl)

variable (lines : Collatz.Subspace.External.Schlickewei23)
variable (logs : Collatz.Separation.External.BLS)

include lines logs

/-- Theorem 1.2. Only the raw coordinates occur in the absolute sum. -/
theorem joint_residues (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p, Fits v s h p → sigma hs d h p ≤ C*loss A s ∧ ∀ a b,
          |(K h p:ℝ)*prob hs d (Canonical s h p a b)-1| ≤ C*loss A s ∧
          |(K h p:ℝ)*prob hs d (Raw s h p a b)-1| ≤ C*loss A s := by
  obtain ⟨v,C,hv,hC,h₁⟩ := pairs lines logs he ha
  obtain ⟨u,D,hu,_,h₂⟩ := unreduced lines logs he ha
  refine ⟨min v u,max C D,lt_min hv hu,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂] with s h₁' h₂' hs d hd h p hk
  have hcan := h₁' hs d hd h p (hk.mono (min_le_left v u))
  obtain ⟨hab,hraw⟩ := h₂' hs d hd h p (hk.mono (min_le_right v u))
  have hl := (loss_pos A hs).le
  have h₁C := mul_le_mul_of_nonneg_right (le_max_left C D) hl
  have h₂D := mul_le_mul_of_nonneg_right (le_max_right C D) hl
  exact ⟨hab.trans h₂D,fun a b => ⟨(hcan a b).1.trans h₁C,(hraw a b).trans h₂D⟩⟩

/-- Theorem 1.3. In the second clause the parity correction is specified. -/
theorem joint_windows (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p q, Fits v s h (p+q) → ∀ (a b : ℕ) (side : Side) (l : ℝ) (J : ℝ → Prop),
          0 ≤ l → l + 1/N q ≤ 1 →
          (∀ z, l < z → z < l+1/N q → J z) →
          (∀ z, J z → l ≤ z ∧ z ≤ l+1/N q) →
          |(K h (p+q):ℝ)*prob hs d (JointWindow.test s h p a b side J)-1| ≤ C*loss A s ∧
          (0 < p → b%2 = 1 → ∀ j < 2,
            |(K h (p+q):ℝ)*prob hs d (JointWindow.actualTest s h p a b j side J)-1| ≤
              C*loss A s) := by
  obtain ⟨v,C,hv,hC,h₁⟩ := JointWindow.joint_window lines logs he ha
  obtain ⟨u,D,hu,_,h₂⟩ := JointWindow.actual_window lines logs he ha
  refine ⟨min v u,max C D,lt_min hv hu,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂] with s h₁' h₂' hs d hd h p q hk a b side l J hl hu' hi ho
  have hn := (loss_pos A hs).le
  constructor
  · exact (h₁' hs d hd h p q (hk.mono (min_le_left v u)) a b side l J hl hu' hi ho).trans
      (mul_le_mul_of_nonneg_right (le_max_left C D) hn)
  intro hp hb j hj
  exact (h₂' hs d hd h p q (hk.mono (min_le_right v u)) hp a b j hb hj side l J hl hu' hi ho).trans
    (mul_le_mul_of_nonneg_right (le_max_right C D) hn)

/-- Corollaries 1.4 and 8.4. The width and error constant are fixed
before the choice of the conditioning event or the length of the future. -/
theorem joint_predictions (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        (∀ h m, Fits v s h (m+1) → ∀ a,
          Continuation.Predictions hs d (Precision.start s h a) m (C * loss A s)) ∧
        (∀ h m q, Fits v s h (m+1+q) →
          ∀ (a j : ℕ), j < 2 → ∀ (side : Side) (l : ℝ) (J : ℝ → Prop),
            0 ≤ l → l + 1/N q ≤ 1 →
            (∀ z, l < z → z < l+1/N q → J z) →
            (∀ z, J z → l ≤ z ∧ z ≤ l+1/N q) →
            Continuation.Predictions hs d (JointWindow.given s h a j side J) m (C * loss A s)) := by
  obtain ⟨v,C,hv,hC,h₁⟩ := Continuation.starting_class lines logs he ha
  obtain ⟨u,D,hu,_,h₂⟩ := Continuation.window lines logs he ha
  refine ⟨min v u,max C D,lt_min hv hu,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂] with s h₁' h₂' hs d hd
  have hn := (loss_pos A hs).le
  constructor
  · intro h m hk a
    exact predictions_mono (h₁' hs d hd h m (hk.mono (min_le_left v u)) a)
      (mul_le_mul_of_nonneg_right (le_max_left C D) hn)
  intro h m q hk a j hj side l J hl hr hi ho
  exact predictions_mono
    (h₂' hs d hd h m q (hk.mono (min_le_right v u)) a j hj side l J hl hr hi ho)
    (mul_le_mul_of_nonneg_right (le_max_right C D) hn)

/-- The sufficient condition of Rees, Lemma 4.4, for both sampling laws. -/
theorem rees_criterion (he : 0 < ε) (hc : 0 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ s : ℕ, ∀ hs : 0 < s, ∀ d : Law, d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ w*s → sigma hs d 0 p ≤ c := by
  obtain ⟨v,C,hv,_,h⟩ := unreduced lines logs he (A := 1) one_pos
  obtain ⟨w,hw,hv',hstart⟩ := all_lengths hv (h.and (make_small one_pos hc C))
  refine ⟨w,hw,?_⟩
  intro s hs d hd p hp
  by_cases hpos : 0 < p
  · obtain ⟨hr,hl⟩ := hstart s p hpos hp
    exact (hr hs d hd 0 p ((fits_binary hp).mono hv')).1.trans hl
  rw [Nat.eq_zero_of_not_pos hpos,trivial_sum]
  exact hc.le

end

end Collatz.Precision.Conclusions
