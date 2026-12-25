module

public import Collatz.Precision.Actual

/-!
# Uniform interval bounds under both laws
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {u v A C ε R l : ℝ} {s h p F : ℕ} {d : Law}

theorem Ready.interval (t : Ready ε u v A C s F R) (he : 0 < ε) (hC : 0 < C)
    (hs : 0 < s) (hd : d.Valid ε s) (hk : Fits v s h p)
    (a : ℕ) (b : Side) (hl : 0 ≤ l) (hu : l + 1/N p ≤ 1)
    (J : ℝ → Prop) (jin : ∀ z, l < z → z < l+1/N p → J z)
    (jout : ∀ z, J z → l ≤ z ∧ z ≤ l+1/N p) :
    |(K h p:ℝ) * prob hs d (RealTest s h a b J) - 1| ≤ (C+23)*loss A s := by
  have ht := t.average he hs hd hk (Fits.one h p) le_rfl (by positivity : 0 ≤ C+11)
    (P := RealTest s h a b J) (fun _ hn => t.real_test hs hn hk a b hl hu J jin jout)
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (loss_pos _ hs).le)

theorem Ready.on_line (t : Ready ε u v A C s F R) (he : 0 < ε) (hC : 0 < C)
    (hs : 0 < s) (hd : d.Valid ε s) (hk : Fits v s h p)
    (a : ℕ) (b : Side) (J : ℝ → Prop) (jout : ∀ z, J z → l ≤ z ∧ z ≤ l+1/N p) :
    (K h p:ℝ) * prob hs d (Unreduced s h a b J) ≤ 1+(C+23)*loss A s := by
  have ht := GapLaw.upper he hs hd t.margin (Fits.one h p)
    (mul_nonneg (by positivity : 0 ≤ C+22) (loss_pos A hs).le)
    (P := Unreduced s h a b J) (fun _ hn => t.unreduced hs hn hk a b J jout)
  linarith [t.loss_of_width he hk le_rfl]

/-- Any choice of endpoints is allowed and both real coordinates
are covered by the same width. -/
theorem intervals (he : 0 < ε) (ha : 0 < A) (hx : Exchange) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p, Fits v s h p → ∀ (a : ℕ) (b : Side) (l : ℝ) (J : ℝ → Prop),
          (∀ z, J z → l ≤ z ∧ z ≤ l+1/N p) →
          ((K h p:ℝ) * prob hs d (Unreduced s h a b J) ≤ 1+C*loss A s) ∧
          (0 ≤ l → l + 1/N p ≤ 1 → (∀ z, l < z → z < l+1/N p → J z) →
            |(K h p:ℝ) * prob hs d (RealTest s h a b J) - 1| ≤ C*loss A s) := by
  obtain ⟨u,v,C,hv,hC,ht⟩ := available he ha hx
  refine ⟨v,C+23,hv,by positivity,?_⟩
  filter_upwards [ht] with s h' hs d hd h p hk a b l J hj
  obtain ⟨_,_,t⟩ := h'
  exact ⟨t.on_line he hC hs hd hk a b J hj,
    fun hl hu ho => t.interval he hC hs hd hk a b hl hu J ho hj⟩

end

end Collatz.Precision
