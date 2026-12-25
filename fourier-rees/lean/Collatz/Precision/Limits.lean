module

public import Collatz.Continuation.Model

/-!
# Necessary upper bounds on a linear width

A largest atom obstruction and a support obstruction. These tests of
the possible widths require neither Diophantine input.
-/

@[expose] public section

namespace Collatz.Precision.Limits

open Filter Topology Function Finset Real Rees GapLaw Continuation Classical

noncomputable section

variable {s p T : ℕ} {μ C w : ℝ} {f : Schedule → ℕ}

def Cap (hs : 0 < s) (μ C : ℝ) (p : ℕ) (f : Schedule → ℕ) : Prop :=
  ∀ b : ℕ, prob hs (.geometric μ) (fun G => f G % N p = b) ≤ C/N p

lemma atom_sum (hs : 0 < s) (hμ : 1 < μ) (P : Schedule → Prop) :
    HasSum (fun z : Lists s =>
      model μ z * if P (fromFailures hs z) then 1 else 0) (prob hs (.geometric μ) P) := by
  simp only [model_product]
  exact geometric_prob hs hμ P

theorem all_ones {hs : 0 < s} (hμ : 1 < μ) (hc : Cap hs μ C p f) :
    (N p:ℝ) ≤ C*μ^s := by
  let z₀ : Lists s := fun _ => 0
  let b := f (fromFailures hs z₀) % N p
  let P := fun G => f G % N p = b
  have h := atom_sum hs hμ P
  have hz := h.summable.le_tsum z₀ (fun z _ => mul_nonneg (model_nn hμ _) (by split <;> norm_num))
  rw [h.tsum_eq,ite_eq_left (show P (fromFailures hs z₀) from rfl),mul_one] at hz
  have ht := hz.trans (hc b)
  have hm : 0 < μ := by linarith
  rw [show model μ z₀ = 1/μ^s by simp [model,z₀,one_div],div_le_div_iff₀
    (pow_pos hm _) (N_real _),one_mul] at ht
  exact ht

theorem support {hs : 0 < s} (hμ : 1 < μ) (hc : Cap hs μ C p f)
    (hT : ∀ G : Schedule, G.E 0 = 0 → f G < T) : (N p:ℝ) ≤ C*T := by
  let P (b : ℕ) (G : Schedule) := f G % N p = b
  have h := hasSum_sum (s := range T) (fun b _ => atom_sum hs hμ (P b))
  have he : (1:ℝ) = ∑ b ∈ range T, prob hs (.geometric μ) (P b) := by
    refine (model_sum hs hμ).unique (h.congr_fun ?_)
    intro z
    have hi := hT (fromFailures hs z) (GapLaw.start (encode hs z))
    have hk : f (fromFailures hs z) % N p ∈ range T :=
      mem_range.mpr (lt_of_le_of_lt (Nat.mod_le _ _) hi)
    rw [← mul_sum]
    rw [sum_eq_single_of_mem _ hk]
    · rw [ite_eq_left (show P _ _ from rfl),mul_one]
    intro b _ hb
    exact ite_eq_right (show ¬P b (fromFailures hs z) from Ne.symm hb)
  have hu : (1:ℝ) ≤ T*(C/N p) := by
    rw [he]
    exact (sum_le_sum (s := range T) (fun b _ => hc b)).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul])
  rwa [← mul_div_assoc,le_div_iff₀ (N_real _),one_mul,mul_comm] at hu

lemma raw_lt (hs : 0 < s) (G : Schedule) : G.W s < s*M s := by
  rw [G.W_lift,mul_comm s]
  have hh := Nat.mul_le_mul_left (M s) (show G.carry s + 1 ≤ s from G.carry_lt hs)
  rw [Nat.mul_add,Nat.mul_one] at hh
  have := G.u_lt s
  omega

lemma actual_lt (hs : 0 < s) (G : Schedule) (hz : G.E 0 = 0) :
    U^[s] (G.initial s) < 2*M s := by
  rw [(Schedule.actual_pair hz hs).2.2,Schedule.final,two_mul]
  have hh := Nat.mul_le_mul_left (M s) (show Schedule.fixBit (G.u s) ≤ 1 from
    Nat.le_of_lt_succ (Schedule.fixBit_lt _))
  rw [Nat.mul_one] at hh
  exact Nat.add_lt_add_of_lt_of_le (G.u_lt s) hh

/-- Exponential growth over a fixed base cannot be absorbed into
a fixed polynomial factor. We use only degree one. -/
lemma compare_base {B : ℝ} (hB : 0 < B)
    (h : ∀ᶠ s : ℕ in atTop, (N ⌊w*s⌋₊ : ℝ) ≤ C*s*B^s) :
    w ≤ logb 2 B := by
  rw [le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hB]
  by_contra! hn
  have hp : 0 < (2:ℝ)^w := by positivity
  have hh : |B/2^w| < 1 := by rw [abs_of_pos (by positivity)]; exact (div_lt_one hp).mpr hn
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hh).const_mul (2*C)
  rw [mul_zero] at ht
  obtain ⟨s,hs,he⟩ := (h.and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  have hl := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (Nat.lt_floor_add_one (w*s))
  rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_natCast,rpow_one,
    rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hl
  simp only [N,Nat.cast_pow,Nat.cast_ofNat] at hs
  simp only [pow_one,div_pow] at he
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (pow_pos hp _),one_mul] at he
  linarith

def OnBand (μ C w : ℝ) (f : ℕ → Schedule → ℕ) : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ hs : 0 < s, ∀ p : ℕ, (p:ℝ) ≤ w*s → Cap hs μ C p (f s)

theorem necessary {f : ℕ → Schedule → ℕ} (hw : 0 ≤ w) (hμ : 1 < μ) (hc : 0 < C)
    (hf : ∀ s : ℕ, 0 < s → ∀ G : Schedule, G.E 0 = 0 → f s G < 2*s*M s)
    (h : OnBand μ C w f) : w ≤ min (logb 2 μ) (logb 2 3) := by
  have hm : 0 < μ := by linarith
  have hp : ∀ᶠ s : ℕ in atTop, ∃ hs : 0 < s, Cap hs μ C ⌊w*s⌋₊ (f s) := by
    filter_upwards [h,eventually_gt_atTop 0] with s H hs
    exact ⟨hs,H hs _ (Nat.floor_le (by positivity))⟩
  refine le_min (compare_base (C := C) hm ?_) (compare_base (C := 2*C)
    (by norm_num : (0:ℝ)<3) ?_)
  · filter_upwards [hp] with s hs
    obtain ⟨hs,ha⟩ := hs
    have ht : (1:ℝ) ≤ s := by exact_mod_cast hs
    exact (all_ones hμ ha).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc.le ht) (by positivity))
  filter_upwards [hp] with s hs
  obtain ⟨hs,ha⟩ := hs
  have he := support hμ ha (hf _ hs)
  refine he.trans_eq ?_
  rw [M,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  push_cast
  ring

theorem raw (hw : 0 ≤ w) (hμ : 1 < μ) (hc : 0 < C)
    (h : OnBand μ C w (fun s G => G.W s)) :
    w ≤ min (logb 2 μ) (logb 2 3) := by
  apply necessary hw hμ hc _ h
  intro s hs G _
  exact (raw_lt hs G).trans_le (Nat.mul_le_mul_right _ (by omega))

theorem actual (hw : 0 ≤ w) (hμ : 1 < μ) (hc : 0 < C)
    (h : OnBand μ C w (fun s G => U^[s] (G.initial s))) :
    w ≤ min (logb 2 μ) (logb 2 3) := by
  apply necessary hw hμ hc _ h
  intro s hs G hz
  exact (actual_lt hs G hz).trans_le (Nat.mul_le_mul_right _ (by omega))

end

end Collatz.Precision.Limits
