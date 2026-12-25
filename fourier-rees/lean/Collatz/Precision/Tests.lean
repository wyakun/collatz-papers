module

public import Collatz.Precision.Uniform

/-!
# Relative errors for the canonical and the true iterated pair
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

def Actual (s h p a b : ℕ) (G : Schedule) :=
  G.initial s ≡ a [MOD M h] ∧ U^[s] (G.initial s) ≡ b [MOD N p]

def Endpoint (s p b : ℕ) (G : Schedule) := U^[s] (G.initial s) ≡ b [MOD N p]

def Canonical (s h p a b : ℕ) (G : Schedule) := G.event s h p a b

def Raw (s h p a b : ℕ) (G : Schedule) :=
  G.Z s ≡ a [MOD M h] ∧ G.W s ≡ b [MOD N p]

variable {u v A C ε R : ℝ} {s n h p F b : ℕ}

lemma Ready.box (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : Fits v s h p) :
    (K h p:ℝ)*boxError (GapLaw.uniform s hs n) (schedule (s+n)) s h p F R ≤
      (C+7)*loss A s := by
  have ht := t.band hs n hn h p hk
  unfold FourierError at ht
  rw [boxError,mul_add,← mul_assoc,mul_one_div,div_self (K_real _ _).ne',one_mul]
  have hr := t.grid_cost hk
  rw [← mul_div_assoc,mul_comm (K h p:ℝ),mul_div_assoc]
  linarith

theorem Ready.canonical (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : Fits v s h p) (a b : ℕ) :
    |(K h p:ℝ) * value hs n (Canonical s h p a b) - 1| ≤ (C+7)*loss A s := by
  have ht := Rees.canonical_bound (GapLaw.uniform s hs n) (schedule (s+n))
    (S := s+n) (fun _ hw => terminal hw) t.smooth t.cubeFits (t.one hs hn hk) a b
  have he := (mul_le_mul_of_nonneg_left ht (K_real h p).le).trans (t.box hs hn hk)
  rw [← show ∀ y, |(K h p:ℝ)*y| = (K h p:ℝ)*|y| from
    fun y => by rw [abs_mul,abs_of_pos (K_real _ _)],mul_sub,mul_one_div,
    div_self (K_real h p).ne'] at he
  exact he

theorem Ready.actual (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : Fits v s h p) (hp : 0 < p) (a : ℕ) (hb : b%2 = 1) :
    |((K h p:ℝ)/2) * value hs n (Actual s h p a b) - 1| ≤ (C+7)*loss A s := by
  have ht := Rees.actual_bound (GapLaw.uniform s hs n) (schedule (s+n))
    (S := s+n) hs hp hb (fun _ hw => first hw) (fun _ hw => terminal hw)
      t.smooth t.cubeFits (t.one hs hn hk) a
  have hc : 0 < (K h p:ℝ) := K_real _ _
  have he := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (K h p:ℝ)/2)
  have hr : (K h p:ℝ)/2 * (2*(1/(K h p:ℝ))) = 1 := by field_simp
  rw [← mul_assoc ((K h p:ℝ)/2) 2,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  have hpos : 0 < (K h p:ℝ)/2 := by positivity
  have hu := he.trans (t.box hs hn hk)
  rw [← show ∀ y, |(K h p:ℝ)/2*y| = (K h p:ℝ)/2*|y| from
    fun y => by rw [abs_mul,abs_of_pos hpos],mul_sub,hr] at hu
  exact hu

end

end Collatz.Precision
