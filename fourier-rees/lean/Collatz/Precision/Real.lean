module

public import Collatz.Precision.Tests

/-!
# Interval tests at each retained total
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

def RealTest (s h a : ℕ) (b : Side) (J : ℝ → Prop) (G : Schedule) :=
  G.n s ≡ a [MOD M h] ∧ J (b.coordinate G s)

def Unreduced (s h a : ℕ) (b : Side) (J : ℝ → Prop) (G : Schedule) :=
  G.Z s ≡ a [MOD M h] ∧ J (b.unreduced G s)

variable {u v A C ε R l : ℝ} {s n h p F : ℕ}

lemma factor (h p : ℕ) : (K h p:ℝ) = (K h 0:ℝ) * N p := by
  simp [K,N]

lemma normalize (h p : ℕ) : (K h p:ℝ) * (1/(N p:ℝ)/K h 0) = 1 := by
  rw [factor]
  have ht := K_real h 0
  have hn := N_real p
  field_simp

lemma displacement (s h p : ℕ) (R : ℝ) :
    (K h p:ℝ) * (4*(1/((N s:ℝ)*K h 0)) + 7/R) =
      4*((N p:ℝ)/N s) + 7*((K h p:ℝ)/R) := by
  rw [mul_add]
  apply congrArg₂ (·+·)
  · rw [factor]
    have ht := K_real h 0
    have hn := N_real s
    field_simp
  ring

theorem Ready.real_test (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : Fits v s h p) (a : ℕ) (b : Side) (hl : 0 ≤ l) (hu : l + 1/N p ≤ 1)
    (J : ℝ → Prop) (jin : ∀ z, l < z → z < l+1/N p → J z)
    (jout : ∀ z, J z → l ≤ z ∧ z ≤ l+1/N p) :
    |(K h p:ℝ) * value hs n (RealTest s h a b J) - 1| ≤ (C+11)*loss A s := by
  have ht := Rees.real_bound (GapLaw.uniform s hs n) (schedule (s+n)) hs
    (S := s+n) (fun _ hw => terminal hw) t.smooth t.cubeFits (t.one hs hn hk.noBinary)
    a b hl (by positivity) hu J jin jout
  have he := mul_le_mul_of_nonneg_left ht (K_real h p).le
  rw [← show ∀ y, |(K h p:ℝ)*y| = (K h p:ℝ)*|y| from
    fun y => by rw [abs_mul,abs_of_pos (K_real _ _)],mul_sub,normalize] at he
  refine he.trans ?_
  rw [add_assoc,mul_add,← mul_assoc,normalize,one_mul,Collatz.Precision.displacement]
  have ht' := t.band hs n hn h 0 hk.noBinary
  unfold FourierError at ht'
  linarith [t.grid_cost hk,t.displacement hk]

theorem Ready.unreduced (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : Fits v s h p) (a : ℕ) (b : Side)
    (J : ℝ → Prop) (jout : ∀ z, J z → l ≤ z ∧ z ≤ l+1/N p) :
    (K h p:ℝ) * value hs n (Unreduced s h a b J) ≤ 1+(C+22)*loss A s := by
  have hp : (1:ℝ) ≤ N p := by exact_mod_cast (show 1 ≤ N p from N_pos p)
  have ht := Rees.raw_real_bound (GapLaw.uniform s hs n) (schedule (s+n)) hs
    (S := s+n) (fun _ hw => terminal hw) t.smooth t.cubeFits (t.one hs hn hk.noBinary)
    a b (by positivity) (one_div_le_one_div_of_le zero_lt_one hp |>.trans_eq (by norm_num)) J jout
  refine (mul_le_mul_of_nonneg_left ht (K_real h p).le).trans ?_
  rw [mul_add,← mul_assoc,normalize,one_mul,mul_left_comm _ 2,Collatz.Precision.displacement]
  have ht' := t.band hs n hn h 0 hk.noBinary
  unfold FourierError at ht'
  linarith [t.grid_cost hk,t.displacement hk]

end

end Collatz.Precision
