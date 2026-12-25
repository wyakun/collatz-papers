module

public import Collatz.Bridge.Binomial

/-!
# A comparison at two neighboring lengths without an asymptotic formula
-/

@[expose] public section

namespace Collatz.Conditioning

open Finset Rates Powers

noncomputable section

variable {p : ℝ} {n k : ℕ}

lemma same_successes (p : ℝ) (hk : k ≤ n) :
    ((n:ℝ)+1-k)*atom p (n+1) k = ((n:ℝ)+1)*(1-p)*atom p n k := by
  have he : (n.choose k:ℝ)*(n+1) =
      (Nat.choose (n+1) k:ℝ)*((n:ℝ)+1-k) := by
    have h := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_mul_succ_eq n k)
    simpa only [Nat.cast_mul,Nat.cast_sub (by omega : k ≤ n+1),Nat.cast_add,Nat.cast_one] using h
  rw [Bridge.atom_choose,Bridge.atom_choose,
    show n+1-k=n-k+1 by omega,pow_succ]
  linarith only [congrArg (fun z : ℝ => z*(1-p)*p^k*(1-p)^(n-k)) he]

lemma one_more (p : ℝ) (n k : ℕ) :
    ((k:ℝ)+1)*atom p (n+1) (k+1) = ((n:ℝ)+1)*p*atom p n k := by
  have he : ((n:ℝ)+1)*n.choose k = (Nat.choose (n+1) (k+1):ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [Bridge.atom_choose,Bridge.atom_choose,Nat.add_sub_add_right,pow_succ]
  linarith only [congrArg (fun z : ℝ => z*p*p^k*(1-p)^(n-k)) he]

lemma advance (p : ℝ) (hk : k ≤ n) :
    ((n:ℝ)+1)*atom p n k =
      ((n:ℝ)+1-k)*atom p (n+1) k + ((k:ℝ)+1)*atom p (n+1) (k+1) := by
  rw [same_successes p hk,one_more]
  ring

lemma adjacent (p : ℝ) (hk : k < n) :
    ((k:ℝ)+1)*(1-p)*atom p n (k+1) = ((n:ℝ)-k)*p*atom p n k := by
  obtain _|n := n
  · omega
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [congrArg (fun z : ℝ => (1-p)*z) (one_more p n k),
    congrArg (fun z : ℝ => p*z) (same_successes p (by omega : k ≤ n))]

end

end Collatz.Conditioning
