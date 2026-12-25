module

public import Collatz.BinaryExit.Close

/-!
# The first indivisible power is deterministic
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {n u e t i H : ℕ} {k X : ℤ}

def Break (a : ℤ) (t : ℕ) := (4:ℤ)^t ∣ a ∧ ¬ (4:ℤ)^(t+1) ∣ a

lemma Break.unique {a : ℤ} {s : ℕ} (h : Break a t) (h' : Break a s) : t = s := by
  rcases lt_trichotomy t s with ht|ht|ht
  · exact (h.2 (dvd_trans (pow_dvd_pow 4 ht) h'.1)).elim
  · exact ht
  exact (h'.2 (dvd_trans (pow_dvd_pow 4 ht) h.1)).elim

lemma Break.factor {a : ℤ} (h : Break a t) : ∃ X : ℤ, a = 4^t*X ∧ ¬4 ∣ X := by
  obtain ⟨X,hx⟩ := h.1
  refine ⟨X,hx,fun hd => h.2 ?_⟩
  rw [hx,pow_succ]
  exact mul_dvd_mul_left _ hd

lemma at_cut (x : Bits n) (hn : 6*H ≤ n)
    (hc : cut (grid u e x) k H < 2*H)
    (hl : ¬(4:ℤ)^cut (grid u e x) k H ∣ numerator (3^u) (2^e) k) :
    ∃ t, cut (grid u e x) k H = t+1 ∧ Break (numerator (3^u) (2^e) k) t ∧
      ∀ j ≤ t, Visible (grid u e x) k j := by
  have hv (j : ℕ) (hj : j < cut (grid u e x) k H) :=
    before ((Exchange.short x u e (D:=2*H) (by omega)).valid
      (by norm_num [Precision.δ]) k) (fun j _ => gain x u e j) le_rfl hj hc
  cases he : cut (grid u e x) k H with
  | zero => simp [he] at hl
  | succ t =>
    rw [he] at hl
    have h := (hv t (by omega)).1
    rw [origin] at h
    exact ⟨t,rfl,⟨⟨_,h⟩,hl⟩,fun j hj => hv j (by omega)⟩

end

end Collatz.BinaryExit
