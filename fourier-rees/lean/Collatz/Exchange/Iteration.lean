module

public import Collatz.Exchange.Envelope

/-!
# Successive averaging from the last segment
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

variable {n m r : ℕ} {p : ℝ} {f : Weights} {C : ℕ → Cut}

lemma Spaced.initial (h : Spaced n (r+1) C) : Spaced n r C :=
  ⟨fun i hi => h.1 i (by omega),fun i hi => h.2 i (by omega)⟩

lemma product_left (f : Weights) (s : ℕ) (w : Bits m) (x : Bits n)
    (hc : ∀ i < r, (C i).stop ≤ m) :
    productWeight f s C r (Fin.append w x) = productWeight f s C r w :=
  prod_congr rfl fun i hi => segmentWeight_left f s (hc i (mem_range.mp hi)) w x

theorem remove_last (hp : Bias p) (hf : ∀ c b w, 0 ≤ f c b w)
    (hc : Spaced n (r+1) C) (s : ℕ) :
    E p (fun w : Bits n => productWeight f s C (r+1) w) ≤
      E p (fun w : Bits n => productWeight f s C r w) * envelope p f s (C r) := by
  have hb := hc.1 r (Nat.lt_succ_self _)
  have h₁ : (C r).start ≤ n := (Nat.le_add_right _ _).trans hb
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h₁
  have h₂ : 2*(C r).pairs ≤ m := Nat.le_of_add_le_add_left hb
  have hx := hc.2 r (Nat.lt_succ_self _)
  have he (w : Bits ((C r).start + m)) :
      productWeight f s C (r+1) w = productWeight f s C r w * segmentWeight f s (C r) w :=
    prod_range_succ _ _
  rw [E_append,E_append (C r).start m p (fun w => productWeight f s C r w),
    mul_comm _ (envelope _ _ _ _),← E_mul]
  apply E_mono hp
  intro w
  simp only [he,product_left f s _ _ hx,E_const,E_mul]
  rw [mul_comm (envelope _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (segmentWeight_next p f s _ w h₂)
    (productWeight_nn hf _ _ _ _)

/-- The entering counts may be correlated with all previous factors.
The successive upper bounds are deterministic. -/
theorem iterate (hp : Bias p) (hf : ∀ c b w, 0 ≤ f c b w)
    (hc : Spaced n r C) (s : ℕ) :
    E p (fun w : Bits n => productWeight f s C r w) ≤
      ∏ i ∈ range r, envelope p f s (C i) := by
  induction r with
  | zero => simp [productWeight]
  | succ r ih =>
    rw [prod_range_succ]
    exact (remove_last hp hf hc s).trans
      (mul_le_mul_of_nonneg_right (ih hc.initial) (envelope_nn hp hf s _))

end

end Collatz.Exchange
