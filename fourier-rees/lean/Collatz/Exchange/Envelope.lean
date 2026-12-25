module

public import Collatz.Exchange.Alerts

/-!
# Taking the worst entering count before multiplying segments
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

/-- A segment weight can depend on all earlier letters through the
remaining count. The frequency is fixed while we take this expectation. -/
abbrev Weights := (c : Cut) → ℕ → Bits (2*c.pairs) → ℝ

def segmentWeight (f : Weights) (s : ℕ) (c : Cut) {n : ℕ} (w : Bits n) :=
  f c (c.remaining s w) (c.part w)

def productWeight (f : Weights) (s : ℕ) (C : ℕ → Cut) (r : ℕ) {n : ℕ} (w : Bits n) :=
  ∏ i ∈ range r, segmentWeight f s (C i) w

def states (s : ℕ) := range (s+1)

lemma states_nonempty (s : ℕ) : (states s).Nonempty :=
  ⟨0,mem_range.mpr (Nat.succ_pos _)⟩

def envelope (p : ℝ) (f : Weights) (s : ℕ) (c : Cut) :=
  (states s).sup' (states_nonempty s) (fun b => E p (f c b))

variable {n m r s b : ℕ} {p : ℝ} {f : Weights} {C : ℕ → Cut} {c : Cut}

lemma envelope_attained (p : ℝ) (f : Weights) (s : ℕ) (c : Cut) :
    ∃ b ∈ states s, envelope p f s c = E p (f c b) :=
  exists_mem_eq_sup' (states_nonempty s) (fun b => E p (f c b))

lemma mean_le (p : ℝ) (f : Weights) (c : Cut) (hb : b ≤ s) :
    E p (f c b) ≤ envelope p f s c :=
  le_sup' (f := fun b => E p (f c b)) (mem_range.mpr (Nat.lt_succ_of_le hb))

lemma envelope_nn (hp : Bias p) (hf : ∀ c b w, 0 ≤ f c b w) (s : ℕ) (c : Cut) :
    0 ≤ envelope p f s c :=
  (Conditioning.E_nonneg hp (hf c 0)).trans (mean_le p f c (Nat.zero_le _))

lemma productWeight_nn (hf : ∀ c b w, 0 ≤ f c b w) (s : ℕ) (C : ℕ → Cut)
    (r : ℕ) (w : Bits n) : 0 ≤ productWeight f s C r w :=
  prod_nonneg fun _ _ => hf _ _ _

lemma segmentWeight_left (f : Weights) (s : ℕ) (hc : c.stop ≤ m) (w : Bits m) (x : Bits n) :
    segmentWeight f s c (Fin.append w x) = segmentWeight f s c w := by
  have ht : c.start ≤ m := (Nat.le_add_right _ _).trans hc
  rw [segmentWeight,Cut.part,Cut.remaining,ones_append_left w x ht,crop_left _ _ hc]
  rfl

lemma segmentWeight_next (p : ℝ) (f : Weights) (s : ℕ) (c : Cut) (w : Bits c.start)
    (hd : 2*c.pairs ≤ n) :
    E p (fun x : Bits n => segmentWeight f s c (Fin.append w x)) ≤ envelope p f s c := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [E_append]
  simp only [segmentWeight,Cut.part,Cut.remaining,ones_append_left _ _ le_rfl,
    crop_right _ _ (Nat.le_add_right (2*c.pairs) l),
    crop_left _ _ (show 0+2*c.pairs ≤ 2*c.pairs by omega),crop_self,E_const]
  exact mean_le p f c (Nat.sub_le _ _)

end

end Collatz.Exchange
