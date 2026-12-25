module

public import Collatz.Sliding.Transfer

/-!
# Counting the tests and the target events
-/

@[expose] public section

namespace Collatz.Sliding

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks NearbyTotals

noncomputable section

variable {u e t t' K H m D N : ℕ} {k : ℤ} {x : Bits N} {p : ℝ}

def testing (p : ℝ) (K D : ℕ) (f : ℕ → Prop) :=
  ((starts p K D).filter fun s => f (s+smooth p K)).image (fun s => s+smooth p K)

lemma testing_card (p : ℝ) (K D : ℕ) (f : ℕ → Prop) :
    total p K D f = ((testing p K D f).card:ℝ) := by
  have hin : Function.Injective (fun s => s+smooth p K) := fun _ _ h => Nat.add_right_cancel h
  rw [testing,card_image_of_injective _ hin,total]
  exact sum_boole _ _

lemma testing_iff {f : ℕ → Prop} :
    m ∈ testing p K D f ↔ smooth p K ≤ m ∧ m+length K ≤ D ∧ f m := by
  rw [testing,mem_image]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨ht,hf⟩ := mem_filter.mp hs
    rw [starts_iff,size_eq] at ht
    exact ⟨by omega,by omega,hf⟩
  rintro ⟨hl,hr,hf⟩
  have he : m-smooth p K+smooth p K = m := by omega
  refine ⟨m-smooth p K,mem_filter.mpr ⟨?_,by rwa [he]⟩,he⟩
  rw [starts_iff,size_eq]
  omega

def events (K H u e : ℕ) (k : ℤ) (x : Bits N) :=
  (range H).filter (Rare K u e k x)

lemma events_iff : t ∈ events K H u e k x ↔ t < H ∧ Rare K u e k x t := by
  rw [events,mem_filter,mem_range]

lemma number_eq (K H u e : ℕ) (k : ℤ) (x : Bits N) :
    number K H u e k x = ((events K H u e k x).card:ℝ) := sum_boole _ _

end

end Collatz.Sliding
