module

public import Collatz.Moment.Recover

/-!
# A finite encoding for the two-sided moment
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier Subspace

noncomputable section

namespace Cuts

variable (G : Cuts) (h n : ℕ)

def extra := range (G.U * G.A n) ×ˢ Ico (0:ℤ) G.V

def label (k : ℕ) := (k % (G.U * G.A n), G.tag k h)

lemma extra_card : (G.extra n).card = G.U * G.A n * G.V := by
  rw [extra,card_product,card_range,Int.card_Ico,sub_zero,Int.toNat_natCast]

lemma label_mem (k : ℕ) : G.label h n k ∈ G.extra n := by
  have ha : 0 < G.A n := by exact_mod_cast G.a_pos n
  exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos G.pos ha)),G.tag_mem _ _⟩

variable {D E : Type*}

def key (d : ℕ → D) (e : ℕ → E) (k : ℕ) := (d k,e k,G.label h n k)

/-- Injectivity after recording both ends. The two record alphabets
can depend on the entire word. -/
theorem key_inj (hh : h ≤ n) (d : ℕ → D) (e : ℕ → E)
    (hd : ∀ k < G.A 0, ∀ l < G.A 0, d k = d l →
      ∀ j < h, G.forward k j = G.forward l j)
    (he : ∀ k < G.A 0, ∀ l < G.A 0, e k = e l →
      ∀ j, h ≤ j → j < n → G.backward k j = G.backward l j) :
    Set.InjOn (G.key h n d e) (range (G.A 0)) := by
  intro k hk l hl hv
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  simp only [key,label,Prod.mk.injEq] at hv
  exact G.recover hk' hl' hh (hd _ hk' _ hl' hv.1) (he _ hk' _ hl' hv.2.1)
    hv.2.2.2 hv.2.2.1

end Cuts

end

end Collatz.Moment
