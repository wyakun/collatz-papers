module

public import Collatz.IntegerWindow.Arbitrary

/-!
# Counting with fixed words on both sides

The input word costs its number of ones in ternary precision.
The output word costs its whole length in binary precision. We prove
the reduction once for an arbitrary predicate at the start of the block.
-/

@[expose] public section

namespace Collatz.IntegerWindow

open Function Filter Topology Finset Rees Matching GapLaw Precision Classical

noncomputable section

variable {D t : ℕ} {ε A : ℝ}

def placed (Q : ℕ → Prop) (ω : Bits D) (τ : Bits t) (s S h p a b : ℕ) (X L : ℝ) : Finset ℕ :=
  (range (⌊X+L⌋₊+1)).filter fun x =>
    X ≤ x ∧ (x:ℝ) < X+L ∧ bits x D = ω ∧
    Q (T^[D] x) ∧ oddCount (T^[D] x) S = s ∧
    bits (T^[D+S] x) t = τ ∧ x ≡ a [MOD M h] ∧ T^[D+S+t] x ≡ b [MOD N p]

def framed (ω : Bits D) (τ : Bits t) := placed (fun y => y%2 = 1) ω τ

def freeFramed (ω : Bits D) (τ : Bits t) := placed (fun _ => True) ω τ

theorem placed_count (Q : ℕ → Prop) (ω : Bits D) (τ : Bits t) (s S h p a b : ℕ)
    (X L : ℝ) (hx : 0 ≤ X) :
    ∃ (a' b' : ℕ) (Y : ℝ), 0 ≤ Y ∧
      (placed Q ω τ s S h p a b X L).card =
        ((unrestricted s S (ones ω D+h) (t+p) a' b' Y (M (ones ω D)*L / N D)).filter Q).card := by
  let l := (M (ones ω D):ℝ)*L / N D
  obtain ⟨a',Y,hY,hpre,hsur⟩ := prefix_map ω h a X L hx
  obtain ⟨b',hpost⟩ := suffix τ p b
  let B := (unrestricted s S (ones ω D+h) (t+p) a' b' Y l).filter Q
  have eq (x : ℕ) : x ∈ placed Q ω τ s S h p a b X L ↔ bits x D = ω ∧ T^[D] x ∈ B := by
    rw [placed,mem_filter,mem_range,show D+S+t=t+(S+D) by omega,iterate_add_apply T t (S+D),
      show D+S=S+D by omega,iterate_add_apply T S D]
    unfold B
    rw [mem_filter,mem_unrestricted,← hpost]
    constructor
    · rintro ⟨_,h₁,h₂,hw,ho,hc,hτ,ha,hb⟩
      obtain ⟨⟨h₃,h₄⟩,h₅⟩ := (hpre x hw).mp ⟨⟨h₁,h₂⟩,ha⟩
      exact ⟨hw,⟨h₃,h₄,hc,h₅,hτ,hb⟩,ho⟩
    rintro ⟨hw,⟨h₁,h₂,hc,ha,hτ,hb⟩,ho⟩
    obtain ⟨⟨h₃,h₄⟩,h₅⟩ := (hpre x hw).mpr ⟨⟨h₁,h₂⟩,ha⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor h₄.le),h₃,h₄,hw,ho,hc,hτ,h₅,hb⟩
  refine ⟨a',b',Y,hY,card_bij (fun x _ => T^[D] x) (fun x h => ((eq x).mp h).2)
    (fun x hx y hy h => same_input ((eq x).mp hx).1 ((eq y).mp hy).1 h) ?_⟩
  intro y hy
  obtain ⟨x,hw,he⟩ := hsur y (mem_unrestricted.mp (mem_filter.mp hy).1).2.2.2.1
  exact ⟨x,(eq x).mpr ⟨hw,he.symm ▸ hy⟩,he⟩

theorem frame_count (ω : Bits D) (τ : Bits t) (s S h p a b : ℕ)
    (X L : ℝ) (hx : 0 ≤ X) :
    ∃ (a' b' : ℕ) (Y : ℝ), 0 ≤ Y ∧
      (framed ω τ s S h p a b X L).card =
        (starts s S (ones ω D+h) (t+p) a' b' Y (M (ones ω D)*L / N D)).card := by
  obtain ⟨a',b',Y,hY,eq⟩ := placed_count (fun y => y%2 = 1) ω τ s S h p a b X L hx
  refine ⟨a',b',Y,hY,eq.trans ?_⟩
  congr 1
  ext x
  have hfilter (Q : ℕ → Prop) (E : Finset ℕ) : x ∈ E.filter Q ↔ x ∈ E ∧ Q x := mem_filter
  rw [hfilter,mem_unrestricted,mem_starts]
  tauto

theorem free_frame_count (ω : Bits D) (τ : Bits t) (s S h p a b : ℕ)
    (X L : ℝ) (hx : 0 ≤ X) :
    ∃ (a' b' : ℕ) (Y : ℝ), 0 ≤ Y ∧
      (freeFramed ω τ s S h p a b X L).card =
        (unrestricted s S (ones ω D+h) (t+p) a' b' Y (M (ones ω D)*L / N D)).card := by
  obtain ⟨a',b',Y,hY,eq⟩ := placed_count (fun _ => True) ω τ s S h p a b X L hx
  exact ⟨a',b',Y,hY,by simpa only [freeFramed,Finset.filter_true] using eq⟩

def framedExpected (D t s S h p : ℕ) (L : ℝ) :=
  expected s S h p L / N (D+t)

lemma scale_frame (D t j S h p : ℕ) (L c : ℝ) :
    c * (M j*L/N D / N S) / K (j+h) (t+p) =
      c * (L/N S) / K h p / N (D+t) := by
  rw [K,K,M_add,N_add,N_add]
  simp only [Nat.cast_mul]
  have hj := M_real j
  have hD := N_real D
  have hS := N_real S
  have ht := N_real t
  have hh := M_real h
  have hp := N_real p
  field_simp

lemma expected_eq (D t j s S h p : ℕ) (L : ℝ) :
    expected s S (j+h) (t+p) (M j*L/N D) = framedExpected D t s S h p L :=
  scale_frame D t j S h p L _

theorem fixed_words (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ S : ℕ, (1+ε)*s ≤ S →
        ∀ (D t : ℕ) (ω : Bits D) (τ : Bits t) (h p : ℕ) (X L : ℝ), 0 ≤ X → 0 < L →
          FitsInterval v s S (ones ω D+h) (t+p) (M (ones ω D)*L/N D) → ∀ a b : ℕ,
          |((framed ω τ s S h p a b X L).card:ℝ) - framedExpected D t s S h p L| ≤
            C * loss A s * framedExpected D t s S h p L := by
  obtain ⟨v,C,hv,hC,h⟩ := translated lines logs he ha
  refine ⟨v,C,hv,hC,?_⟩
  filter_upwards [h] with s hs
  intro S hS D t ω τ h p X L hx hl hf a b
  obtain ⟨a',b',Y,hY,eq⟩ := frame_count ω τ s S h p a b X L hx
  have hp : 0 < M (ones ω D) := M_pos _
  have hi : 0 < N D := N_pos _
  have hr := hs S hS _ _ Y _ hY (by positivity) hf a' b'
  rw [expected_eq] at hr
  rw [eq]
  exact hr

def freeFramedExpected (D t s S h p : ℕ) (L : ℝ) :=
  fullExpected s S h p L / N (D+t)

lemma free_expected_eq (D t j s S h p : ℕ) (L : ℝ) :
    fullExpected s S (j+h) (t+p) (M j*L/N D) = freeFramedExpected D t s S h p L :=
  scale_frame D t j S h p L _

theorem free_fixed_words (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ S : ℕ, (1+ε)*s ≤ S →
        ∀ (D t : ℕ) (ω : Bits D) (τ : Bits t) (h p : ℕ) (X L : ℝ), 0 ≤ X → 0 < L →
          FitsInterval v s S (ones ω D+h) (t+p) (M (ones ω D)*L/N D) → ∀ a b : ℕ,
          |((freeFramed ω τ s S h p a b X L).card:ℝ) - freeFramedExpected D t s S h p L| ≤
            C * loss A s * freeFramedExpected D t s S h p L := by
  obtain ⟨v,C,hv,hC,h⟩ := all_starts lines logs he ha
  refine ⟨v,C,hv,hC,?_⟩
  filter_upwards [h] with s hs
  intro S hS D t ω τ h p X L hx hl hf a b
  obtain ⟨a',b',Y,hY,eq⟩ := free_frame_count ω τ s S h p a b X L hx
  have hp : 0 < M (ones ω D) := M_pos _
  have hi : 0 < N D := N_pos _
  have hr := hs S hS _ _ Y _ hY (by positivity) hf a' b'
  rw [free_expected_eq] at hr
  rw [eq]
  exact hr

end

end Collatz.IntegerWindow
