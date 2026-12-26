module

public import Collatz.Exchange.FreeStages
public import Collatz.Exchange.FibreBounds
public import Collatz.IntegerWindow.Lifts

/-!
# Finite reductions for selections in B2

The ordered estimate concerns an invariant comparison event. The cost of
replacing the actual event remains visible, both on the cell and globally.
The integer count allows an arbitrary predicate on the original word.
Neither reduction assumes that a record event is invariant.
-/

@[expose] public section

namespace Collatz.B2

open Finset Classical Fourier Fourier.Ordered Matching Matching.Fibres Rees
open Exchange Exchange.FreeWord

noncomputable section

/-- A signed exterior shift may depend on the earlier words. This covers
a translated half-open arc without splitting off a tiny piece at zero. -/
def arcStage {α : Type} [DecidableEq α] {s d h p : ℕ} {v q w : ℝ}
    {g : Word → α} {e : Cell (s+1) (d+1) g → ℝ}
    (ht : s ≤ d) (shift : List Word → ℝ)
    (he : ∀ t, 0 ≤ e t) (hw : ∀ t, Controls (law g t) d s h p q v (e t))
    (hl : 1 / GapLaw.radius v d ≤ w) (hu : w ≤ 1) : Stage Word where
  Obs := Cell (s+1) (d+1) g
  outer := Successive.cells (Nat.succ_pos s) (Nat.succ_le_succ ht) g
  inner := law g
  err := e
  nn := he
  width := w
  pos := (one_div_pos.mpr (GapLaw.radius_pos v d)).trans_le hl
  test := fun hist W =>
    0 ≤ Sample.rotate ((localWord d W).X s h p) (shift hist) ∧
    Sample.rotate ((localWord d W).X s h p) (shift hist) < w
  control := by
    intro t hist
    have hx := hw t (fun W => (localWord d W).X s h p) (by
      intro W _
      rw [sub_self, abs_zero]
      positivity)
    apply hx.2 0 w (shift hist) le_rfl hl (by simpa using hu)
    · intro W _ ha hb
      exact ⟨ha.le, by simpa using hb⟩
    · intro W _ hW
      exact ⟨hW.1, by simpa using hW.2.le⟩

variable {ι : Type} (P : Sample ι)

/-- The cost of changing the selection on a fixed test. -/
theorem changeOn (F G E : ι → Prop) :
    |P.prob (fun x => F x ∧ E x) - P.prob (fun x => G x ∧ E x)| ≤
      P.prob (fun x => (¬ (F x ↔ G x)) ∧ E x) := by
  unfold Sample.prob
  apply mean_bound
  intro x
  by_cases hf : F x <;> by_cases hg : G x <;> by_cases he : E x <;>
    simp [hf,hg,he]

/-- A finite transfer bound. Identifying G with the trace event and
bounding the two symmetric differences are separate tasks. -/
theorem transfer {X : Type} (bs : List (Stage X)) (hist : List X)
    (F G E : ι → Prop) (f : Trace bs → ℝ) (hf : ∀ t, |f t| ≤ 1)
    (hG : P.prob G = avg bs f)
    (hGE : P.prob (fun x => G x ∧ E x) = run bs f hist)
    {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) (hm : ∀ b ∈ bs, b.outer.mean b.err ≤ δ) :
    |P.prob (fun x => F x ∧ E x) - volume bs * P.prob F| ≤
      P.prob (fun x => (¬ (F x ↔ G x)) ∧ E x) +
      volume bs * (((2:ℝ)^bs.length - 1) * δ + P.prob (fun x => ¬ (F x ↔ G x))) := by
  have ha := changeOn P F G E
  have hb : |P.prob F - P.prob G| ≤ P.prob (fun x => ¬ (F x ↔ G x)) := by
    simpa only [and_true] using changeOn P F G (fun _ => True)
  have hc := Ordered.uniform bs f hf hist hd hu hm
  rw [← hGE, ← hG] at hc
  have hw := mul_le_mul_of_nonneg_left hb (volume_pos bs).le
  rw [← abs_of_pos (volume_pos bs), ← abs_mul, abs_of_pos (volume_pos bs)] at hw
  rw [abs_le] at ha hc hw ⊢
  constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2,hw.1,hw.2]

open IntegerWindow

/-- Filter the translated-interval bijection by *any* predicate on the
dates. An odd output is imposed by choosing p ≥ 1 and b odd. -/
theorem selectedCount {s S : ℕ} (hs : 0 < s) (ht : s ≤ S)
    (h p a b : ℕ) (X L : ℝ) (F : Word → Prop) :
    ((starts s S h p a b X L).filter fun x => F (dates S x)).card =
      ∑ j ∈ tiles (X/N S) ((X+L)/N S), ((choices s S h p a b X L j).filter F).card := by
  symm
  rw [← card_sigma]
  refine card_bij (fun z _ => lift s S z.1 z.2) ?_ ?_ ?_
  · rintro ⟨j,W⟩ hz
    obtain ⟨_,hw⟩ := mem_sigma.mp hz
    obtain ⟨hw,hF⟩ := mem_filter.mp hw
    obtain ⟨hw,hc⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(choice_iff hs hw).mpr hc, by rw [(lift_data hw j).1]; exact hF⟩
  · rintro ⟨j,W⟩ hj ⟨i,V⟩ hi he
    have hw := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hj).2).1).1
    have hv := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hi).2).1).1
    change lift s S j W = lift s S i V at he
    obtain ⟨h₁,h₂,_⟩ := lift_data hw j
    obtain ⟨h₃,h₄,_⟩ := lift_data hv i
    have e : j = i := h₂.symm.trans ((congrArg (fun t => t/N S) he).trans h₄)
    have e' : W = V := h₁.symm.trans ((congrArg (dates S) he).trans h₃)
    rw [e,e']
  intro x hx
  obtain ⟨hx,hF⟩ := mem_filter.mp hx
  have hw := available_word (hs.trans_le ht) hx
  obtain ⟨j,he⟩ := (identify hw).mp rfl
  let W := dates S x
  have ha := mem_starts.mp hx
  have hb := (lifted_interval (j := j) (X := X) (L := L) hw).mp
    (show X ≤ lift s S j W ∧ (lift s S j W:ℝ) < X+L from
      he ▸ (show X ≤ x ∧ (x:ℝ) < X+L from ⟨ha.1,ha.2.1⟩))
  obtain ⟨hr,hr'⟩ := Side.left.within (schedule S W) s
  refine ⟨⟨j,W⟩,mem_sigma.mpr ⟨mem_tiles hb.1 hb.2 hr hr',
    mem_filter.mpr ⟨mem_filter.mpr ⟨hw,(choice_iff hs hw).mp ?_⟩,hF⟩⟩,he.symm⟩
  exact he ▸ hx

end

end Collatz.B2
