module

public import Collatz.Matching.Fibres

/-!
# The conditional product on each set of orientations

The observation consists exactly of all unpaired letters and the number
of ones in each prescribed pair. Turning the mixed pairs acts transitively
on the words with a fixed observation.
-/

@[expose] public section

namespace Collatz.Matching.Fibres

open Finset Fourier Rees Classical
open scoped Real

noncomputable section

def digit (W : Word) (i : ℕ) := if i ∈ W then 1 else 0

def covers (J : Finset ℕ) (i : ℕ) := ∃ j ∈ J, i = j ∨ i = j+1

def weight (W : Word) (j : ℕ) := digit W j + digit W (j+1)

def observed (J : Finset ℕ) (W : Word) : (ℕ → ℕ) × (ℕ → ℕ) :=
  (fun j => if j ∈ J then weight W j else 0,
   fun i => if covers J i then 0 else digit W i)

variable {s d j k : ℕ} {J : Finset ℕ} {W V : Word}

lemma turn_weight (h : Apart j k) : weight (turn j W) k = weight W k := by
  have hu := unchanged (W := W) h
  simp only [weight,digit,hu.1,hu.2]

lemma observed_stable (hm : DisjointPairs d J) : Stable J (observed J) := by
  intro j hj W
  apply Prod.ext
  · funext k
    by_cases hk : k ∈ J
    · simp only [observed,ite_eq_left hk]
      by_cases he : j = k
      · subst k
        simp only [weight,digit,turn_left,turn_right,add_comm]
      exact turn_weight (hm.2 _ hj _ hk he)
    simp only [observed,ite_eq_right hk]
  · funext i
    by_cases hi : covers J i
    · simp only [observed,ite_eq_left hi]
    have h₁ : i ≠ j := fun h => hi ⟨j,hj,Or.inl h⟩
    have h₂ : i ≠ j+1 := fun h => hi ⟨j,hj,Or.inr h⟩
    simp only [observed,ite_eq_right hi,digit,turn_other h₁ h₂]

lemma pair_choice (h : weight W j = weight V j) :
    (digit W j = digit V j ∧ digit W (j+1) = digit V (j+1)) ∨
    (digit (turn j W) j = digit V j ∧ digit (turn j W) (j+1) = digit V (j+1)) := by
  simp only [weight,digit,turn_left,turn_right] at *
  split_ifs at * <;> omega

/-- Invariance on every legal turn implies constancy on each observed fibre. -/
theorem agree {β : Type*} {f : Word → β} (hm : DisjointPairs d J)
    (hf : ∀ j ∈ J, ∀ W ∈ words s d, f (turn j W) = f W)
    (hw : W ∈ words s d)
    (ha : ∀ j ∈ J, weight W j = weight V j)
    (hb : ∀ i, ¬ covers J i → digit W i = digit V i) :
    f W = f V := by
  induction J using Finset.induction_on generalizing W with
  | empty =>
    have eq : W = V := by
      ext i
      have hi := hb i (by simp [covers])
      by_cases hi₁ : i ∈ W <;> by_cases hi₂ : i ∈ V <;> simp [digit,hi₁,hi₂] at hi ⊢
    rw [eq]
  | @insert j K hj ih =>
    have hj' : j ∈ insert j K := mem_insert_self j K
    have sub : K ⊆ insert j K := subset_insert _ _
    have hK : DisjointPairs d K :=
      ⟨fun i hi => hm.1 i (sub hi),fun i hi l hl => hm.2 i (sub hi) l (sub hl)⟩
    have step (U : Word) (hu : U ∈ words s d)
        (hc : digit U j = digit V j ∧ digit U (j+1) = digit V (j+1))
        (hU : ∀ i, i ≠ j → i ≠ j+1 → digit U i = digit W i)
        (hwt : ∀ k ∈ K, weight U k = weight W k) : f U = f V := by
      apply ih hK (fun k hk => hf k (sub hk)) hu
        (fun k hk => (hwt k hk).trans (ha k (sub hk)))
      intro i hi
      by_cases h₁ : i = j
      · exact h₁ ▸ hc.1
      by_cases h₂ : i = j+1
      · exact h₂ ▸ hc.2
      rw [hU i h₁ h₂]
      apply hb i
      rintro ⟨l,hl,hl'⟩
      rcases mem_insert.mp hl with rfl|h
      · exact hl'.elim h₁ h₂
      exact hi ⟨l,h,hl'⟩
    rcases pair_choice (ha j hj') with h|h
    · exact step W hw h (fun _ _ _ => rfl) (fun _ _ => rfl)
    rw [← hf j hj' W hw]
    exact step (turn j W) (kept (hm.1 _ hj') hw) h
      (fun _ h₁ h₂ => by simp only [digit,turn_other h₁ h₂])
      (fun k hk => turn_weight (hm.2 _ hj' _ (sub hk) (by rintro rfl; contradiction)))

lemma on_cell {β : Type*} {f : Word → β} (hm : DisjointPairs d J)
    (hf : ∀ j ∈ J, ∀ W ∈ words s d, f (turn j W) = f W)
    {t : Cell s d (observed J)}
    (hw : W ∈ (law (observed J) t).labels) (hv : V ∈ (law (observed J) t).labels) :
    f W = f V := by
  have he : observed J W = observed J V :=
    (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm
  apply agree hm hf (mem hw)
  · intro j hj
    simpa only [observed,ite_eq_left hj] using congrFun (congrArg Prod.fst he) j
  intro i hi
  simpa only [observed,ite_eq_right hi] using congrFun (congrArg Prod.snd he) i

def averaged (x : Word → ℝ) (J : Finset ℕ) (W : Word) :=
  Fourier.phase (x W) * Sample.multiplier x turn J W

/-- Invariance of each exchange factor under every other legal turn.
This formulation applies also when no explicit phase formula is known. -/
def Invariant (s d : ℕ) (J : Finset ℕ) (x : Word → ℝ) :=
  ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ∀ W ∈ words s d,
    half (x (turn k (turn j W)) - x (turn j W)) = half (x (turn k W) - x W)

theorem of_formula {x : Word → ℝ} {f : ℕ → ℕ → ℝ}
    (e : Formula s d x f) (hm : DisjointPairs d J) : Invariant s d J x :=
  fun _ hj _ hk ne _ hw => e.independent hw (hm.1 _ hj) (hm.1 _ hk) (hm.2 _ hj _ hk ne)

lemma averaged_turn {x : Word → ℝ}
    (e : Invariant s d J x)
    (hj : j ∈ J) (hw : W ∈ words s d) :
    averaged x J (turn j W) = averaged x J W := by
  have step (V : Word) : averaged x J V =
      (Fourier.phase (x V) + Fourier.phase (x (turn j V))) / 2 *
        ∏ k ∈ J.erase j, half (x (turn k V) - x V) := by
    unfold averaged Sample.multiplier
    rw [← mul_prod_erase J _ hj,← mul_assoc,half_apply]
  rw [step,step W,turn_turn,add_comm (Fourier.phase (x W))]
  congr 1
  apply prod_congr rfl
  intro k hk
  obtain ⟨hne,hk⟩ := mem_erase.mp hk
  exact e j hj k hk (Ne.symm hne) W hw

theorem conditional_value {x : Word → ℝ}
    (e : Invariant s d J x) (hm : DisjointPairs d J)
    {t : Cell s d (observed J)} (hw : W ∈ (law (observed J) t).labels) :
    (law (observed J) t).coefficient x = averaged x J W := by
  let P := law (observed J) t
  rw [← P.orbit_average x turn J (fun _ hj => symmetric hm (observed_stable hm) t hj)
    (fun j hj k hk hne _ hv => e j hj k hk hne _ (mem hv))]
  calc
    _ = ∑ V ∈ P.labels, (P.w V:ℂ) * averaged x J W := by
      apply sum_congr rfl
      intro V hv
      have he : averaged x J V = averaged x J W :=
        on_cell hm (fun _ hj _ h => averaged_turn e hj h) hv hw
      rw [mul_assoc,← he]
      rfl
    _ = _ := by rw [← sum_mul,← Complex.ofReal_sum,P.mass,Complex.ofReal_one,one_mul]

theorem cosine_product {x : Word → ℝ}
    (e : Invariant s d J x) (hm : DisjointPairs d J)
    {t : Cell s d (observed J)} (hw : W ∈ (law (observed J) t).labels) :
    ‖(law (observed J) t).coefficient x‖ =
      ∏ j ∈ J, |Real.cos (π * (x (turn j W) - x W))| := by
  rw [conditional_value e hm hw,averaged,norm_mul,phase_norm,one_mul,
    Sample.multiplier,norm_prod]
  exact prod_congr rfl fun _ _ => half_norm _

theorem conditional_bound {α : Type*} [DecidableEq α] {g : Word → α}
    {x : Word → ℝ} {δ : ℝ} (hm : DisjointPairs d J) (hg : Stable J g)
    (e : Invariant s d J x) (hd : 0 < δ) (hu : δ < 1/2)
    (ok : Word → ℕ → Prop)
    (hok : ∀ W ∈ words s d, ∀ j ∈ J, ok W j → ∀ k : ℤ, δ < |x (turn j W)-x W-k|)
    (t : Cell s d g) :
    ‖(law g t).coefficient x‖ ≤
      (law g t).mean (fun W => Real.exp (-rate δ * hits J (ok W))) :=
  (law g t).cancel x turn J ok hd hu
    (fun _ hj => symmetric hm hg t hj)
    (fun _ hj _ hk ne _ hw => e _ hj _ hk ne _ (mem hw))
    (fun _ hw => hok _ (mem hw))

end

end Collatz.Matching.Fibres
