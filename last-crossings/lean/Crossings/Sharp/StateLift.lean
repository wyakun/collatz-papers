module
public import Crossings.Parameters.Complex
public import Crossings.Arithmetic.Transfer

/-! Lift a test with an empty parameter list, retaining both the original
term count and the unrestricted prime-power factor in each term. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Filter Arithmetic Parameters Crossings.Finite
open scoped Classical

variable {U : Ultrafilter ℕ} {P : Finset Pr} {d M : ℕ} {ι : Type*}

theorem pure_empty {x : Q U} (h : Pure ∅ x) : x = 1 := by
  obtain ⟨e,rfl⟩ := h
  rw [seq_prodRat, Finset.prod_empty]

theorem pure_product {α : Type*} (t : Finset α) (f : α → Q U)
    (hf : ∀ i ∈ t, Pure P (f i)) : Pure P (∏ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact pure_one _ _
  | @insert i t h ih =>
    rw [Finset.prod_insert h]
    exact (hf _ (Finset.mem_insert_self i t)).mul
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

/-- The nonzero value at a second argument protects against cancellation
of like terms, even if their original rational coefficients vary. -/
theorem bad_lift (s : Scale U) [Finite ι] {h : ℕ → ℝ} (hh : s.Rate h 0)
    {Y : ℕ → ι → ℂ} (hb : ∀ᶠ n in (U : Filter ℕ), Bad d M P ∅ (h n) (Y n)) :
    ∃ (c : Fin M → s.K) (z : Fin M → Q U) (v : Fin M → Fin d → Option ι) (Z : ι → A U),
      (∀ i, Pure P (z i)) ∧
      (∑ i, inc U ((c i).val.val * z i) *
        ∏ j, (v i j).elim 1 (fun t => up U (fun n => Y n t))) = 0 ∧
      (∑ i, inc U ((c i).val.val * z i) * ∏ j, (v i j).elim 1 Z) ≠ 0 := by
  obtain ⟨T,ht⟩ := select_eventually hb
  obtain ⟨Z,hz⟩ := select_eventually (ht.mono fun _ hn => hn.2.2)
  obtain ⟨v,hv⟩ := freeze (fun n => (T n).var) U
  let a (i : Fin M) := seq U (fun n => (T n).c i)
  have ha (i : Fin M) : a i ∈ s.small := by
    apply (s.mem_small _).mpr
    exact (s.rate_const 0).squeeze hh
      (ht.mono fun n hn => ⟨Arithmetic.ht_nonneg _,hn.1.1 i⟩)
  let c (i : Fin M) : s.K := ⟨⟨a i,s.small_le (ha i)⟩,ha i⟩
  let z (i : Fin M) := ∏ p : P, pwr U p.val (fun n => (T n).exp i p)
  have hp (i : Fin M) : Pure P (z i) :=
    pure_product _ _ (fun p _ => pure_pwr U p.property _)
  have hc (i : Fin M) : inc U ((c i).val.val * z i) = up U (fun n => (T n).sa i) := by
    unfold Test.sa
    rw [map_mul, up_mul, up_mul, up_prod, map_prod]
    have e : up U (fun n => ∏ j, (T n).par i j) = 1 := by
      apply up_eq (y := fun _ => 1) |>.mpr
      filter_upwards [ht] with n hn
      exact Finset.prod_eq_one fun j _ =>
        (hn.1.2 i j).resolve_right (Finset.notMem_empty _)
    rw [e,mul_one]
    refine congrArg₂ (· * ·) rfl <| Finset.prod_congr rfl fun p _ => ?_
    rw [pwr,inc_seq]
    apply seq_eq.mpr
    exact Eventually.of_forall fun n => by simp [powRat]
  have lift (X : ℕ → ι → ℂ) :
      (∑ i, inc U ((c i).val.val * z i) *
        ∏ j, (v i j).elim 1 (fun t => up U (fun n => X n t))) =
        up U (fun n => (T n).value (X n)) := by
    change _ = up U (fun n => ∑ i, (T n).sa i * ∏ j, ((T n).var i j).elim 1 (X n))
    rw [up_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc,up_mul,up_prod]
    refine congrArg₂ (· * ·) rfl <| Finset.prod_congr rfl fun j _ => ?_
    have e : up U (fun n => ((T n).var i j).elim 1 (X n)) =
        up U (fun n => (v i j).elim 1 (X n)) := by
      apply up_eq.mpr
      filter_upwards [hv] with n hn
      rw [hn]
    rw [e]
    cases v i j <;> rfl
  exact ⟨c,z,v,fun i => up U (fun n => Z n i),hp,
    (lift Y).trans (up_zero.mpr (ht.mono fun _ hn => hn.2.1)),
    by rw [lift Z]; exact up_ne.mpr hz⟩

end Crossings.Sharp
