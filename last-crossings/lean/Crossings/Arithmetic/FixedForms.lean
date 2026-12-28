module
public import Crossings.Arithmetic.Primitive
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Change of basis for fixed rational forms. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External


variable {U : Ultrafilter ℕ}

theorem ev_choose {ι α : Type*} [Nonempty α] {F : Filter ι} {p : ι → α → Prop}
    (h : ∀ᶠ i in F, ∃ a, p i a) : ∃ a : ι → α, ∀ᶠ i in F, p i (a i) := by
  classical
  inhabit α
  refine ⟨fun i => if e : ∃ a, p i a then e.choose else default,?_⟩
  filter_upwards [h] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

theorem seq_rat (U : Ultrafilter ℕ) (x : ℚ) : seq U (fun _ => x) = (x : Q U) := by
  let f := (seqHom U ℚ).comp (Pi.constRingHom ℕ ℚ)
  have h := map_ratCast f x
  rw [Rat.cast_id] at h
  exact h

theorem rat_mem {F : Type*} [Field F] [CharZero F] (K : Subfield F) (x : ℚ) : (x:F) ∈ K := by
  rw [← map_ratCast K.subtype x]
  exact (x:K).property

theorem cost_lower_sum {I : Type*} [Fintype I] [Nonempty I]
    (S : Finset Place) (z : I → ℚ) (i : I) :
    -(∑ v ∈ S, lv v (z i)) ≤ cost S z := by
  obtain ⟨T,a,b,e⟩ := ((cost_eq S z).and
    ((product_formula (z i)).and (eventually_ge_atTop S))).exists
  have w := Finset.sum_sdiff e (f := fun v => lv v (z i))
  rw [← a,show -(∑ v ∈ S, lv v (z i)) = ∑ v ∈ T \ S, lv v (z i) by linarith]
  exact Finset.sum_le_sum fun _ _ => lv_top _ z i

namespace Scale
variable (s : Scale U) {d : ℕ}
open scoped BigOperators

def Z {I : Type*} (z : I → s.L) (n : ℕ) (i : I) : ℚ := s.realiz (z i) n

def form {I : Type*} [Fintype I] (z : I → s.L) (a : I → ℚ) : s.L :=
  ∑ i, a i • z i

theorem form_ne {I : Type*} [Fintype I] {z : I → s.L}
    (h : LinearIndependent ℚ z) {a : I → ℚ} (ha : a ≠ 0) : s.form z a ≠ 0 :=
  fun e => ha (funext (Fintype.linearIndependent_iff.mp h a e))

theorem seq_form (z : Fin d → s.L) (a : Fin d → ℚ) :
    seq U (fun n => qForm a (s.Z z n)) = (s.form z a).val := by
  rw [show (fun n => qForm a (s.Z z n)) =
      (fun n => ∑ i, a i * s.realiz (z i) n) from rfl,
    seq_sum Finset.univ (fun i n => a i * s.realiz (z i) n)]
  change (∑ i, seq U (fun _ => a i) * seq U (s.realiz (z i))) = _
  simp [seq_rat,form,Rat.smul_def]

theorem A_coord {I : Type*} [Fintype I] [Nonempty I]
    (S : Finset Place) (z : I → s.L) (i : I) :
    ∑ v ∈ S, s.w v (z i) ≤ s.A S z := by
  have a := (rate_sum S fun v _ => s.w_spec v (z i)).neg
  rw [Finset.sum_neg_distrib,neg_neg] at a
  exact a.le (s.A_spec S z) (Eventually.of_forall fun n => cost_lower_sum S (s.Z z n) i)

theorem fixed_one (S : Finset Place) (z : Fin 1 → s.L) (hz : LinearIndependent ℚ z)
    (L : Forms 1) (hl : ∀ v ∈ S, LinearIndependent ℚ (L v)) :
    ∑ v ∈ S, ∑ j, s.w v (s.form z (L v j)) ≤ (1:ℕ) * s.A S z := by
  simp only [Fin.sum_univ_one,Nat.cast_one,one_mul]
  apply le_trans _ (s.A_coord S z 0)
  apply Finset.sum_le_sum
  intro v hv
  have h : L v 0 0 ≠ 0 := by
    intro e
    exact (hl v hv).ne_zero 0 (funext fun j => by rw [Subsingleton.elim j 0]; exact e)
  have k : (L v 0 0:s.L) ≠ 0 := by exact_mod_cast h
  rw [form,Fin.sum_univ_one,Rat.smul_def,s.w_mul v k (hz.ne_zero 0),
    s.w_small v (rat_mem s.K (L v 0 0)),zero_add]

theorem exists_scaled [Nonempty (Fin d)] (z : Fin d → s.L) (hz : LinearIndependent ℚ z) :
    ∃ (c : ℕ → ℚ) (X : ℕ → Fin d → ℤ), ∀ᶠ n in (U : Filter ℕ),
      Primitive (s.Z z n) (c n) (X n) ∧ ∀ i, s.Z z n i ≠ 0 := by
  have ex : ∀ᶠ n in (U : Filter ℕ), ∃ p : ℚ × (Fin d → ℤ),
      Primitive (s.Z z n) p.1 p.2 ∧ ∀ i, s.Z z n i ≠ 0 := by
    filter_upwards [eventually_all.mpr fun i => s.realiz_nz (hz.ne_zero i)] with n hn
    obtain ⟨a,X,e⟩ := exists_primitive (z := s.Z z n) hn
    exact ⟨(a,X),e,hn⟩
  obtain ⟨p,hp⟩ := ev_choose ex
  exact ⟨fun n => (p n).1,fun n => (p n).2,hp⟩


theorem fixed_many [Nonempty (Fin d)] (input : Schlickewei) (hd : 2 ≤ d)
    (S : Finset Place) (hi : none ∈ S)
    (z : Fin d → s.L) (hz : LinearIndependent ℚ z)
    (L : Forms d) (hl : ∀ v ∈ S, LinearIndependent ℚ (L v)) :
    ∑ v ∈ S, ∑ j, s.w v (s.form z (L v j)) ≤ d * s.A S z := by
  obtain ⟨c,X,good⟩ := s.exists_scaled z hz
  let W := ∑ v ∈ S, ∑ j, s.w v (s.form z (L v j))
  by_contra! h
  let ε := (W - d * s.A S z) / 2
  have hp : 0 < ε := by unfold ε W; linarith
  let C := 2 * ∑ i, s.h (z i) + 1
  have hc : 0 < C := by
    have g : 0 ≤ ∑ i, s.h (z i) := Finset.sum_nonneg fun _ _ => s.h_nonneg _
    unfold C
    linarith
  refine no_exponential_saving input hd U S hi L hl X ?_ s.H hp hc ?_ ?front
  case front =>
    have w := rate_sum S fun v _ => rate_sum Finset.univ fun j _ =>
      s.w_spec' v (x := s.form z (L v j)) (s.seq_form z (L v j))
    simp only [Finset.sum_neg_distrib] at w
    have e := ((s.A_spec S z).mul d).add w
    have strict : (d:ℝ) * s.A S z + -W < -ε := by unfold ε W; linarith
    have nz : ∀ᶠ n in (U : Filter ℕ), ∀ v ∈ S, ∀ j, qForm (L v j) (s.Z z n) ≠ 0 := by
      apply (eventually_all_finset _).mpr
      intro v hv
      apply eventually_all.mpr
      intro j
      apply seq_nz.mp
      rw [s.seq_form]
      exact fun f => s.form_ne hz ((hl v hv).ne_zero j) (Subtype.ext f)
    filter_upwards [good,e.upper strict,nz] with n gn en nn
    rw [gn.1.formula S hi L gn.2 nn]
    exact exp_le_exp.mpr en.le
  · intro a ha he
    apply s.form_ne hz ha
    apply Subtype.ext
    rw [← s.seq_form]
    apply seq_zero.mpr
    filter_upwards [good,he] with n hn en
    rw [hn.1.ev] at en
    exact (mul_eq_zero.mp en).resolve_left hn.1.nz
  · have g := (rate_sum Finset.univ fun i _ => s.h_spec (z i)).mul 2
    have hC : 2 * ∑ i, s.h (z i) < C := lt_add_one _
    filter_upwards [good,s.pos,g.upper hC] with n hn pn gn
    obtain ⟨p,l⟩ := hn.1.norm_bound hn.2
    exact ⟨pn,p,l.trans gn.le⟩

theorem fixed [Nonempty (Fin d)] (input : Schlickewei)
    (S : Finset Place) (hi : none ∈ S)
    (z : Fin d → s.L) (hz : LinearIndependent ℚ z)
    (L : Forms d) (hl : ∀ v ∈ S, LinearIndependent ℚ (L v)) :
    ∑ v ∈ S, ∑ j, s.w v (s.form z (L v j)) ≤ d * s.A S z := by
  have pos := Fintype.card_pos (α := Fin d)
  rw [Fintype.card_fin] at pos
  by_cases h : 2 ≤ d
  · exact s.fixed_many input h S hi z hz L hl
  · obtain rfl : d = 1 := by omega
    exact s.fixed_one S z hz L hl

end Scale
end Crossings.Arithmetic
