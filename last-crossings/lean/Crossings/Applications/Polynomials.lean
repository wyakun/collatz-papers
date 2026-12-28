module
public import Crossings.Parameters.Lists
public import Crossings.Orbit.Absorption
public import Crossings.Orbit.Packing
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! Bounded-degree polynomials, separated times and specialization in §5.1. -/
@[expose] public section
noncomputable section
namespace Crossings.Specified
open Filter Set Arithmetic External Geometry Real

open scoped Topology
variable {U : Ultrafilter ℕ}

variable {k d M m : ℕ} {P : Finset Pr} {δ ρ ε : ℝ}


abbrev Exp (k : ℕ) := Fin k →₀ ℕ
abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℚ

def mono {R : Type*} [CommSemiring R] (x : Fin k → R) (a : Exp k) :=
  a.prod (fun i e => x i ^ e)

def weight (v : Fin k → ℝ) (a : Exp k) :=
  a.sum (fun i e => (e:ℝ) * v i)

def atDates (x : ℕ) (j : Fin k → ℕ) (i : Fin k) : ℚ := step^[j i] x

def Separated (δ : ℝ) (N : ℕ) (j : Fin k → ℕ) (s : Finset (Exp k)) : Prop :=
  ∀ a ∈ s, a ≠ 0 → ∀ b ∈ s, b ≠ 0 → a ≠ b →
    δ * N ≤ |weight (fun i => j i) a - weight (fun i => j i) b|

def Nonconstant (p : Poly k) := ∃ a ∈ p.support, a ≠ 0

def Low (h : ℝ) (p : Poly k) := ∀ a ∈ p.support, ratHeight (p.coeff a) ≤ h

def Near (m : ℕ) (ρ : ℝ) (x N : ℕ) :=
  |(x:ℝ) - (m:ℝ)^N| ≤ (m:ℝ)^((1-ρ)*(N:ℝ))

def Interior (m : ℕ) (δ : ℝ) (N : ℕ) (j : Fin k → ℕ) :=
  ∀ i, δ * N ≤ (j i:ℝ) ∧ (j i:ℝ) ≤ (log m / log 2 - δ) * N

def Target (d M : ℕ) (P : Finset Pr) (h : ℝ) (b : ℤ) :=
  Finite.Bad d M P ∅ h ![(b:ℂ)]

theorem fixed_support {p : ℕ → Poly k}
    (hd : ∀ᶠ n in (U : Filter ℕ), (p n).totalDegree ≤ d) :
    ∃ s, ∀ᶠ n in (U : Filter ℕ), (p n).support = s := by
  classical
  let box := Finset.univ.image (fun b : Fin k → Fin (d+1) =>
    (Finsupp.equivFunOnFinite.symm (fun i => (b i).val) : Exp k))
  have h : ∀ᶠ n in (U : Filter ℕ), ∃ s : ↥(box.powerset), (p n).support = s.val := by
    filter_upwards [hd] with n hn
    refine ⟨⟨(p n).support,Finset.mem_powerset.mpr ?_⟩,rfl⟩
    intro a ha
    have l i := (MvPolynomial.le_degreeOf_of_mem_support i ha).trans
      ((MvPolynomial.degreeOf_le_totalDegree (p n) i).trans hn)
    refine Finset.mem_image.mpr ⟨fun i => ⟨a i,Nat.lt_succ_of_le (l i)⟩,Finset.mem_univ _,?_⟩
    ext i
    simp
  obtain ⟨s,h⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨_,h⟩

theorem fixed_term {s : Finset (Exp k)} {a : ℕ → Exp k}
    (ha : ∀ᶠ n in (U : Filter ℕ), a n ∈ s) :
    ∃ t ∈ s, ∀ᶠ n in (U : Filter ℕ), a n = t := by
  have h : ∀ᶠ n in (U : Filter ℕ), ∃ i : ↥s, a n = i.val :=
    ha.mono fun n hn => ⟨⟨_,hn⟩,rfl⟩
  obtain ⟨i,e⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨_,i.property,e⟩

variable {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)

theorem specialize_mono (j : ℕ → Fin k → ℕ)
    (hj : ∀ i, Window.Within U J (fun n => j n i)) (a : Exp k) :
    seq U (fun n => mono (atDates (x n) (j n)) a) =
      (mono (fun i => W.N (fun n => j n i)) a).val := by
  unfold mono Finsupp.prod
  rw [seq_prod]
  change _ = W.scale.L.subtype (∏ i ∈ a.support, W.N (fun n => j n i) ^ a i)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]
  change _ = (W.N _).val ^ a i
  rw [← W.N_val (hj i)]
  exact (map_pow (Germ.coeRingHom (U : Filter ℕ)) (fun n => atDates (x n) (j n) i) (a i))

theorem specialize_poly {p : ℕ → Poly k} {s : Finset (Exp k)}
    (hs : ∀ᶠ n in (U : Filter ℕ), (p n).support = s) {h : ℕ → ℝ}
    (lim : W.scale.Rate h 0) (hc : ∀ᶠ n in (U : Filter ℕ), Low (h n) (p n))
    (j : ℕ → Fin k → ℕ) (hj : ∀ i, Window.Within U J (fun n => j n i)) :
    ∃ c : Exp k → W.scale.K, (∀ a ∈ s, c a ≠ 0) ∧
      seq U (fun n => MvPolynomial.eval (atDates (x n) (j n)) (p n)) =
        (∑ a ∈ s, c a • mono (fun i => W.N (fun n => j n i)) a : W.scale.L).val := by
  classical
  have m (a) (ha : a ∈ s) : seq U (fun n => (p n).coeff a) ∈ W.scale.small := by
    apply W.rational_small lim
    filter_upwards [hs,hc] with n hn cn
    exact cn a (hn.symm ▸ ha)
  let c (a) : W.scale.K := if ha : a ∈ s then ⟨⟨_,W.scale.small_le (m a ha)⟩,m a ha⟩ else 0
  have val a (ha : a ∈ s) : (c a).val.val = seq U (fun n => (p n).coeff a) := by
    simp [c,ha]
  refine ⟨c,?_,?_⟩
  · intro a ha z
    have ne : seq U (fun n => (p n).coeff a) ≠ 0 := seq_nz.mpr (hs.mono fun n hn =>
      MvPolynomial.mem_support_iff.mp (hn.symm ▸ ha))
    exact ne ((val a ha).symm.trans (congrArg (fun b : W.scale.K => b.val.val) z))
  · have e : seq U (fun n => MvPolynomial.eval (atDates (x n) (j n)) (p n)) =
        seq U (fun n => ∑ a ∈ s, (p n).coeff a * mono (atDates (x n) (j n)) a) := by
      apply seq_eq.mpr
      filter_upwards [hs] with n hn
      rw [MvPolynomial.eval_eq,hn]
      rfl
    rw [e,seq_sum]
    change _ = W.scale.L.subtype (∑ a ∈ s, c a • mono (fun i => W.N (fun n => j n i)) a)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    change seq U (fun n => (p n).coeff a) * seq U (fun n => mono (atDates (x n) (j n)) a) =
      (c a).val.val * (mono (fun i => W.N (fun n => j n i)) a).val
    rw [val a ha,specialize_mono W j hj]

/-- A polynomial test with no parameters certifies algebraicity in the
bounded rational field, even when its exponents grow arbitrarily fast. -/
theorem target_algebraic (st : Schlickewei) {b : ℕ → ℤ} {z : W.scale.L}
    (hz : seq U (fun n => (b n:ℚ)) = z.val) {h : ℕ → ℝ} (lim : W.scale.Rate h 0)
    (hb : ∀ᶠ n in (U : Filter ℕ), Target d M P (h n) (b n)) :
    IsAlgebraic W.scale.B z := by
  rw [← W.embed_alg st]
  by_contra not_alg
  apply Finite.bad_transfer U (Parameters.wideC W.scale) (d := d) (M := M) (P := P)
    (B := fun _ => ∅) (h := h) (Y := fun n => ![(b n:ℂ)]) ?_ ?_ ?_ hb
  · have e : (fun i => Finite.up U fun n => ![(b n:ℂ)] i) = ![W.embed z] := by
      funext i
      rw [Subsingleton.elim i 0]
      change Finite.up U (fun n => (b n:ℂ)) = Parameters.inc U z.val
      rw [← hz,Parameters.inc_seq]
      apply seq_eq.mpr
      exact Eventually.of_forall fun n => by simp
    rw [e,algebraicIndependent_iff_transcendental]
    exact not_alg
  · intro c hc
    exact Parameters.small_wide W.scale ⟨seq U c,W.rational_small lim c hc,rfl⟩
  · intro q _ e
    refine Parameters.power_mem W.scale (p := q) ⟨e,?_⟩
    rw [pwr,Parameters.inc_seq]
    apply seq_eq.mpr
    apply Eventually.of_forall
    intro n
    change (((q.val:ℚ) ^ e n : ℚ) : ℂ) = (q.val:ℂ) ^ e n
    simp
  · intro a ha
    have e : Finite.up U a = 1 := Finite.up_eq.mpr (ha.mono fun _ h => by simpa using h)
    rw [e]
    exact Subfield.one_mem _

end Crossings.Specified
