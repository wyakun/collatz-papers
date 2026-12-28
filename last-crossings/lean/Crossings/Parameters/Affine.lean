module
public import Crossings.Parameters.Event

/-! Simultaneous changes of representatives for both observations. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Parameters Real

open scoped Topology
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)


section
variable {E I : Type*} [Field E] {F G : Subfield E} {x y : I → E}

theorem combine (le : F ≤ G) (hx : AlgebraicIndependent F x)
    (inG : ∀ i, x i ∈ G) (hy : AlgebraicIndependent G y) :
    AlgebraicIndependent F (Sum.elim y x) := by
  apply hx.sumElim
  let S : Subalgebra F E := { G.toSubring with algebraMap_mem' := fun a => le a.property }
  have inc : Algebra.adjoin F (range x) ≤ S := Algebra.adjoin_le (by
    rintro _ ⟨i,rfl⟩
    exact inG i)
  let f := Subalgebra.inclusion inc
  let := f.toRingHom.toAlgebra
  let : IsScalarTower (Algebra.adjoin F (range x)) S E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact AlgebraicIndependent.restrictScalars (Subalgebra.inclusion_injective inc)
    (show AlgebraicIndependent S y from hy)

theorem affine (h : AlgebraicIndependent F x) {a b : I → E}
    (ha : ∀ i, a i ∈ F) (hb : ∀ i, b i ∈ F) (nz : ∀ i, a i ≠ 0) :
    AlgebraicIndependent F (fun i => x i * a i + b i) :=
  affine_independent h (fun i => ⟨a i,ha i⟩) (fun i => ⟨b i,hb i⟩)
    (fun i e => nz i (congrArg Subtype.val e))

theorem change_observations (le : F ≤ G) (hx : AlgebraicIndependent F x)
    (inG : ∀ i, x i ∈ G) (nx : ∀ i, x i ≠ 0) (hy : AlgebraicIndependent G y)
    {n : E} (hn : n ∈ G) {a b : I → E}
    (ha : ∀ i, a i ∈ F) (hb : ∀ i, b i ∈ F) (nz : ∀ i, a i ≠ 0) :
    let X := fun i => x i * a i
    let Y := fun i => y i + x i * b i
    AlgebraicIndependent F (Sum.elim Y X) ∧
      AlgebraicIndependent G (fun i => (Y i + n) / X i) := by
  intro X Y
  have hX : AlgebraicIndependent F X := by
    simpa [X] using affine hx ha (b := fun _ => 0) (fun _ => F.zero_mem) nz
  have hY : AlgebraicIndependent G Y := by
    simpa [Y] using affine hy (a := fun _ => 1) (b := fun i => x i * b i)
      (fun _ => G.one_mem) (fun i => G.mul_mem (inG i) (le (hb i))) (fun _ => one_ne_zero)
  have m (i) : X i ∈ G := G.mul_mem (inG i) (le (ha i))
  have z (i) : X i ≠ 0 := mul_ne_zero (nx i) (nz i)
  refine ⟨combine le hX m hY,?_⟩
  simpa only [div_eq_mul_inv,add_mul] using affine hY
    (a := fun i => (X i)⁻¹) (b := fun i => n * (X i)⁻¹)
    (fun i => G.inv_mem (m i)) (fun i => G.mul_mem hn (G.inv_mem (m i)))
    (fun i => inv_ne_zero (z i))
end

variable {b : Set (A U)} {k : ℕ} {v : Fin k → ℝ}

theorem small_coeff (b : Set (A U)) : W.smallField b ≤ W.coeffField b :=
  enlarge_mono (small_wide W.scale) (subset_insert _ _)

theorem change_all (ev : W.event b k v) {a d : Fin k → A U}
    (ha : ∀ i, a i ∈ W.smallField b) (hd : ∀ i, d i ∈ W.smallField b)
    (nz : ∀ i, a i ≠ 0) :
    let X := fun i => W.horizontal (v i) * a i
    let Y := fun i => W.vertical (v i) + W.horizontal (v i) * d i
    AlgebraicIndependent (W.smallField b) (Sum.elim Y X) ∧
      AlgebraicIndependent (W.coeffField b) (fun i => (Y i + W.embed (W.N 0)) / X i) :=
  change_observations (W.small_coeff b) ev.1
    (fun i => base _ _ (W.horizontal_mem (v i))) (fun i => W.horizontal_ne (v i)) ev.2
    (param _ (mem_insert _ _)) ha hd nz

/-- Both observations at the alternative dates. The state conclusion retains
the initial datum among the coefficients. -/
def Observe (b : Set (A U)) (j : Fin k → ℕ → ℕ) : Prop :=
  AlgebraicIndependent (W.smallField b) (Sum.elim (fun i => W.embed (W.S (j i)))
      (fun i => W.embed (W.X (j i)))) ∧
    AlgebraicIndependent (W.coeffField b) (fun i => W.embed (W.N (j i)))

def Dates (v : Fin k → ℝ) (j : Fin k → ℕ → ℕ) : Prop :=
  ∀ i, Within U J (j i) ∧ Lim U W.scale.H (j i) (v i)

theorem observe (hv : ∀ i, v i ∈ Icc 0 W.T) (ev : W.event b k v)
    (j : Fin k → ℕ → ℕ) (hj : W.Dates v j) : W.Observe b j := by
  let a := fun i => W.embed (W.R (W.date (v i)) (j i))
  let d := fun i => W.embed (W.D (W.date (v i)) (j i))
  have m i := W.same_time (W.at_date _) (hj i).1 (W.date_lim (hv i)) (hj i).2
  have ha (i) : a i ∈ W.smallField b := base _ _ (W.embed_small (m i).1)
  have hd (i) : d i ∈ W.smallField b := base _ _ (W.embed_small (m i).2)
  have nz (i) : a i ≠ 0 := (map_ne_zero W.embed).mpr (W.R_ne _ _)
  have all := W.change_all ev ha hd nz
  have eX : (fun i => W.horizontal (v i) * a i) = fun i => W.embed (W.X (j i)) := by
    funext i
    rw [horizontal,←map_mul,W.R_mul]
  have eY : (fun i => W.vertical (v i) + W.horizontal (v i) * d i) =
      fun i => W.embed (W.S (j i)) := by
    funext i
    rw [horizontal,←map_mul,W.D_mul,map_sub,vertical,add_sub_cancel]
  dsimp only at all
  rw [eX,eY] at all
  refine ⟨all.1,?_⟩
  have es : (fun i => (W.embed (W.S (j i)) + W.embed (W.N 0)) / W.embed (W.X (j i))) =
      fun i => W.embed (W.N (j i)) := by
    funext i
    rw [S,map_sub,sub_add_cancel,map_mul,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr (W.X_ne _))]
  rw [← es]
  have f (i) : W.horizontal (v i) * a i = W.embed (W.X (j i)) := congrFun eX i
  have g (i) : W.vertical (v i) + W.horizontal (v i) * d i = W.embed (W.S (j i)) :=
    congrFun eY i
  simpa only [f,g] using all.2

def Simultaneous (b : Set (A U)) (k : ℕ) (v : Fin k → ℝ) : Prop :=
  ∀ j, W.Dates v j → W.Observe b j

theorem simultaneous (hv : ∀ i, v i ∈ Icc 0 W.T) (ev : W.event b k v) :
    W.Simultaneous b k v := W.observe hv ev

end Crossings.Geometry.Window
