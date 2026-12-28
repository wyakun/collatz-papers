module
public import Crossings.Finite.Marker
public import Crossings.Observations

/-! The marked slots after all specializations in an ultralimit.
Each earlier observation belongs to the parameter field. A moved
pair undergoes a shear and two scalar affine changes. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {ι κ : Type*} {k d M : ℕ} {P : Finset Nat.Primes} {C : Format}
    {U : Ultrafilter ℕ} {R : Subfield (Sky U)} {B : ℕ → Finset ℂ} {h : ℕ → ℝ}
    {p q o : ℕ → Point}

def rebase (o p : Point) : Point := ⟨p.n,o.s+o.x*p.s,o.x*p.x⟩

theorem rebase_shortcut (x i j : ℕ) :
    shortcut x (i+j) = rebase (shortcut x i) (shortcut (step^[i] x) j) := by
  unfold shortcut rebase
  rw [px_add,ps_add,show step^[i+j] x = step^[j] (step^[i] x) by
    rw [Nat.add_comm,iterate_add_apply]]

abbrev nv (U : Ultrafilter ℕ) (p : ℕ → Point) := up U fun n => ((p n).n:ℂ)
abbrev sv (U : Ultrafilter ℕ) (p : ℕ → Point) := up U fun n => ((p n).s:ℂ)
abbrev xv (U : Ultrafilter ℕ) (p : ℕ → Point) := up U fun n => ((p n).x:ℂ)

def Known (R : Subfield (Sky U)) (p : ℕ → Point) : Prop :=
  nv U p ∈ R ∧ sv U p ∈ R ∧ xv U p ∈ R

theorem Allowed.known (a : Allowed U R P B h)
    (e : ∀ᶠ n in (U : Filter ℕ), coords (p n) ⊆ B n) : Known R p := by
  refine ⟨a.param _ ?_,a.param _ ?_,a.param _ ?_⟩ <;>
    filter_upwards [e] with n hn <;> exact Or.inr (hn (by simp [coords]))

theorem Allowed.jump (a : Allowed U R P B h)
    (j : ∀ᶠ n in (U : Filter ℕ), Jump (h n) (p n) (q n)) :
    ∃ u v : R, u ≠ 0 ∧
      xv U q = xv U p * (u:Sky U) ∧
      sv U q = sv U p + xv U p * (v:Sky U) ∧
      (u:Sky U) * nv U q = nv U p + (v:Sky U) := by
  obtain ⟨u,hu⟩ := select_eventually j
  obtain ⟨v,hv⟩ := select_eventually hu
  have uu := a.coeff u (hv.mono fun _ e => e.2.1)
  have vv := a.coeff v (hv.mono fun _ e => e.2.2.1)
  refine ⟨⟨_,uu⟩,⟨_,vv⟩,?_,?_,?_,?_⟩
  · intro zero
    have z : up U (fun n => (u n:ℂ)) = 0 := congrArg Subtype.val zero
    apply up_ne.mpr _ z
    filter_upwards [hv] with n hn
    exact_mod_cast hn.1
  · apply (up_eq (x:=fun n => ((q n).x:ℂ))
      (y:=fun n => ((p n).x:ℂ)*(u n:ℂ))).mpr
    filter_upwards [hv] with n hn
    exact_mod_cast hn.2.2.2.1
  · apply (up_eq (x:=fun n => ((q n).s:ℂ))
      (y:=fun n => ((p n).s:ℂ)+((p n).x:ℂ)*(v n:ℂ))).mpr
    filter_upwards [hv] with n hn
    exact_mod_cast hn.2.2.2.2.1
  · apply (up_eq (x:=fun n => (u n:ℂ)*((q n).n:ℂ))
      (y:=fun n => ((p n).n:ℂ)+(v n:ℂ))).mpr
    filter_upwards [hv] with n hn
    exact_mod_cast hn.2.2.2.2.2

theorem Known.close (m : Known R p) (a : Allowed U R P B h)
    (j : ∀ᶠ n in (U : Filter ℕ), Jump (h n) (p n) (q n)) :
    Known R q := by
  obtain ⟨u,v,ne,x,s,n⟩ := a.jump j
  have eq : nv U q = (nv U p + (v:Sky U)) / u := by
    rw [← n,mul_div_cancel_left₀ _ (show (u:Sky U) ≠ 0 from fun e => ne (Subtype.ext e))]
  rw [Known,x,s,eq]
  exact ⟨R.div_mem (R.add_mem m.1 v.property) u.property,
    R.add_mem m.2.1 (R.mul_mem m.2.2 v.property),R.mul_mem m.2.2 u.property⟩

theorem Allowed.fixed (a : Allowed U R P B h) {z : ℕ → ℂ}
    (e : ∀ᶠ n in (U : Filter ℕ), Fixed (B n) (h n) (z n)) : up U z ∈ R := by
  rcases Ultrafilter.eventually_or.mp e with h|h
  · exact a.param z (h.mono fun _ m => Or.inr m)
  obtain ⟨p,hp⟩ := select_eventually h
  obtain ⟨q,hq⟩ := select_eventually hp
  have m := (a.known (p:=p) (hq.mono fun _ hn => hn.1)).close a
    (q:=q) (hq.mono fun _ hn => hn.2.1)
  have slot := hq.mono fun _ hn => hn.2.2
  simp only [coords,mem_insert,mem_singleton] at slot
  rcases Ultrafilter.eventually_or.mp slot with u|v
  · exact up_eq.mpr u ▸ m.1
  rcases Ultrafilter.eventually_or.mp v with u|v
  · exact up_eq.mpr u ▸ m.2.1
  · exact up_eq.mpr v ▸ m.2.2

theorem Allowed.no_probe [Finite ι] (a : Allowed U R P B h)
    {A : κ → ι} {V : ℕ → κ → ℂ}
    (e : ∀ᶠ n in (U : Filter ℕ), Probe d M P (B n) (h n) A (V n)) :
    ¬AlgebraicIndependent R (fun l => up U fun n => V n l) := by
  obtain ⟨T,ht⟩ := select_eventually e
  obtain ⟨Y,hy⟩ := select_eventually ht
  obtain ⟨Z,hz⟩ := select_eventually hy
  have eq : (fun l => up U fun n => V n l) =
      (fun l => up U fun n => Y n (A l)) := funext fun l =>
    up_eq.mpr (hz.mono fun _ m => (m.2.2.2.1 l).symm)
  rw [eq]
  apply a.active T (hz.mono fun _ m => m.1) (hz.mono fun _ m => m.2.1)
    (hz.mono fun _ m => m.2.2.1)
  intro i hi
  have u := hz.mono fun _ m => m.2.2.2.2 i hi
  exact ⟨u.mono fun _ m => m.1,a.fixed (u.mono fun _ m => m.2)⟩

section
open MvPolynomial

theorem shear_independent {K L : Type*} [Field K] [Field L] [Algebra K L]
    {s x : ι → L} (ai : AlgebraicIndependent K (Sum.elim s x)) (v : K) :
    AlgebraicIndependent K (Sum.elim (fun i => s i + x i * algebraMap K L v) x) := by
  let f : MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial (ι ⊕ ι) K :=
    aeval (Sum.elim (fun i => X (Sum.inl i) + X (Sum.inr i) * MvPolynomial.C v)
      (fun i => X (Sum.inr i)))
  let g : MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial (ι ⊕ ι) K :=
    aeval (Sum.elim (fun i => X (Sum.inl i) - X (Sum.inr i) * MvPolynomial.C v)
      (fun i => X (Sum.inr i)))
  have inv : g.comp f = AlgHom.id K _ := by
    ext i : 1
    cases i <;> simp [g,f]
  have hf : Injective f := by
    intro a b h
    have e : (g.comp f) a = (g.comp f) b := congrArg g h
    rw [inv] at e
    exact e
  have eq : (aeval (R:=K) (Sum.elim s x)).comp f =
      aeval (R:=K) (Sum.elim (fun i => s i + x i * algebraMap K L v) x) := by
    ext i : 1
    cases i <;> simp [f]
  rw [algebraicIndependent_iff_injective_aeval,← eq]
  exact (algebraicIndependent_iff_injective_aeval.mp ai).comp hf

end

def stat (U : Ultrafilter ℕ) (p : ℕ → Point) : Fin 1 → Sky U := fun _ => nv U p

def joint (U : Ultrafilter ℕ) (p : ℕ → Point) : Fin 1 ⊕ Fin 1 → Sky U :=
  Sum.elim (fun _ => sv U p) (fun _ => xv U p)

theorem joint_eq (U : Ultrafilter ℕ) (p : ℕ → Point) :
    joint U p = fun i => up U (fun n => pairs (fun _ => p n) i) := by
  funext i
  cases i <;> rfl

theorem Allowed.move_state (a : Allowed U R P B h)
    (j : ∀ᶠ n in (U : Filter ℕ), Jump (h n) (rebase (o n) (p n)) (q n))
    (ai : AlgebraicIndependent R (stat U p)) :
    AlgebraicIndependent R (stat U q) := by
  obtain ⟨u,v,ne,_,_,n⟩ := a.jump j
  change (u:Sky U) * nv U q = nv U p + v at n
  have eq : stat U q = fun i => stat U p i * algebraMap R (Sky U) u⁻¹ +
      algebraMap R (Sky U) (v*u⁻¹) := by
    funext i
    change nv U q = nv U p * (u:Sky U)⁻¹ + (v:Sky U) * (u:Sky U)⁻¹
    rw [← add_mul,← n,mul_comm (u:Sky U),mul_assoc,mul_inv_cancel₀
      (show (u:Sky U) ≠ 0 from fun e => ne (Subtype.ext e)),mul_one]
  rw [eq]
  exact affine_independent ai (fun _ => u⁻¹) (fun _ => v*u⁻¹) fun _ => inv_ne_zero ne


theorem Allowed.move_pair (a : Allowed U R P B h)
    (j : ∀ᶠ n in (U : Filter ℕ), Jump (h n) (rebase (o n) (p n)) (q n))
    (orig : ∀ᶠ n in (U : Filter ℕ), coords (o n) ⊆ B n)
    (nz : ∀ᶠ n in (U : Filter ℕ), (o n).x ≠ 0)
    (ai : AlgebraicIndependent R (joint U p)) :
    AlgebraicIndependent R (joint U q) := by
  obtain ⟨u,v,ne,x,s,_⟩ := a.jump j
  have known := a.known orig
  let c : R := ⟨_,known.2.2⟩
  let d : R := ⟨_,known.2.1⟩
  have cn : c ≠ 0 := by
    intro e
    have z : xv U o = 0 := congrArg Subtype.val e
    exact (up_ne.mpr (nz.mono (fun _ m => by exact_mod_cast m))) z
  have ax : xv U (fun n => rebase (o n) (p n)) = (c:Sky U) * xv U p := by
    apply (up_eq (y:=fun n => ((o n).x:ℂ)*((p n).x:ℂ))).mpr
    filter_upwards with n
    simp [rebase]
  have as' : sv U (fun n => rebase (o n) (p n)) = (d:Sky U) + (c:Sky U) * sv U p := by
    apply (up_eq (y:=fun n => ((o n).s:ℂ) + ((o n).x:ℂ)*((p n).s:ℂ))).mpr
    filter_upwards with n
    simp [rebase]
  rw [ax] at x
  rw [as',ax] at s
  let t : Fin 1 ⊕ Fin 1 → R := Sum.elim (fun _ => c) (fun _ => c*u)
  let r : Fin 1 ⊕ Fin 1 → R := Sum.elim (fun _ => d) (fun _ => 0)
  have tn (i) : t i ≠ 0 := by
    cases i
    · exact cn
    · exact mul_ne_zero cn ne
  have sh := shear_independent (K:=R) (s:=fun _ : Fin 1 => sv U p)
    (x:=fun _ : Fin 1 => xv U p) ai v
  let y : Fin 1 ⊕ Fin 1 → Sky U :=
    Sum.elim (fun _ => sv U p + xv U p * (v:Sky U)) (fun _ => xv U p)
  have eq : joint U q = fun i => y i * algebraMap R (Sky U) (t i) +
      algebraMap R (Sky U) (r i) := by
    funext i
    cases i
    · change sv U q = (sv U p + xv U p * (v:Sky U)) * (c:Sky U) + (d:Sky U)
      rw [s]
      ring
    · change xv U q = xv U p * ((c:Sky U) * (u:Sky U)) + 0
      rw [x]
      ring
  rw [eq]
  exact affine_independent sh t r tn

theorem Independent.not_mark {x i : ℕ → ℕ}
    (ai : Independent (k:=1) U C B h x (fun n _ => i n))
    (orig : ∀ᶠ n in (U : Filter ℕ), coords (o n) ⊆ B n)
    (nz : ∀ᶠ n in (U : Filter ℕ), (o n).x ≠ 0) (k : ℕ) :
    ∀ᶠ n in (U : Filter ℕ),
      ¬ Mark k C (B n) (h n) (rebase (o n) (shortcut (x n) (i n))) := by
  by_contra bad
  obtain ⟨a,ha⟩ := select_eventually
    ((not_eventually.mp bad).eventually.mono fun _ hn => not_not.mp hn)
  obtain ⟨q,hq⟩ := select_eventually ha
  obtain ⟨l,hl⟩ := freeze a U
  let p (n : ℕ) := shortcut (x n) (i n)
  have j : ∀ᶠ n in (U : Filter ℕ), Jump (h n) (rebase (o n) (p n)) (q n) :=
    hq.mono fun _ m => m.1
  have e := (hq.and hl).mono (fun _ m => m.2 ▸ m.1.2)
  rcases Ultrafilter.eventually_or.mp e with st|pr
  · obtain ⟨R,f,u⟩ := ai.state
    exact f.no_probe (V:=fun n => states fun _ => q n) st (f.move_state j u)
  · obtain ⟨R,f,u⟩ := ai.pair
    have v : AlgebraicIndependent R (joint U p) := by
      rw [joint_eq]
      exact u
    have r := f.move_pair j orig nz v
    rw [joint_eq] at r
    exact f.no_probe (V:=fun n => pairs fun _ => q n) pr r


/-- The rebasing coordinates are common to the whole block. -/
theorem PointLaw.not_mark (law : PointLaw) {H : ℕ → ℝ} {J x : ℕ → ℕ}
    (W : Window U H J x) (k : ℕ) (C : Format) {s : ℕ}
    (sizeB : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (tiny : Tendsto (fun n => h n / H n) U (𝓝 0))
    (nz : ∀ᶠ n in (U : Filter ℕ), (o n).x ≠ 0) :
    ∃ Q E, Budget W.p W.T Q W.p ∧ ClassCover Q E ∧
      ∀ t ∈ Set.Icc 0 W.T, t ∉ E → ∀ i : ℕ → ℕ,
        (∀ᶠ n in (U : Filter ℕ), i n ≤ J n) → Lim U H i t →
        ∀ᶠ n in (U : Filter ℕ),
          ¬ Mark k C (B n) (h n) (rebase (o n) (shortcut (x n) (i n))) := by
  obtain ⟨Q,budget,ex⟩ := law W
  let B' := fun n => B n ∪ coords (o n)
  have g : ∀ᶠ n in (U : Filter ℕ), (B' n).card ≤ s+3 := by
    filter_upwards [sizeB] with n hn
    exact (card_union_le _ _).trans (Nat.add_le_add hn
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)))
  obtain ⟨E,cov,ai⟩ := ex C _ B' h g tiny
  refine ⟨Q,E,budget,cov,?_⟩
  intro t ht ne i le lim
  have a := ai t ht ne i le lim
  have orig : ∀ᶠ n in (U : Filter ℕ), coords (o n) ⊆ B' n :=
    Eventually.of_forall fun _ => subset_union_right
  exact (a.not_mark orig nz k).mono fun _ h b => h (b.mono subset_union_left le_rfl)


end Finite
end Crossings
