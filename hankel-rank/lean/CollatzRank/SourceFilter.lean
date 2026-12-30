module

public import CollatzRank.IntegerFilter
public import CollatzRank.ShortRelation
public import CollatzRank.SampleData
public import CollatzRank.FactorSize

/-! A minimal integral annihilator with a height budget for all of its factors.
This includes the possible terminal defect in the width, at the upper end of the data. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

theorem rank_extension (a : ℕ → ℚ) {N r : ℕ}
    (hn : r ≤ N) (hr : centralRank a (N+1) ≤ r) :
    ∃ (P : ℤ[X]) (y : ℕ → ℚ), P.IsPrimitive ∧ LeastFilter y (ratPoly P) ∧ P.natDegree ≤ r ∧
      ∀ j ≤ N-r+P.natDegree, y j = a j := by
  have hdim := wordRank_add_nullity a (N+1) r
  have hr' := (wordRank_le_central a (show r < N+1 by omega)).trans hr
  have hnz : relations a (N+1) r ≠ ⊥ := by
    intro hz
    rw [hz] at hdim
    simp at hdim
    omega
  obtain ⟨c,hc,hc₀⟩ := Submodule.ne_bot_iff _ |>.mp hnz
  have h₀ : ofFn (r+1) c ≠ 0 := by
    intro he
    exact hc₀ (injective_ofFn _ (he.trans (ofFn_zero _).symm))
  have hact : ∀ t < N+1-r, act (ofFn (r+1) c) a t = 0 := by
    intro t ht
    rw [act_ofFn]
    simpa only [mul_comm] using mem_relations.mp hc t ht
  obtain ⟨y, hy, hmatch⟩ := extend_window h₀ a _ hact
  obtain ⟨P,hprim,hp⟩ := least_integer_filter h₀ hy
  have hd := natDegree_le_of_dvd (hp.divides _ hy) h₀
  rw [ratPoly_degree] at hd
  have hk := ofFn_natDegree_lt (by omega) c
  exact ⟨P,y,hprim,hp,by omega,fun j hj => hmatch j (by omega)⟩

variable {X : ℕ → ℤ} {t u : ℕ → ℕ} {b N r : ℕ}

theorem sample_rank_pos (obs : Observations X t u b N) :
    0 < centralRank (fun i => (X i:ℚ)) (N+1) := by
  by_contra! h
  obtain ⟨P,y,_,hp,hk,he⟩ := rank_extension _ (Nat.zero_le _) h
  have h₀ : y 0 ≠ 0 := by rw [he 0 (by omega)]; exact_mod_cast (obs.pos 0).ne'
  have := hp.positive_degree h₀
  rw [ratPoly_degree] at this
  omega

/-- Only the first k rows are needed, where k is the actual order.
This gives a short multiple, even when the primitive relation itself is unknown. -/
theorem short_multiple {P : ℤ[X]} {y : ℕ → ℚ}
    (hX : ∀ i, 0 < X i) (hprim : P.IsPrimitive) (hp : LeastFilter y (ratPoly P)) (hk : P.natDegree ≤ r)
    (he : ∀ j < P.natDegree+2*r, y j = (X j:ℚ))
    {V : ℕ} (hV : 0 < V) (hv : ∀ j ≤ 3*r, X j ≤ V) :
    ∃ W : ℤ[X], W ≠ 0 ∧ P ∣ W ∧ coeffSize W ≤ (2*(r:ℤ)+1)^2*V := by
  let A (i : Fin P.natDegree) (j : Fin (2*r+1)) := (X (i.val+j.val)).toNat
  have hu (i : Fin P.natDegree) (j : Fin (2*r+1)) : A i j ≤ V := by
    exact Int.toNat_le.mpr (hv _ (by omega))
  have hcard : ((2*r+1)*V*((2*r+1)*V)+1)^Fintype.card (Fin P.natDegree) <
      ((2*r+1)*V+1)^(2*r+1) := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by omega) hk).trans_lt (double_box r V hV)
  obtain ⟨c,hc,hb,ho⟩ := box_collision A hu hcard
  let W := ofFn (2*r+1) c
  have hw : W ≠ 0 := by
    intro hw₀
    have he₀ := injective_ofFn _ (hw₀.trans (ofFn_zero _).symm)
    simp [he₀] at hc
  have hact : act (ratPoly W) y = 0 := by
    apply act_unique hp.nonzero
    · rw [← act_mul, mul_comm, act_mul, hp.kills, map_zero]
    intro i hi
    rw [ratPoly_degree] at hi
    unfold W
    rw [ratPoly_ofFn, act_ofFn]
    apply Eq.trans _ (ho ⟨i,hi⟩)
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [he _ (by omega)]
    have hn : ((X (i+j.val)).toNat : ℤ) = X (i+j.val) := Int.toNat_of_nonneg (hX _).le
    dsimp [A]
    exact congrArg (fun t : ℚ => (c j:ℚ)*t) (by exact_mod_cast hn.symm)
  have factor : P ∣ W := by
    exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P W hprim).mpr (hp.divides _ hact)
  refine ⟨W,hw,factor,?_⟩
  unfold W
  rw [coeffSize_ofFn]
  refine hb.trans_eq ?_
  push_cast
  ring

theorem source_constant (r b : ℕ) (hb : 1 ≤ b) :
    (2:ℚ)^r * (2*(r:ℚ)+1)^2 * (3/2)^(b*(3*r)) ≤ 2^(6*(b*r)) := by
  have h₀ (n : ℕ) : 2*(n:ℚ)+1 ≤ 3^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      push_cast
      linarith [show (0:ℚ) ≤ n by positivity]
  have hle : r ≤ b*r := by simpa using Nat.mul_le_mul_right r hb
  have h₁ := (h₀ r).trans (pow_le_pow_right₀ (by norm_num) hle)
  calc
    _ ≤ 2^(b*r) * ((3:ℚ)^(b*r))^2 * (3/2)^(b*(3*r)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ (by norm_num) hle)
        (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity) (by positivity)) (by positivity)
    _ = (2 * 3^2 * (3/2:ℚ)^3)^(b*r) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        show b*(3*r) = 3*(b*r) by ring, Nat.mul_comm (b*r) 2]
    _ ≤ ((2:ℚ)^6)^(b*r) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := (pow_mul _ _ _).symm

/-- Bounds the coefficient size of *every* integral factor of a single minimal polynomial.
No large initial terms are hidden in a rank hypothesis. -/
theorem source_filter (obs : Observations X t u b N) (hn : 3*r ≤ N)
    (hr : centralRank (fun i => (X i:ℚ)) (N+1) ≤ r) :
    ∃ (P : ℤ[X]) (y : ℕ → ℚ), P.IsPrimitive ∧ LeastFilter y (ratPoly P) ∧
      0 < P.natDegree ∧ P.natDegree ≤ r ∧
      (∀ j ≤ N-r+P.natDegree, y j = (X j:ℚ)) ∧
      ∀ G : ℤ[X], G ∣ P → coeffSize G ≤ (X 0+1)*2^(6*(b*r)) := by
  obtain ⟨P,y,hprim,hp,hk,he⟩ := rank_extension _ (by omega : r ≤ N) hr
  have hX := obs.pos 0
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range (3*r+1)) X (by simp)
  have hj' : j ≤ 3*r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  let V := (X j).toNat
  have hv : (V:ℤ) = X j := Int.toNat_of_nonneg (obs.pos j).le
  have hv₀ : 0 < V := by have := obs.pos j; omega
  obtain ⟨W,hw,hd,hcoeff⟩ := short_multiple (r := r) obs.pos hprim hp hk
    (fun i hi => he _ (by omega)) hv₀ (by
      intro l hl
      rw [hv]
      exact hmax l (Finset.mem_range.mpr (by omega)))
  have hy₀ : y 0 ≠ 0 := by rw [he 0 (Nat.zero_le _)]; exact_mod_cast hX.ne'
  have hdegree := hp.positive_degree hy₀
  rw [ratPoly_degree] at hdegree
  refine ⟨P,y,hprim,hp,hdegree,hk,he,?_⟩
  intro G hG
  have hgr := (natDegree_le_of_dvd hG (ratPoly_ne.mp hp.nonzero)).trans hk
  have hle : coeffSize G ≤ 2^r * ((2*(r:ℤ)+1)^2*V) :=
    (coeffSize_factor (hG.trans hd) hw).trans (mul_le_mul
      (pow_le_pow_right₀ (by norm_num) hgr) hcoeff (coeffSize_nonneg _) (by positivity))
  apply hle.trans
  rw [hv]
  have hX' : (0:ℚ) < X 0 := by exact_mod_cast hX
  have hbound : (X j:ℚ) ≤ (3/2:ℚ)^(b*(3*r))*((X 0:ℚ)+1) := by
    have h := obs.growth 0 j (by omega) (by omega)
    rw [Nat.sub_zero] at h
    exact le_trans (by linarith : (X j:ℚ) ≤ (3/2:ℚ)^(b*j)*((X 0:ℚ)+1))
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left b hj')) (by positivity))
  have hq : (2:ℚ)^r * ((2*(r:ℚ)+1)^2*(X j:ℚ)) ≤ ((X 0:ℚ)+1)*2^(6*(b*r)) := by
    calc
      _ ≤ 2^r*((2*(r:ℚ)+1)^2*((3/2:ℚ)^(b*(3*r))*((X 0:ℚ)+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity)
      _ = ((X 0:ℚ)+1)*(2^r*(2*(r:ℚ)+1)^2*(3/2:ℚ)^(b*(3*r))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (source_constant r b obs.stride) (by positivity)
  exact_mod_cast hq

end
end CollatzRank
