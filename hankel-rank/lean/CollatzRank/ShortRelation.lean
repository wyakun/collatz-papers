module

public import CollatzRank.HankelRank
public import CollatzRank.ShiftFilter
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! A finite box argument on a row basis, retaining a denominator for each row separately.
The exponent in the box condition is a rank, not the number of rows. -/

@[expose] public section
namespace CollatzRank

open Submodule Module Matrix

theorem weight_ofFn {n : ℕ} (p : Fin n → ℤ) :
    weight (List.ofFn p) = ∑ i, |p i| := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [List.ofFn_succ, weight, ih, Fin.sum_univ_succ]

theorem applyAt_ofFn {n : ℕ} (p : Fin n → ℤ) (a : ℕ → ℤ) (t : ℕ) :
    applyAt (List.ofFn p) a t = ∑ i, p i * a (t+i.val) := by
  induction n generalizing t with
  | zero => simp [applyAt]
  | succ n ih =>
    rw [List.ofFn_succ, applyAt, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]

theorem signed_box_collision {ι : Type*} [Fintype ι] {n B K : ℕ}
    (u : ι → Fin n → ℤ) (hu : ∀ i j, |u i j| ≤ B)
    (hc : (n*B*K+1)^Fintype.card ι < (K+1)^n) :
    ∃ p : Fin n → ℤ, (0 < ∑ j, |p j|) ∧ (∑ j, |p j|) ≤ (n:ℤ)*K ∧
      ∀ i, ∑ j, (p j:ℚ) * u i j = 0 := by
  classical
  let z (a : Fin n → Fin (K+1)) (i : ι) (j : Fin n) :=
    ((a j).val : ℤ) * u i j + (K:ℤ) * max 0 (-u i j)
  have hz (a : Fin n → Fin (K+1)) (i : ι) (j : Fin n) :
      0 ≤ z a i j ∧ z a i j ≤ (K:ℤ) * B := by
    have ha : ((a j).val : ℤ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ (a j).isLt
    have hu' := abs_le.mp (hu i j)
    dsimp [z]
    by_cases h : 0 ≤ u i j
    · rw [max_eq_left (by omega), mul_zero, add_zero]
      exact ⟨by positivity, mul_le_mul ha hu'.2 h (by positivity)⟩
    · rw [max_eq_right (by omega), show ((a j).val:ℤ) * u i j + (K:ℤ) * -u i j =
          ((K:ℤ) - (a j).val) * (-u i j) by ring]
      exact ⟨mul_nonneg (by omega) (by omega), mul_le_mul (by omega) (by omega)
        (by omega) (by positivity)⟩
  let f : (Fin n → Fin (K+1)) → ι → Fin (n*B*K+1) := fun a i =>
    ⟨(∑ j, z a i j).toNat, by
      have he : (∑ j, z a i j) ≤ ∑ _ : Fin n, (K:ℤ)*B :=
        Finset.sum_le_sum fun j _ => (hz a i j).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
      have hh : (∑ j, z a i j) ≤ ((n*B*K : ℕ):ℤ) := he.trans_eq (by push_cast; ring)
      omega⟩
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hc)
  let p : Fin n → ℤ := fun j => ((a j).val : ℤ) - (b j).val
  refine ⟨p, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    refine Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨j, Finset.mem_univ _, abs_pos.mpr ?_⟩
    exact sub_ne_zero.mpr (by exact_mod_cast (mt Fin.ext hj))
  · have he : (∑ j, |p j|) ≤ ∑ _ : Fin n, (K:ℤ) := by
      refine Finset.sum_le_sum ?_
      intro j _
      have ha := (a j).isLt
      have hb := (b j).isLt
      rw [abs_le]
      dsimp [p]
      omega
    simpa using he
  · intro i
    have h : (∑ j, z a i j).toNat = (∑ j, z b i j).toNat := congrArg Fin.val (congrFun hf i)
    have hi := congrArg (Nat.cast : ℕ → ℤ) h
    rw [Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ => (hz a i j).1),
        Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ => (hz b i j).1)] at hi
    simp only [z, Finset.sum_add_distrib, add_left_inj] at hi
    have hp : ∑ j, p j * u i j = 0 := by
      simp only [p, sub_mul, Finset.sum_sub_distrib, hi, sub_self]
    exact_mod_cast hp

theorem box_collision {ι : Type*} [Fintype ι] {n B K : ℕ}
    (u : ι → Fin n → ℕ) (hu : ∀ i j, u i j ≤ B)
    (hc : (n*B*K+1)^Fintype.card ι < (K+1)^n) :
    ∃ p : Fin n → ℤ, (0 < ∑ j, |p j|) ∧ (∑ j, |p j|) ≤ (n:ℤ)*K ∧
      ∀ i, ∑ j, (p j:ℚ) * u i j = 0 := by
  simpa using signed_box_collision (fun i j => (u i j : ℤ)) (B := B) (K := K)
    (fun i j => by simpa using hu i j) hc

/-- Row content may be removed independently on every row. -/
theorem matrix_signed_relation {ι : Type*} [Finite ι] {n B K r : ℕ}
    (A : Matrix ι (Fin n) ℚ) (hr : A.rank ≤ r)
    (hu : ∀ i, ∃ s : ℚ, ∃ u : Fin n → ℤ, (∀ j, |u j| ≤ B) ∧
       ∀ j, A i j = s * u j)
    (hc : (n*B*K+1)^r < (K+1)^n) :
    ∃ p : Fin n → ℤ, (0 < ∑ j, |p j|) ∧ (∑ j, |p j|) ≤ (n:ℤ)*K ∧
      ∀ i, ∑ j, (p j:ℚ) * A i j = 0 := by
  classical
  obtain ⟨b, hb, he, hl⟩ := exists_linearIndependent ℚ (Set.range A.row)
  let : Fintype b := ((Set.finite_range A.row).subset hb).fintype
  have hcard : Fintype.card b ≤ r := by
    have hrange : Set.range (Subtype.val : b → Fin n → ℚ) = b := by
      ext x
      exact ⟨by rintro ⟨u,rfl⟩; exact u.property, fun h => ⟨⟨x,h⟩, rfl⟩⟩
    rw [← finrank_span_eq_card hl, hrange, he, ← Matrix.rank_eq_finrank_span_row]
    exact hr
  have scaled (w : b) : ∃ s : ℚ, ∃ u : Fin n → ℤ, (∀ j, |u j| ≤ B) ∧
      ∀ j, w.val j = s * u j := by
    obtain ⟨i, hi⟩ := hb w.property
    rw [← hi]
    exact hu i
  choose s u hsize hrow using scaled
  obtain ⟨p, hp, hB, ho⟩ := signed_box_collision u hsize
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hcard) hc)
  refine ⟨p, hp, hB, ?_⟩
  have vanish (v : Fin n → ℚ) (hv : v ∈ span ℚ b) :
      ∑ j, (p j:ℚ) * v j = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      let w : b := ⟨v,hv⟩
      calc
        _ = s w * ∑ j, (p j:ℚ) * u w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [show v j = s w * u w j from hrow w j]
          ring
        _ = 0 := by rw [ho, mul_zero]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (p _ : ℚ) a, ← Finset.mul_sum,
        hx, mul_zero]
  intro i
  exact vanish (A.row i) (by rw [he]; exact subset_span ⟨i,rfl⟩)

/-- Row content may be removed independently on every row. -/
theorem matrix_short_relation {ι : Type*} [Finite ι] {n B K r : ℕ}
    (A : Matrix ι (Fin n) ℚ) (hr : A.rank ≤ r)
    (hu : ∀ i, ∃ s : ℚ, ∃ u : Fin n → ℕ, (∀ j, u j ≤ B) ∧
       ∀ j, A i j = s * u j)
    (hc : (n*B*K+1)^r < (K+1)^n) :
    ∃ p : Fin n → ℤ, (0 < ∑ j, |p j|) ∧ (∑ j, |p j|) ≤ (n:ℤ)*K ∧
      ∀ i, ∑ j, (p j:ℚ) * A i j = 0 := by
  apply matrix_signed_relation A hr _ hc
  intro i
  obtain ⟨s,u,hu',he⟩ := hu i
  refine ⟨s, fun j => (u j:ℤ), fun j => ?_, fun j => ?_⟩
  · simpa using hu' j
  · simpa using he j

/-- A short integer recurrence for a finite integer sequence. -/
theorem hankel_short_relation {N d B K r : ℕ} (a : ℕ → ℤ)
    (hr : wordRank (fun t => (a t:ℚ)) N d ≤ r)
    (hu : ∀ t < N-d, ∃ s : ℚ, ∃ u : Fin (d+1) → ℕ, (∀ j, u j ≤ B) ∧
       ∀ j, (a (t+j.val):ℚ) = s * u j)
    (hc : ((d+1)*B*K+1)^r < (K+1)^(d+1)) :
    ∃ p : List ℤ, p.length = d+1 ∧ 0 < weight p ∧ weight p ≤ ((d:ℤ)+1)*K ∧
      ∀ t < N-d, applyAt p a t = 0 := by
  obtain ⟨p, hp, hB, ho⟩ := matrix_short_relation
    (hankel (fun t => (a t:ℚ)) (N-d) (d+1)) hr (fun i => hu i i.isLt) hc
  refine ⟨List.ofFn p, List.length_ofFn, ?_, ?_, ?_⟩
  · rw [weight_ofFn]; exact hp
  · rw [weight_ofFn]; push_cast at hB; exact hB
  · intro t ht
    have h : ∑ j, (p j:ℚ) * (a (t+j.val):ℚ) = 0 := ho ⟨t,ht⟩
    rw [applyAt_ofFn]
    exact_mod_cast h

theorem double_box (r B : ℕ) (hB : 0 < B) :
    let K := (2*r+1)*B
    ((2*r+1)*B*K+1)^r < (K+1)^(2*r+1) := by
  intro K
  change (K*K+1)^r < (K+1)^(2*r+1)
  have hp : 0 < K := by unfold K; positivity
  calc
    _ ≤ ((K+1)^2)^r := Nat.pow_le_pow_left (by nlinarith) r
    _ = (K+1)^(2*r) := (pow_mul _ 2 r).symm
    _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)

/-- Explicit specialization with width twice a bound for the central rank. -/
theorem double_rank_relation {N r B : ℕ} (a : ℕ → ℤ)
    (hd : 2*r < N) (hr : centralRank (fun t => (a t:ℚ)) N ≤ r)
    (hB : 0 < B)
    (hu : ∀ t < N-2*r, ∃ s : ℚ, ∃ u : Fin (2*r+1) → ℕ, (∀ j, u j ≤ B) ∧
      ∀ j, (a (t+j.val):ℚ) = s * u j) :
    ∃ p : List ℤ, p.length = 2*r+1 ∧ 0 < weight p ∧
      weight p ≤ (2*(r:ℤ)+1)^2*B ∧ ∀ t < N-2*r, applyAt p a t = 0 := by
  obtain ⟨p,h₁,h₂,h₃,h₄⟩ := hankel_short_relation a
    ((wordRank_le_central _ hd).trans hr) hu (double_box r B hB)
  refine ⟨p,h₁,h₂,h₃.trans_eq ?_,h₄⟩
  push_cast
  ring

end CollatzRank
