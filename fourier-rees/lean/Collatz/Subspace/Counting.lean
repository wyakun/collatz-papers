module

public import Collatz.Subspace.Segments
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Finset.Card

/-!
# A finite count of possible residues in a cycle segment

The bin width and the height margin are integers. All implied
constants and rounding in the asymptotic application can be put
in those two bounds. The conclusion counts distinct residues,
so repetition of paths with the same sum does not affect it.
-/

@[expose] public section

namespace Collatz.Subspace

open Finset

variable {I : Type*} {S : Finset I} {f g : I → ℤ} {L J : ℤ}

lemma same_bin {x y : ℤ} (hp : 0 < L) (h : x/L = y/L) : |x-y| < L := by
  have he : x - y = x % L - y % L := by
    rw [Int.emod_def,Int.emod_def,h]
    ring
  have h₁ := Int.emod_lt_of_pos x hp
  have h₂ := Int.emod_lt_of_pos y hp
  have h₃ := Int.emod_nonneg x hp.ne'
  have h₄ := Int.emod_nonneg y hp.ne'
  rw [he,abs_eq_max_neg]
  omega

lemma count_bins (hp : 0 < L) (h : ∀ i ∈ S, |g i| ≤ J*L)
    (he : ∀ i ∈ S, ∀ j ∈ S, |g i - g j| < L → f i = f j) :
    (S.image f).card ≤ (2*J+1).toNat := by
  classical
  let pick := fun x : ℤ => if hx : ∃ i ∈ S, g i / L = x then f hx.choose else 0
  have hh : (S.image f).card ≤ (Icc (-J) J).card := by
    apply card_le_card_of_surjOn pick
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine ⟨g i/L,?_,?_⟩
    · have h₁ := abs_le.mp (h i hi)
      apply mem_Icc.mpr
      refine ⟨(Int.le_ediv_iff_mul_le hp).mpr (by rw [neg_mul]; exact h₁.1),?_⟩
      have ht : g i / L < J+1 := (Int.ediv_lt_iff_lt_mul hp).mpr
        (by rw [add_mul,one_mul]; omega)
      omega
    have hx : ∃ j ∈ S, g j/L = g i/L := ⟨i,hi,rfl⟩
    rw [show pick (g i/L) = f hx.choose from dite_eq_left hx]
    exact he _ hx.choose_spec.1 _ hi (same_bin hp hx.choose_spec.2)
  rwa [Int.card_Icc,show J+1 - -J = 2*J+1 by ring] at hh

theorem count_zero_segment {B D F : ℤ} {u z' : I → ℤ}
    (hb : 0 < B) (hd : B.gcd D = 1)
    (he : ∀ i ∈ S, D*u i = -(B*z' i)) (hu : ∀ i ∈ S, |u i| ≤ J*B) :
    (S.image (fun i => u i % F)).card ≤ (2*J+1).toNat := by
  apply count_bins hb hu
  intro i hi j hj hh
  have heq := multiple_vanish (dvd_sub (zero_segment hd (he i hi))
    (zero_segment hd (he j hj))) hh
  rw [sub_eq_zero.mp heq]

theorem count_segment (ext : External.Schlickewei23) {r : ℕ} (hr : 0 < r) :
    ∃ T : ℤ, 0 < T ∧ ∀ (P A B D F L J : ℤ) (S : Finset I) (u z z' : I → ℤ),
      T < P → Opposite A B → F ∣ A → F.gcd D = 1 → 0 < D →
      0 < L → L ≤ B →
      (∀ i ∈ S, D*u i = A*z i - B*z' i) →
      (∀ i ∈ S, |D*u i| ≤ J*L) →
      (∀ i ∈ S, ∀ j ∈ S, P * |z i - z j| * L ≤ B ∧
        height (A*(z i-z j)) (B*(z' i-z' j)) ≤ P^r) →
      (S.image (fun i => u i % F)).card ≤ (2*J+1).toNat := by
  obtain ⟨T,hT,ht⟩ := segment_scale ext hr
  refine ⟨T,hT,?_⟩
  intro P A B D F L J S u z z' hp hc hf hd hD hl hb he hu hz
  have hP : 0 < P := hT.trans hp
  refine count_bins (g := fun i => D*u i) hl hu ?_
  intro i hi j hj hh
  have hh' : |D * (u i-u j)| < L := by rw [mul_sub]; exact hh
  have hi' := hz i hi j hj
  have hn : 0 ≤ P * |z i-z j| := by positivity
  symm
  apply Int.modEq_of_dvd
  refine ht P A B D F (u i-u j) (z i-z j) (z' i-z' j) hp hc hf hd hD ?_
    (hh'.trans_le hb) ?_ ?_ hi'.2
  · linarith only [he i hi,he j hj]
  · exact (le_mul_of_one_le_right hn (by omega : 1 ≤ L)).trans hi'.1
  exact (mul_le_mul_of_nonneg_left hh'.le hn).trans hi'.1

end Collatz.Subspace
