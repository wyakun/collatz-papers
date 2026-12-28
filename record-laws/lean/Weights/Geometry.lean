module

public import Weights.Packed

/-! The maximum over a child interval has at most two neighbouring
grid candidates. At the upper boundary it has just the tail candidate.
No enumeration over cells or residue classes is needed here. -/

@[expose] public section

namespace Collatz.Weights
namespace Grid

open Finset Function B2
open scoped Classical

noncomputable section

variable {n y k i r a : ℕ}

def increment (i : ℕ) : ℕ := 2^(i/128)

def hits (i a : ℕ) : Finset ℕ :=
  (range 1152).filter fun j =>
    mesh j*2^a < wall (i+1) ∧ wall i < mesh (j+1)*2^a

lemma mesh_succ (i : ℕ) : mesh (i+1) = mesh i + increment i := by
  unfold mesh increment
  by_cases h : i%128 = 127
  · rw [h,show (i+1)%128=0 by omega,show (i+1)/128=i/128+1 by omega,pow_succ]
    omega
  rw [show (i+1)/128=i/128 by omega,show (i+1)%128=i%128+1 by omega]
  ring

lemma wall_succ (i : ℕ) : wall (i+1) = wall i + 3*increment i := by
  unfold wall
  rw [mesh_succ]
  omega

lemma wall_dvd (hi : i < 1152) : increment i ∣ wall i := by
  apply Nat.dvd_add
  · exact dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _
  · exact pow_dvd_pow 2 (show i/128 ≤ 9 by omega)

lemma wall_size (i : ℕ) : 384*increment i ≤ wall i := by
  have h : 128*increment i ≤ mesh i :=
    Nat.mul_le_mul_right _ (by omega : 128 ≤ 128+i%128)
  unfold wall
  omega

lemma big_step {j : ℕ} (h : wall i < mesh j*2^a) :
    2*increment i ≤ increment j*2^a ∧ increment i ∣ mesh j*2^a := by
  have e : i/128 < j/128+a := by
    by_contra! he
    have u : (128 + j%128) * 2^(j/128+a) ≤ 256 * increment i :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) he)
    rw [pow_add,← Nat.mul_assoc] at u
    have v := wall_size i
    unfold mesh at h
    omega
  unfold increment mesh
  rw [Nat.mul_assoc,← pow_add,mul_comm 2 (2^(i/128)),← pow_succ]
  exact ⟨Nat.pow_le_pow_right (by decide) e,dvd_mul_of_dvd_right (pow_dvd_pow 2 e.le) _⟩

lemma hits_close {j l : ℕ} (hi : i < 1152) (hj : j ∈ hits i a) (hl : l ∈ hits i a) :
    l ≤ j + 1 := by
  by_contra! he
  have h := (mem_filter.mp hj).2.2
  obtain ⟨b,d⟩ := big_step h
  have g := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub d (wall_dvd hi))
  have u : mesh (j+1+1)*2^a < wall (i+1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (mesh_mono.monotone he)) (mem_filter.mp hl).2.1
  rw [mesh_succ (j+1),Nat.add_mul,wall_succ] at u
  omega

lemma hits_two (hi : i < 1152) (a : ℕ) : (hits i a).card ≤ 2 := by
  rcases (hits i a).eq_empty_or_nonempty with h|h
  · simp [h]
  have hsub : hits i a ⊆ Icc ((hits i a).min' h) ((hits i a).min' h+1) := by
    intro j hj
    exact mem_Icc.mpr ⟨min'_le _ _ hj,hits_close hi (min'_mem _ h) hj⟩
  apply le_trans (card_le_card hsub)
  rw [Nat.card_Icc]
  omega

lemma wall_mono : StrictMono wall := by
  intro i j h
  have := mesh_mono h
  unfold wall
  omega

lemma above_edge (hi : i < 1152) (ha : 0 < a) :
    128 * divAt a < wall (i+1) ↔ a = 1 ∧ 1066 ≤ i := by
  constructor
  · intro h
    have u : wall (i+1) ≤ wall 1152 := wall_mono.monotone hi
    have s : wall 1152 ≤ 128 * divAt 2 := by decide
    have t : 128 * divAt 1 = wall 1066 := by decide
    by_cases h' : a = 1
    · rw [h',t] at h
      have := wall_mono.lt_iff_lt.mp h
      omega
    have g : 128 * divAt 2 ≤ 128 * divAt a :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  · rintro ⟨rfl,h⟩
    rw [show 128 * divAt 1 = wall 1066 by decide]
    exact wall_mono (by omega)

lemma hits_empty_above (hi : i < 1152) (ha : 0 < a) (ht : 128 * divAt a < wall (i+1)) :
    hits i a = ∅ := by
  obtain ⟨rfl,h⟩ := (above_edge hi ha).mp ht
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨u,_,v⟩ := mem_filter.mp hj
  have b : mesh (j+1)*2^1 ≤ mesh 1152*2^1 :=
    Nat.mul_le_mul_right _ (mesh_mono.monotone (mem_range.mp u))
  have g : mesh 1152*2^1 = wall 1066 := by decide
  exact (not_lt_of_ge (b.trans (g.le.trans (wall_mono.monotone h)))) v

lemma take_hits (f : ℕ → ℕ) (i a : ℕ) :
    ((range 1152).sup fun j =>
      if mesh j*2^a < wall (i+1) ∧ wall i < mesh (j+1)*2^a then f j else 0) =
    (hits i a).sup f := by
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    split
    · rename_i h
      exact Finset.le_sup (mem_filter.mpr ⟨hj,h⟩)
    exact Nat.zero_le _
  refine Finset.sup_le fun j hj => ?_
  obtain ⟨u,v⟩ := mem_filter.mp hj
  apply le_trans _ (Finset.le_sup u)
  simp [v]

theorem bound_hits (hi : i < 1152) (v : Table) (r k : ℕ) :
    boundAt v (i+1) r k =
    if active (i+1) r k then
      if k = 0 ∧ 1066 ≤ i then tip (i+1) (k+1) else
        (hits i (k+1)).sup fun j => readV v (j+1) (target r k % mod12)
    else 0 := by
  simp only [boundAt, Nat.add_sub_cancel,active,threshold]
  rw [take_hits (fun j => readV v (j+1) (target r k % mod12))]
  by_cases h : k = 0 ∧ 1066 ≤ i
  · have ht := (above_edge hi (Nat.succ_pos k)).mpr (by omega)
    rw [ite_eq_left h, hits_empty_above hi (Nat.succ_pos k) ht]
    simp
    split <;> simp_all
  have ht : ¬128 * divAt (k+1) < wall (i+1) := fun u => by
    have := (above_edge hi (Nat.succ_pos k)).mp u
    omega
  simp [h,tip,ht]

end
end Grid
end Collatz.Weights
