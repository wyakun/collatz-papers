module

public import Collatz.Rees.Projection

/-!
# Indexing each pair of residues by a single box on the circle
-/

@[expose] public section

namespace Collatz.Rees

noncomputable section

lemma residue_index {n m : ℕ} (hm : 0 < m) (co : n.Coprime m) (a : ℕ) :
    ∃ t, a + n*t ≡ 0 [MOD m] := by
  let b := Nat.chineseRemainder co 0 (back 0 a m)
  obtain ⟨t,he⟩ := Nat.modEq_zero_iff_dvd.mp b.property.1
  refine ⟨t,?_⟩
  rw [← he,add_comm,back_iff hm]
  exact b.property.2

lemma index_eq {n m a t x : ℕ} (he : a + n*t ≡ 0 [MOD m]) :
    x ≡ a [MOD m] ↔ m ∣ x + n*t := by
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => (h.add_right _).trans he,fun h => (h.trans he.symm).add_right_cancel' _⟩

theorem box_exists (s S h p a b : ℕ) :
    ∃ t < K h p, ∀ G : Schedule, G.E s = S →
      (G.event s h p a b ↔ G.center s h p = t) := by
  obtain ⟨r,hr⟩ := residue_index (M_pos h) (coprime S h) a
  obtain ⟨q,hq⟩ := residue_index (N_pos p) (coprime p s).symm b
  let t := Nat.chineseRemainder (coprime p h).symm r q
  have ht : t.val < K h p :=
    Nat.chineseRemainder_lt_mul _ _ _ (M_pos _).ne' (N_pos _).ne'
  have hx := ((t.property.1.mul_left (N S)).add_left a).trans hr
  have hy := ((t.property.2.mul_left (M s)).add_left b).trans hq
  refine ⟨t.val,ht,?_⟩
  intro G hG
  rw [Schedule.event,index_eq hx,index_eq hy,← hG,Schedule.center_iff]
  exact ⟨fun he => (he.eq_of_lt_of_lt ht (G.center_lt s h p)).symm,fun he => by rw [he]⟩

lemma part_of_box {k r t : ℕ} {x : ℝ} (hk : 0 < (k:ℝ)) (hx : 0 ≤ x) (ht : x < 1) :
    (r=t) ↔ (t:ℝ)/k ≤ (r+x)/k ∧ (r+x)/k < t/k + 1/(k:ℝ) := by
  rw [← add_div,div_le_div_iff_of_pos_right hk,div_lt_div_iff_of_pos_right hk]
  constructor
  · rintro rfl
    constructor <;> linarith
  rintro ⟨h₁,h₂⟩
  have hr : r < t+1 := by exact_mod_cast (show (r:ℝ) < t+1 by linarith)
  have hl : t < r+1 := by exact_mod_cast (show (t:ℝ) < r+1 by linarith)
  omega

end

end Collatz.Rees
