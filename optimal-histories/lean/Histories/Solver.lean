module

public import Histories.ClockBound
public import Histories.IntegerRow
public import Histories.BitCount

/-! Integer reconstruction of the unrestricted table. Every accepted bid comes from a path, and every strict improvement is included. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {p q : ℕ}

def scaled (n y : ℕ) := (2:ℝ)^(3*n) * ((y:ℝ)-table n y)

lemma clock_mono (x : ℕ) : Monotone (oddCount x) :=
  monotone_nat_of_le_succ fun k => by rw [oddCount]; omega

lemma clock_exact (hx : x%2 = 1) (hy : y%2 = 1) :
    traceClock s x = (y,k) ↔ U^[k] x = y ∧ dur k x = s := by
  rw [trace_spec,Prod.mk.injEq]
  obtain ⟨ht,hc⟩ := clock hx k
  constructor
  · rintro ⟨hu,he⟩
    have h : dur k x = s := by
      rcases lt_trichotomy (dur k x) s with h|h|h
      · have hm := clock_mono x (show dur k x+1 ≤ s from h)
        rw [oddCount,hc,ht,odd_iter hx,he] at hm
        omega
      · exact h
      have hm := clock_mono x (show s+1 ≤ dur k x from h)
      rw [oddCount,hc,he,hu,hy] at hm
      omega
    rw [← h] at hu
    exact ⟨ht.symm.trans hu,h⟩
  rintro ⟨h,rfl⟩
  exact ⟨ht.trans h,hc⟩

lemma scaled_price (hs : dur n x ≤ 3*n) :
    (price n x (dur n x):ℝ) = 2^(3*n) * (gain n x*x) := by
  have he : (2:ℝ)^(3*n-dur n x) * 2^dur n x = 2^(3*n) := by
    rw [← pow_add,Nat.sub_add_cancel hs]
  rw [price,gain]
  push_cast
  field_simp
  linear_combination (x:ℝ) * he

lemma guess_winner (hp : (p:ℝ) = scaled k y) (hw : Win (k+1) x) (he : U^[k+1] x = y) :
    guess k p (dur (k+1) x) = x := by
  obtain ⟨hl,hu⟩ := record_strip hw he
  have hh : (2:ℝ)^dur (k+1) x * p / (3^(k+1) * 2^(3*k)) =
      2^dur (k+1) x * ((y:ℝ)-table k y)/3^(k+1) := by
    rw [hp,scaled]; field_simp
  rw [← hh] at hl hu
  have hh' : (2:ℝ)^dur (k+1) x * p / (3^(k+1) * 2^(3*k)) < x+1 := by
    linarith only [hu]
  apply Nat.div_eq_of_lt_le
  · exact_mod_cast ((lt_div_iff₀ (by positivity)).mp hl).le
  exact_mod_cast (div_lt_iff₀ (by positivity)).mp hh'

lemma scaled_old (hy : y%2 = 1) (hp : (p:ℝ) = scaled k y) :
    scaled (k+1) y ≤ ((8*p:ℕ):ℝ) := by
  push_cast
  rw [hp,scaled,scaled,Nat.mul_succ,pow_add]
  have h := mul_le_mul_of_nonneg_left (table_mono hy (Nat.le_succ k))
    (by positivity : (0:ℝ) ≤ 2^(3*k))
  linarith only [h]

lemma bid_safe (hy : y%2 = 1) (hp : (p:ℝ) = scaled k y) (hs : s < 3*(k+1)) :
    scaled (k+1) y ≤ (bid k y p s:ℝ) := by
  dsimp only [bid]
  split
  · rename_i h
    let x := guess k p s
    obtain ⟨hx,ht⟩ := h
    obtain ⟨he,hd⟩ := (clock_exact hx hy).mp ht
    have hh := (actual hx (k+1)).le_table le_rfl
    have hle : dur (k+1) x ≤ 3*(k+1) := hd.trans_le hs.le
    have h' := scaled_price hle
    rw [hd] at h'
    rw [h',scaled,← he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [bias] at hh
    unfold x
    linarith only [hh]
  exact scaled_old hy hp

theorem trial_safe (hy : y%2 = 1) (hp : (p:ℝ) = scaled k y) (hq : q ∈ trials k y p) :
    scaled (k+1) y ≤ (q:ℝ) := by
  rcases mem_insert.mp hq with h|h
  · rw [h]; exact scaled_old hy hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact bid_safe hy hp (by have := mem_range.mp ha; omega)

lemma winning_bid (hy : y%2 = 1) (hp : (p:ℝ) = scaled k y)
    (hw : Win (k+1) x) (he : U^[k+1] x = y) :
    price (k+1) x (dur (k+1) x) ∈ trials k y p ∧
      (price (k+1) x (dur (k+1) x):ℝ) = scaled (k+1) y := by
  obtain ⟨_,hs,hs'⟩ := duration_bound hw
  constructor
  · apply mem_insert_of_mem
    apply mem_image.mpr
    refine ⟨dur (k+1) x-(k+1),mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le hs]
    dsimp only [bid]
    rw [guess_winner hp hw he,ite_eq_left
      (show x%2=1 ∧ traceClock (dur (k+1) x) x = (y,k+1) from
        ⟨hw.1,(clock_exact hw.1 hy).mpr ⟨he,rfl⟩⟩)]
  rw [scaled_price hs'.le,scaled,← he,residual_eq hw]

theorem next_exact (hy : y%2 = 1) (hp : (p:ℝ) = scaled k y) :
    (nextRow k y p:ℝ) = scaled (k+1) y := by
  apply le_antisymm _ (trial_safe hy hp (min'_mem _ _))
  by_cases h : table k y < table (k+1) y
  · have ht : 0 < inc (k+1) y := by
      rw [inc_pos_iff hy,jump,Nat.add_sub_cancel,sub_pos]; exact h
    obtain ⟨x,hw,he⟩ := row_exists hy ht
    obtain ⟨hq,hq'⟩ := winning_bid hy hp hw he
    rw [← hq']
    exact Nat.cast_le.mpr (min'_le _ _ hq)
  have he := le_antisymm (not_lt.mp h) (table_mono hy (Nat.le_succ k))
  apply le_trans (Nat.cast_le.mpr (show nextRow k y p ≤ 8*p from
    min'_le _ _ (mem_insert_self _ _)))
  push_cast
  rw [hp,scaled,scaled,Nat.mul_succ,pow_add,he]
  exact le_of_eq (by ring)

theorem row_exact (hy : y%2 = 1) (n : ℕ) :
    (row n y : ℝ) = 2^(3*n) * ((y:ℝ)-table n y) := by
  induction n with
  | zero => simp [row,table]
  | succ n ih => rw [row]; exact next_exact hy ih

theorem row_increase (hy : y%2 = 1) (k : ℕ) :
    row (k+1) y < 8*row k y ↔ 0 < inc (k+1) y := by
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_mul, row_exact hy,row_exact hy,
    inc_pos_iff hy,jump,Nat.add_sub_cancel,sub_pos,Nat.mul_succ,pow_add]
  norm_num
  rw [show (2:ℝ)^(3*k)*8*((y:ℝ)-table (k+1) y) =
    8*(2^(3*k)*((y:ℝ)-table (k+1) y)) by ring]
  simp only [mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 8),
    mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 2^(3*k)),sub_lt_sub_iff_left]

end
end Collatz.Histories
