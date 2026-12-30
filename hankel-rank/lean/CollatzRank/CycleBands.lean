module

public import CollatzRank.BinaryMoment
public import CollatzRank.Differences

/-! A uniform reciprocal estimate on a least cycle. Shifting the sum
costs no boundary terms on a full period. -/

@[expose] public section
namespace CollatzRank
open Finset
noncomputable section

def DistinctPath (x : ℤ) (N : ℕ) : Prop :=
  ∀ i < N, ∀ j < N, orbit x i = orbit x j → i = j

private lemma threshold_cost {l a : ℕ} (h : (2:ℤ)^l ≤ 3^a) :
    (20/13:ℝ)^l ≤ 2^a := by
  have h' : 5*l ≤ 8*a := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp
    rw [Nat.mul_comm 5, pow_mul, pow_mul]
    apply (pow_le_pow_left₀ (by positivity) h 5).trans
    rw [← pow_mul, Nat.mul_comm a, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) a
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 8 ≠ 0 by decide)).mp
  rw [← pow_mul, Nat.mul_comm l 8, pow_mul, ← pow_mul (2:ℝ) a 8, Nat.mul_comm a 8]
  apply le_trans (b := ((2:ℝ)^5)^l) (pow_le_pow_left₀ (by positivity) (by norm_num) l)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) h'

def lowFlag (x : ℤ) (l i : ℕ) : ℝ := if orbit x i < 2^l then 1 else 0

def rareCost (x : ℤ) (l i : ℕ) : ℝ :=
  if orbit x i < 2^(l+1) then (2:ℝ)^oddCount (orbit x i) (l+1) / (20/13)^l else 0

private lemma flag_step {x : ℤ} (hx : 0 < x) (l i : ℕ) :
    lowFlag x (l+1) i ≤ lowFlag x l ((l+1)+i) + rareCost x l i := by
  unfold lowFlag rareCost
  rw [Nat.add_comm (l+1) i, orbit_add]
  by_cases hs : orbit x i < 2^(l+1)
  · rw [ite_eq_left hs, ite_eq_left hs]
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      rw [zero_add, le_div_iff₀ (by positivity), one_mul]
      exact threshold_cost ((le_of_not_gt h).trans
        (binary_remainder_bounds (orbit_pos hx i).le hs).2.le)
  · rw [ite_eq_right hs, ite_eq_right hs]
    split <;> norm_num

private lemma rare_total {x : ℤ} (hx : 0 < x) {N : ℕ} (hd : DistinctPath x N) (l : ℕ) :
    ∑ i ∈ range N, rareCost x l i ≤ 3*(39/20:ℝ)^l := by
  let w (j : ℕ) := (2:ℝ)^oddCount j (l+1) / (20/13)^l
  have hsum : ∑ j ∈ range (2^(l+1)), w j = 3*(39/20:ℝ)^l := by
    unfold w
    rw [← Finset.sum_div, odd_count_moment, pow_succ, mul_comm, mul_div_assoc,
        ← div_pow]
    norm_num
  let s := (range N).filter (fun i => orbit x i < 2^(l+1))
  let f := fun i => (orbit x i).toNat
  have hf (i : ℕ) : (↑(f i):ℤ) = orbit x i := Int.toNat_of_nonneg (orbit_pos hx i).le
  have hsame : ∑ i ∈ range N, rareCost x l i = ∑ i ∈ s, w (f i) := by
    unfold s
    rw [sum_filter]
    simp only [rareCost, w, hf]
  rw [hsame, ← hsum]
  refine sum_le_sum_of_injOn f ?_ ?_ (fun i _ => le_rfl) (fun _ _ _ => by unfold w; positivity)
  · intro i hi j hj hij
    exact hd i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1)
      (by rw [← hf, ← hf j, hij])
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    apply mem_range.mpr
    have h := (mem_filter.mp hi).2
    rw [← hf i] at h
    exact_mod_cast h

private lemma shift_full {f : ℕ → ℝ} {p : ℕ} (h : ∀ i, f (p+i) = f i) (j : ℕ) :
    ∑ i ∈ range p, f (j+i) = ∑ i ∈ range p, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := sum_range_succ' (fun i => f (j+i)) p
    rw [sum_range_succ, ih, show j+p = p+j by omega,h j] at he
    simp only [add_zero] at he
    simp_rw [show ∀ i : ℕ, j+1+i = j+(i+1) by intro i; omega]
    exact (add_right_cancel he).symm

theorem cycle_band {x : ℤ} (hx : 0 < x) {N : ℕ} (hd : DistinctPath x N)
    (hp : PeriodFrom x 0 N) (l : ℕ) :
    (∑ i ∈ range N, lowFlag x (l+1) i) - (∑ i ∈ range N, lowFlag x l i)
      ≤ 3*(39/20:ℝ)^l := by
  have hh (i : ℕ) : lowFlag x l (N+i) = lowFlag x l i := by
    have he : orbit x (N+i) = orbit x i := by simpa only [zero_add] using hp i
    unfold lowFlag
    rw [he]
  have hh' := sum_le_sum (s := range N) (fun i _ => flag_step hx l i)
  rw [sum_add_distrib, shift_full hh (l+1)] at hh'
  linarith [rare_total hx hd l]

def reciprocalTail (l : ℕ) : ℝ :=
  120*(39/40:ℝ)^l

private lemma tail_step (l : ℕ) :
    (3*(39/20:ℝ)^l) / 2^l = reciprocalTail l - reciprocalTail (l+1) := by
  unfold reciprocalTail
  rw [pow_succ]
  rw [show (39/40:ℝ)^l = (39/20:ℝ)^l / 2^l by rw [← div_pow]; norm_num]
  field_simp
  ring

def reciprocalBelow (x : ℤ) (N l : ℕ) : ℝ :=
  ∑ i ∈ range N, lowFlag x l i / (orbit x i:ℝ)

theorem reciprocal_decrease {x : ℤ} (hx : 0 < x) {N : ℕ} (hd : DistinctPath x N) (hp : PeriodFrom x 0 N) (l : ℕ) :
    reciprocalBelow x N (l+1) + reciprocalTail (l+1) ≤
      reciprocalBelow x N l + reciprocalTail l := by
  suffices reciprocalBelow x N (l+1) - reciprocalBelow x N l ≤
      reciprocalTail l - reciprocalTail (l+1) by linarith
  rw [← tail_step]
  refine le_trans ?_ (div_le_div_of_nonneg_right (cycle_band hx hd hp l) (by positivity))
  unfold reciprocalBelow
  rw [← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  apply sum_le_sum
  intro i _
  rw [← sub_div]
  unfold lowFlag
  have hn := orbit_pos hx i
  have h₂ : (0:ℤ) < 2^l := by positivity
  by_cases h : orbit x i < 2^l
  · rw [ite_eq_left h, ite_eq_left (show orbit x i < 2^(l+1) by rw [pow_succ]; omega)]
    simp
  · rw [ite_eq_right h]
    have hle : (2:ℝ)^l ≤ orbit x i := by exact_mod_cast (le_of_not_gt h)
    apply div_le_div_of_nonneg_left _ (by positivity) hle
    split <;> norm_num

theorem reciprocal_tail_bound {x : ℤ} (hx : 0 < x) {N : ℕ} (hd : DistinctPath x N) (hp : PeriodFrom x 0 N) (k : ℕ) :
    (∑ i ∈ range N, if 2^k ≤ orbit x i then 1/(orbit x i:ℝ) else 0) ≤ reciprocalTail k := by
  let L := k + (3^N * (x+1)).toNat
  have hL (i : ℕ) (hi : i ∈ range N) : orbit x i < 2^L := by
    have hu : orbit x i ≤ 3^N * (x+1) := calc
      _ ≤ 2^i*(orbit x i+1) := by
        have h := orbit_pos hx i
        nlinarith [show (1:ℤ) ≤ 2^i by exact one_le_pow₀ (by decide)]
      _ ≤ 3^i*(x+1) := orbit_growth hx i
      _ ≤ 3^N*(x+1) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le) (by omega)
    have h' : (L:ℤ) < 2^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L))
    have hb : 3^N * (x+1) ≤ (L:ℤ) := by unfold L; omega
    exact lt_of_le_of_lt (hu.trans hb) h'
  have hm : Antitone (fun l => reciprocalBelow x N l + reciprocalTail l) :=
    antitone_nat_of_succ_le (reciprocal_decrease hx hd hp)
  have h := hm (show k ≤ L by unfold L; omega)
  have hpos : 0 ≤ reciprocalTail L := by unfold reciprocalTail; positivity
  have he : (∑ i ∈ range N, if 2^k ≤ orbit x i then 1/(orbit x i:ℝ) else 0) =
      reciprocalBelow x N L - reciprocalBelow x N k := by
    unfold reciprocalBelow
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    unfold lowFlag
    rw [ite_eq_left (hL i hi)]
    by_cases hk : 2^k ≤ orbit x i
    · simp [hk, not_lt.mpr hk]
    · simp [hk, lt_of_not_ge hk]
  rw [he]
  linarith

theorem reciprocal_sum_bound {x : ℤ} (hx : 0 < x) {N : ℕ} (hd : DistinctPath x N) (hp : PeriodFrom x 0 N) :
    (∑ i ∈ range N, 1/(orbit x i:ℝ)) ≤ 120 := by
  have h (i : ℕ) : 1 ≤ orbit x i := orbit_pos hx i
  have ht : reciprocalTail 0 = 120 := by norm_num [reciprocalTail]
  simpa [ht, h] using reciprocal_tail_bound hx hd hp 0

theorem FirstReturn.distinct_path {x : ℤ} {a p : ℕ} (hf : FirstReturn x a p) :
    DistinctPath (orbit x a) p := by
  have lt (i j : ℕ) (hij : i < j) (hj : j < p) :
      orbit (orbit x a) j ≠ orbit (orbit x a) i := by
    rw [← orbit_add,← orbit_add,show a+j = a+i+(j-i) by omega]
    exact hf.distinct _ (by omega) (by omega)
  intro i hi j hj he
  rcases lt_trichotomy i j with hh|hh|hh
  · exact (lt i j hh hj he.symm).elim
  · exact hh
  · exact (lt j i hh hi he).elim

theorem FirstReturn.on_cycle {x : ℤ} {a p : ℕ} (hf : FirstReturn x a p) :
    PeriodFrom (orbit x a) 0 p := by
  intro i
  rw [zero_add,zero_add,← orbit_add,← orbit_add,← Nat.add_assoc,hf.period]

end
end CollatzRank
