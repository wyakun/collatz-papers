module
public import Crossings.Survivors

/-! The affine extension along the prescribed integer parities.
In particular the rational input need not have those parities. -/
@[expose] public section
noncomputable section
namespace Crossings
open Function Filter Set

/-- Rational trajectories with an arbitrary deviation u at time zero. -/
def along (x : ℕ) (u : ℚ) (i : ℕ) : ℚ :=
  step^[i] x + (3:ℚ)^ones (word i x) * u / 2^i

theorem along_surjective (x i : ℕ) : Surjective (fun u => along x u i) := by
  intro z
  refine ⟨(z-step^[i] x)*2^i / (3:ℚ)^ones (word i x), ?_⟩
  unfold along
  field_simp
  ring

theorem along_word (x : ℕ) (u : ℚ) (i d : ℕ) :
    (2:ℚ)^d * along x u (i+d) =
      3^ones (word d (step^[i] x)) * along x u i + intercept d (word d (step^[i] x)) := by
  have h : (2:ℚ)^d * step^[d] (step^[i] x) =
      3^ones (word d (step^[i] x)) * step^[i] x + intercept d (word d (step^[i] x)) := by
    exact_mod_cast affine_word d (step^[i] x)
  unfold along
  rw [split_ones, show step^[i+d] x = step^[d] (step^[i] x) by
    rw [Nat.add_comm, iterate_add_apply], pow_add, pow_add, mul_add, h]
  field_simp
  ring

theorem along_step (x : ℕ) (u : ℚ) (i : ℕ) :
    2 * along x u (i+1) = (3:ℚ)^(step^[i] x%2) * along x u i + (step^[i] x%2 : ℕ) := by
  have h := along_word x u i 1
  have a (t : ℕ) : ones (word 1 t) = t%2 := by rw [ones_succ]; simp [ones]
  have b (t : ℕ) : intercept 1 (word 1 t) = t%2 := by
    rw [intercept, tail_word, intercept]
    simp [ones,word]
  simpa only [a, b, pow_one] using h

theorem size_fraction {r : ℚ} {a b : ℤ} (hb : b ≠ 0) (h : r = (a:ℚ)/b) :
    ratSize r ≤ max a.natAbs b.natAbs := by
  rw [← Rat.divInt_eq_div] at h
  obtain ⟨c,ha,hc⟩ := Rat.num_den_mk hb h
  have cp : 0 < c.natAbs := by
    have : c ≠ 0 := by intro he; simp [he] at hc; contradiction
    omega
  unfold ratSize
  rw [ha, hc, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact max_le_max (Nat.le_mul_of_pos_left _ cp) (Nat.le_mul_of_pos_left _ cp)

theorem size_step {r s : ℚ} {a b d : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 3)
    (hb : b ≤ 1) (hd : 1 ≤ d) (hd' : d ≤ 3)
    (h : (d:ℚ)*s = a*r + b) :
    ratSize s ≤ 4*ratSize r ∧ ratSize r ≤ 4*ratSize s := by
  have hr : (0:ℚ) < r.den := by exact_mod_cast r.den_pos
  have hs : (0:ℚ) < s.den := by exact_mod_cast s.den_pos
  have pa : (0:ℚ) < a := by exact_mod_cast ha
  have pd : (0:ℚ) < d := by exact_mod_cast hd
  have le1 (z : ℚ) (k : ℕ) (u : k ≤ 3) : k*z.num.natAbs + b*z.den ≤ 4*ratSize z := by
    have t := Nat.mul_le_mul_right z.num.natAbs u
    have v := Nat.mul_le_mul_right z.den hb
    unfold ratSize
    omega
  constructor
  · refine (size_fraction (a := (a:ℤ)*r.num + (b:ℤ)*r.den)
      (b := (d:ℤ)*r.den) (by positivity) ?_).trans ?_
    · push_cast
      field_simp
      rw [← Rat.mul_den_eq_num r]
      linear_combination (r.den:ℚ)*h
    · have t := Int.natAbs_add_le ((a:ℤ)*r.num) ((b:ℤ)*r.den)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at t ⊢
      exact max_le (t.trans (le1 _ _ ha')) (by
        have := Nat.mul_le_mul_right r.den hd'; unfold ratSize; omega)
  · refine (size_fraction (a := (d:ℤ)*s.num - (b:ℤ)*s.den)
      (b := (a:ℤ)*s.den) (by positivity) ?_).trans ?_
    · push_cast
      field_simp
      rw [← Rat.mul_den_eq_num s]
      linear_combination -(s.den:ℚ)*h
    · have t := Int.natAbs_sub_le ((d:ℤ)*s.num) ((b:ℤ)*s.den)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at t ⊢
      exact max_le (t.trans (le1 _ _ hd')) (by
        have := Nat.mul_le_mul_right s.den ha'; unfold ratSize; omega)

theorem along_size (x : ℕ) (u : ℚ) (i j : ℕ) :
    ratSize (along x u i) ≤ 4^(i-j+(j-i))*ratSize (along x u j) := by
  have aux (a b : ℕ) (h : a ≤ b) :
      ratSize (along x u a) ≤ 4^(b-a)*ratSize (along x u b) ∧
      ratSize (along x u b) ≤ 4^(b-a)*ratSize (along x u a) := by
    induction b, h using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have odd : 1 ≤ 3^(step^[b] x%2) ∧ 3^(step^[b] x%2) ≤ 3 := by
        rcases (show step^[b] x%2 = 0 ∨ step^[b] x%2 = 1 by omega) with h|h <;> simp [h]
      have hs := size_step odd.1 odd.2 (show step^[b] x%2 ≤ 1 by omega)
        (by decide : 1 ≤ 2) (by decide) (by exact_mod_cast along_step x u b :
          ((2:ℕ):ℚ)*along x u (b+1) = _)
      rw [show b+1-a = b-a+1 by omega, pow_succ]
      constructor
      · exact ih.1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hs.2)
      · exact hs.1.trans (by rw [mul_comm _ 4, mul_assoc]; exact Nat.mul_le_mul_left _ ih.2)
  rcases le_total i j with h|h
  · simpa [Nat.sub_eq_zero_of_le h] using (aux i j h).1
  · simpa [Nat.sub_eq_zero_of_le h] using (aux j i h).2

def Tiny (U : Filter ℕ) (r : ℕ → ℚ) : Prop :=
  ∀ k, ∀ᶠ n in U, ratSize (r n) < cap k n

theorem tiny_move {U : Filter ℕ} (inf : U ≤ atTop) {x i j : ℕ → ℕ} {u : ℕ → ℚ}
    {C : ℕ} (dist : ∀ᶠ n in U, i n-j n+(j n-i n) ≤ C)
    (small : Tiny U (fun n => along (x n) (u n) (j n))) :
    Tiny U (fun n => along (x n) (u n) (i n)) := by
  intro k
  filter_upwards [dist,small (k+1),(cap_large (k+1) (4^C)).filter_mono inf,
    (eventually_ge_atTop (k+1)).filter_mono inf] with n hn hs hc hk
  have le := (Nat.pow_le_pow_right (by decide : 0 < 4) hn).trans hc.le
  have bound := Nat.mul_le_mul le hs.le
  exact (along_size _ _ _ _).trans_lt (bound.trans_lt
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (cap_fit (by decide : 1 < 2) (Nat.lt_succ_self k) hk)))

end Crossings
