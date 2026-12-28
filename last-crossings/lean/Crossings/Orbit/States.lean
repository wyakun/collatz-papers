module
public import Crossings.Arithmetic.Transfer
public import Crossings.Finite.Prefix
public import Crossings.Geometry.Intercept
public import Crossings.Frequency

/-! Arithmetic of the state, slope, and intercept along a window. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External


def two : Pr := ⟨2,Nat.prime_two⟩
def three : Pr := ⟨3,Nat.prime_three⟩
abbrev v2 : Place := some two
abbrev v3 : Place := some three
def corePrimes : Finset Pr := {two,three}

theorem primes_ne : two ≠ three := by
  intro e
  exact (by decide : (2:ℕ) ≠ 3) (congrArg Subtype.val e)

namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)

theorem w_nat {y : s.L} {a : ℕ → ℕ} (hy : seq U (fun n => (a n:ℚ)) = y.val) (p : Pr) :
    0 ≤ s.w (some p) y := by
  apply neg_nonpos.mp
  exact (s.w_spec' (some p) (x := y) hy).le (s.rate_const 0)
    (Eventually.of_forall fun n => lv_nat _ _)

theorem w_inf_nat {y : s.L} {a : ℕ → ℕ} (hy : seq U (fun n => (a n:ℚ)) = y.val) :
    s.w none y = -s.h y := by
  have h := s.w_spec' none (x := y) hy
  have g := s.h_spec' (x := y) hy
  simp only [lv_nat_inf] at h
  have e := h.unique (g.congr (y := fun n => log (a n:ℝ))
    (Eventually.of_forall fun _ => ht_nat _))
  exact neg_eq_iff_eq_neg.mp e

theorem nat_integral {y : s.L} {a : ℕ → ℕ} (hy : seq U (fun n => (a n:ℚ)) = y.val) :
    y ∈ s.O := by
  have b : s.E {none} y = 0 := by
    rw [E,Finset.sum_singleton,s.w_inf_nat hy,neg_neg,max_eq_left (s.h_nonneg _),sub_self]
  exact (s.mem_O _).mpr (le_antisymm ((s.e_le_E _ _).trans_eq b) (s.e_nonneg _))

theorem e_nat_bound {y : s.L} {a : ℕ → ℕ} (hy : seq U (fun n => (a n:ℚ)) = y.val) :
    s.w v2 y + s.e y⁻¹ ≤ s.h y := by
  have a := s.e_le_E {none,v2} y⁻¹
  rw [s.E_inv,E,Finset.sum_insert (by simp [v2]),Finset.sum_singleton,
    Finset.sum_insert (by simp [v2]),Finset.sum_singleton,s.w_inf_nat hy,
    neg_neg,max_eq_left (s.h_nonneg _),max_eq_right (neg_nonpos.mpr (s.w_nat hy two))] at a
  linarith

end Scale
end Crossings.Arithmetic

namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real
open scoped Topology
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)

def scale : Scale U := ⟨H,W.grow⟩

abbrev Within (U : Ultrafilter ℕ) (J i : ℕ → ℕ) := ∀ᶠ n in (U : Filter ℕ), i n ≤ J n

variable {i j : ℕ → ℕ} {t u : ℝ}

theorem at_date (t : ℝ) : Within U J (W.date t) :=
  Eventually.of_forall (W.date_le t)

theorem at_I (h : ℝ) : Within U J (W.I h) :=
  Eventually.of_forall (W.I_le h)

theorem state_mem (hi : Within U J i) :
    seq U (fun n => (step^[i n] (x n) : ℚ)) ∈ W.scale.L := by
  have b : W.scale.Rate (fun n => ht (x n) (i n))
      (limUnder (U : Filter ℕ) (fun n => ht (x n) (i n) / H n)) := W.ht_lim hi
  apply (W.scale.mem_L _).mpr
  apply b.bdd.mono
  filter_upwards [W.pos] with n hn
  rw [heightSeq,ht_nat]
  exact log_le_log (by exact_mod_cast Frequency.positive hn (i n)) (by simp)

theorem slope_mem (hi : Within U J i) :
    seq U (fun n => Finite.px (x n) (i n)) ∈ W.scale.L := by
  have g : W.scale.Rate (fun n => (J n:ℝ)) W.T := W.duration
  apply (W.scale.mem_L _).mpr
  apply (g.mul (log 2 + log 3)).bdd.mono
  filter_upwards [hi] with n hn
  rw [mul_comm]
  exact (Finite.px_height _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
    (add_nonneg log_two_pos.le log_three_pos.le))

/-- Clipping is immaterial for every representative inside the window. -/
def N (i : ℕ → ℕ) : W.scale.L :=
  ⟨_, W.state_mem (i := fun n => min (i n) (J n)) (Eventually.of_forall fun _ => min_le_right _ _)⟩

def X (i : ℕ → ℕ) : W.scale.L :=
  ⟨_, W.slope_mem (i := fun n => min (i n) (J n)) (Eventually.of_forall fun _ => min_le_right _ _)⟩

def S (i : ℕ → ℕ) : W.scale.L := W.X i * W.N i - W.N 0

theorem N_val (hi : Within U J i) :
    seq U (fun n => (step^[i n] (x n) : ℚ)) = (W.N i).val := by
  apply seq_eq.mpr
  filter_upwards [hi] with n hn
  simp only [min_eq_left hn]

theorem X_val (hi : Within U J i) :
    seq U (fun n => Finite.px (x n) (i n)) = (W.X i).val := by
  apply seq_eq.mpr
  filter_upwards [hi] with n hn
  simp only [min_eq_left hn]

theorem N0 : seq U (fun n => (x n:ℚ)) = (W.N 0).val := by
  simpa using W.N_val (i := 0) (Eventually.of_forall fun n => Nat.zero_le _)

theorem S_val (hi : Within U J i) :
    seq U (fun n => Finite.ps (x n) (i n)) = (W.S i).val := by
  change seq U (fun n => Finite.px (x n) (i n)) *
    seq U (fun n => (step^[i n] (x n) : ℚ)) - seq U (fun n => (x n:ℚ)) = _
  rw [W.X_val hi,W.N_val hi,W.N0]
  rfl

theorem N_ne (i : ℕ → ℕ) : W.N i ≠ 0 := by
  intro e
  refine (seq_nz (U := U) (f := fun n => (step^[min (i n) (J n)] (x n):ℚ))).mpr
    ?_ (congrArg Subtype.val e)
  filter_upwards [W.pos] with n hn
  exact_mod_cast (Frequency.positive hn (min (i n) (J n))).ne'

theorem N_int (i : ℕ → ℕ) : W.N i ∈ W.scale.O :=
  W.scale.nat_integral (a := fun n => step^[min (i n) (J n)] (x n)) rfl

theorem N_fin (i : ℕ → ℕ) (p : Pr) : 0 ≤ W.scale.w (some p) (W.N i) :=
  W.scale.w_nat (a := fun n => step^[min (i n) (J n)] (x n)) rfl p

theorem N_h (hi : Within U J i) (li : Lim U H i t) :
    W.scale.h (W.N i) = W.p t := by
  have hs := W.scale.h_spec' (x := W.N i) (W.N_val hi)
  have g : W.scale.Rate (fun n => ht (x n) (i n)) (W.p t) := W.p_lim hi li
  have a := (W.scale.rate_const (log 2)).add hs
  rw [zero_add] at a
  refine le_antisymm (hs.le g ?_) (g.le a ?_)
  · filter_upwards [W.pos] with n hn
    rw [heightSeq,ht_nat]
    exact log_le_log (by exact_mod_cast Frequency.positive hn (i n)) (by simp)
  · filter_upwards [W.pos] with n hn
    have p : (1:ℝ) ≤ step^[i n] (x n) := by exact_mod_cast Frequency.positive hn (i n)
    rw [heightSeq,ht_nat,← log_mul (by norm_num)
      (show (step^[i n] (x n):ℝ) ≠ 0 by linarith)]
    exact log_le_log (by positivity) (by linarith)

theorem N_inf (hi : Within U J i) (li : Lim U H i t) :
    W.scale.w none (W.N i) = - W.p t := by
  rw [W.scale.w_inf_nat (W.N_val hi),W.N_h hi li]

theorem N_start (hi : Within U J i) (li : Lim U H i t) :
    W.scale.w v2 (W.N i) + W.scale.e (W.N i)⁻¹ ≤ W.p t :=
  (W.scale.e_nat_bound (W.N_val hi)).trans_eq (W.N_h hi li)

theorem X_pure (i : ℕ → ℕ) : Pure corePrimes (W.X i).val := by
  let f := fun n => min (i n) (J n)
  have a := pure_pwr U (p := two) (P := corePrimes) (by simp [corePrimes])
    (fun n => (f n:ℤ))
  have b := pure_pwr U (p := three) (P := corePrimes) (by simp [corePrimes])
    (fun n => (ones (word (f n) (x n)):ℤ))
  have eq : (W.X i).val = pwr U two (fun n => (f n:ℤ)) /
      pwr U three (fun n => (ones (word (f n) (x n)):ℤ)) := by
    apply (seq_eq (f := fun n => Finite.px (x n) (f n))
      (g := fun n => powRat two (f n) / powRat three (ones (word (f n) (x n))))).mpr
    filter_upwards with n
    simp [Finite.px,powRat,two,three]
  rw [eq]
  exact a.div b

theorem X_ne (i : ℕ → ℕ) : W.X i ≠ 0 :=
  fun e => (W.X_pure i).nz (congrArg Subtype.val e)

theorem X_unit (i : ℕ → ℕ) : W.scale.SU (places corePrimes) (W.X i) :=
  W.scale.pure_su (W.X_pure i)

theorem X_B (i : ℕ → ℕ) : W.X i ∈ W.scale.B := W.scale.B_pure (W.X_pure i)

theorem S_int (i : ℕ → ℕ) : W.S i ∈ W.scale.O :=
  W.scale.O.sub_mem (W.scale.O.mul_mem (W.X_unit i).mem (W.N_int i)) (W.N_int _)

@[simp] theorem X0 : W.X 0 = 1 := by
  apply Subtype.ext
  rw [← W.X_val (i := 0) (Eventually.of_forall fun n => Nat.zero_le _)]
  exact (seq_eq (g := fun _ => (1:ℚ))).mpr (by simp)

@[simp] theorem S0 : W.S 0 = 0 := by simp [S]

end Crossings.Geometry.Window
