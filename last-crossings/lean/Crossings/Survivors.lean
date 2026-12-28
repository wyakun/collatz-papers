module
public import Crossings.Denominators
public import Crossings.Profiles

/-! The open set in Theorem 6.4 in the affine time coordinate. The
representative of t is the aligned boundary at floor(t 4^n). The powers
2^(4^(n-k)), for fixed k, give a cofinal sequence of height tolerances.
The two endpoints belong to the same rational orbit, fixed before k. -/
@[expose] public section
noncomputable section
namespace Crossings
open Set Filter
def idx (t : ℝ) (n : ℕ) := ⌊t * 4^n⌋₊
def cap (k n : ℕ) : ℕ := 2^(4^(n-k))
def ratSize (z : ℚ) := max z.num.natAbs z.den

def Alphabet.Shadow (P : Alphabet) (F : Set ℝ) (U : Filter ℕ) (a b : ℝ) : Prop :=
  ∃ z : ℕ → ℕ → ℚ,
    (∀ᶠ n in U, P.RationalPath (schedule F n) (z n) (idx a n) (idx b n)) ∧
    ∀ k, ∀ᶠ n in U, ratSize (z n (idx a n)) < cap k n ∧
      ratSize (z n (idx b n)) < cap k n

def Alphabet.Survivors (P : Alphabet) (F : Set ℝ) (U : Filter ℕ) : Set ℝ :=
  {t ∈ Ioo (0:ℝ) 1 | ¬ ∃ a b : ℝ, 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧ P.Shadow F U a b}

theorem cap_large (k h : ℕ) : ∀ᶠ n in atTop, h < cap k n := by
  filter_upwards [eventually_ge_atTop (h+k)] with n hn
  exact lt_trans (lt_of_le_of_lt (show h ≤ n-k by omega)
    (Nat.lt_pow_self (by decide : 1 < 4))) Nat.lt_two_pow_self

theorem size_abs {z : ℚ} {h : ℕ} (e : ratSize z < h) : |z| ≤ (h:ℚ) := by
  have hp : (1:ℚ) ≤ z.den := by exact_mod_cast z.den_pos
  have hn : |(z.num:ℚ)| ≤ (h:ℚ) := by
    have le := (le_max_left z.num.natAbs z.den).trans e.le
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast le
  rw [← Rat.num_div_den z, abs_div, Nat.abs_cast]
  exact (div_le_iff₀ (by linarith : (0:ℚ) < z.den)).mpr
    (hn.trans (le_mul_of_one_le_right (by positivity) hp))

theorem gap_room {d b : ℝ} (hd : 0 ≤ d) (h : d < b) (k : ℕ) :
    ∃ K > k, ∀ n ≥ K, 4^(n-K) ≤ idx b n - idx d n := by
  have hu := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).eventually
    (eventually_gt_atTop (1/(b-d)))
  obtain ⟨K,hK,hk⟩ := (hu.and (eventually_gt_atTop k)).exists
  refine ⟨K,hk,?_⟩
  intro n hn
  have h1 := (div_lt_iff₀ (sub_pos.mpr h)).mp hK
  have h2 : (4:ℝ)^(n-K) < (b-d)*4^n := by
    have e := mul_lt_mul_of_pos_right h1 (by positivity : 0 < (4:ℝ)^(n-K))
    conv_rhs => rw [← Nat.add_sub_of_le hn, pow_add]
    linarith
  have h3 := Nat.floor_le (mul_nonneg hd (by positivity : 0 ≤ (4:ℝ)^n))
  have h4 : idx d n + 4^(n-K) ≤ idx b n := by
    apply Nat.le_floor
    unfold idx
    push_cast
    linarith
  omega

theorem cap_fit {B k K n : ℕ} (base : 1 < B) (hk : k < K) (hn : K ≤ n) :
    2 * (cap K n * cap K n) < B^(4^(n-k)) := by
  let L := 4^(n-K)
  have hp : 0 < L := by unfold L; positivity
  have h : L*4 ≤ 4^(n-k) := by
    unfold L
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold cap
  rw [← pow_add, ← pow_succ']
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 4^(n-K)+4^(n-K)+1 < 4^(n-k) by unfold L at *; omega)).trans_le
      (Nat.pow_le_pow_left base _)

theorem Alphabet.shadow_small {P : Alphabet} {l : ℕ} (base : P.B = 2^l)
    (lp : 0 < l) (expands : P.B < P.A) {F : Set ℝ}
    {U : Filter ℕ} (inf : U ≤ atTop) {a d b : ℝ}
    (ha : 0 ≤ a) (ad : a < d) (db : d < b) (shadow : P.Shadow F U a b)
    (k : ℕ) : ∀ᶠ n in U, P.Small F a d k n := by
  obtain ⟨z,path,small⟩ := shadow
  obtain ⟨K,hk,room⟩ := gap_room (ha.trans ad.le) db k
  have hdig (c : Colour) : ∀ᶠ n in U, |(P.D c:ℚ)| ≤ (cap K n:ℚ) := by
    filter_upwards [(cap_large K (P.D c).natAbs).filter_mono inf] with n hn
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hn.le
  filter_upwards [path,small K,(eventually_ge_atTop K).filter_mono inf,
    hdig none,hdig (some false),hdig (some true)] with n hpath heights hn h0 h1 h2
  have digits (u : Colour) : |(P.D u:ℚ)| ≤ (cap K n:ℚ) := by
    rcases u with _|(_|_)
    · exact h0
    · exact h1
    · exact h2
  have enough := room n hn
  have cb : idx d n ≤ idx b n := by
    have : 0 < 4^(n-K) := by positivity
    omega
  have endroom : (z n (idx b n)).den < 2^(l*(idx b n-idx d n)) :=
    lt_of_le_of_lt (le_max_right _ _) (heights.2.trans_le (Nat.pow_le_pow_right
      (by decide) (enough.trans (Nat.le_mul_of_pos_left _ lp))))
  obtain ⟨q,y,co,hq,hy⟩ := integer_witness hpath base lp expands cb endroom
    (size_abs heights.2) digits
  have hl : (z n (idx a n)).den < cap K n := lt_of_le_of_lt (le_max_right _ _) heights.1
  have fit := cap_fit P.base hk hn
  have hh : cap K n ≤ cap K n * cap K n := Nat.le_mul_of_pos_right _ (by unfold cap; positivity)
  refine ⟨q,y,co,by simp only [Int.natAbs_natCast]; omega,?_⟩
  intro i hi
  have low : idx a n ≤ i := Nat.floor_le_of_le hi.1.le
  have up : i < idx d n := Nat.le_floor (by push_cast; exact hi.2.le)
  obtain ⟨step,bound⟩ := hy i low up
  have hb : (y i).natAbs ≤ (z n (idx a n)).den * cap K n := by exact_mod_cast bound
  exact ⟨step,lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (hb.trans (Nat.mul_le_mul_right _ hl.le))) fit⟩

theorem Alphabet.no_shadow {P : Alphabet} {l : ℕ} (base : P.B = 2^l)
    (lp : 0 < l) (expands : P.B < P.A) {F : Set ℝ} (closed : IsClosed F)
    {U : Filter ℕ} [U.NeBot] (inf : U ≤ atTop) {a t b : ℝ}
    (ha : 0 ≤ a) (lt : a < t) (gt : t < b) (ht : t ∈ F) :
    ¬ P.Shadow F U a b := by
  intro h
  obtain ⟨d,td,db⟩ := exists_between gt
  exact (prescribe P closed U inf ha).mp
    (P.shadow_small base lp expands inf ha (lt.trans td) db h) t ⟨lt,td⟩ ht

/-- In a gap, a single fixed rational input works at every depth once
the two chosen boundaries stay away from the ends of the gap. -/
theorem Alphabet.shadow_of_gap (P : Alphabet) (expands : P.B < P.A)
    {F : Set ℝ} {U : Filter ℕ} (inf : U ≤ atTop) {c a b d : ℝ}
    (hgap : ∀ u ∈ Ioo c d, u ∉ F) (ca : c < a) (bd : b < d) (hb : 0 ≤ b) :
    P.Shadow F U a b := by
  let r : ℚ := (P.D none:ℚ)/((P.B:ℚ)-P.A)
  have ne : (P.B:ℚ)-P.A ≠ 0 := sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast expands))
  have fixed : (P.B:ℚ)*r = P.A*r + P.D none := by
    unfold r
    field_simp
    ring
  refine ⟨fun _ _ => r, ?_, fun k => ((cap_large k (ratSize r)).filter_mono inf).mono
    fun _ h => ⟨h,h⟩⟩
  have big := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).eventually
    (eventually_gt_atTop (1/(a-c)))
  filter_upwards [big.filter_mono inf] with n hn
  intro i hi hj
  have blank : schedule F n i = none := by
    apply ite_eq_right
    rintro ⟨u,hu,lo,up⟩
    have h1 := (div_lt_iff₀ (sub_pos.mpr ca)).mp hn
    have h2 : (idx a n:ℝ) ≤ i := by exact_mod_cast hi
    have h3 : (i:ℝ)+1 ≤ idx b n := by exact_mod_cast hj
    have h4 : a * 4^n < (idx a n:ℝ)+1 := Nat.lt_floor_add_one _
    have h5 : (idx b n:ℝ) ≤ b * 4^n := Nat.floor_le (mul_nonneg hb (by positivity))
    have p : 0 < (4:ℝ)^n := by positivity
    apply hgap u _ hu
    exact ⟨lt_of_mul_lt_mul_right (by linarith : c * 4^n < u * 4^n) p.le,
      lt_of_mul_lt_mul_right (by linarith [mul_lt_mul_of_pos_right bd p] :
        u * 4^n < d * 4^n) p.le⟩
  rw [blank]
  exact fixed

/-- The prescribed surviving set in normalized time, including all boundary
points, simultaneously for every filter tending to infinity. -/
theorem Alphabet.survivor_exact {P : Alphabet} {l : ℕ} (base : P.B = 2^l)
    (lp : 0 < l) (expands : P.B < P.A) {F : Set ℝ} (closed : IsClosed F)
    (U : Filter ℕ) [U.NeBot] (inf : U ≤ atTop) :
    P.Survivors F U = F ∩ Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨?_,ht⟩
    by_contra no
    obtain ⟨c,d,hd,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (closed.isOpen_compl.mem_nhds (show t ∈ Fᶜ from no))
    obtain ⟨a,ha,at'⟩ := exists_between (max_lt ht.1 hd.1)
    obtain ⟨b,tb,hb⟩ := exists_between (lt_min ht.2 hd.2)
    obtain ⟨a0,ca⟩ := max_lt_iff.mp ha
    obtain ⟨b1,bd⟩ := lt_min_iff.mp hb
    exact h ⟨a,b,a0,at',tb,b1,P.shadow_of_gap expands inf (fun _ hu => sub hu) ca bd
      (ht.1.trans tb).le⟩
  · rintro ⟨ht,ha⟩
    refine ⟨ha,?_⟩
    rintro ⟨a,b,a0,at',tb,_,h⟩
    exact P.no_shadow base lp expands closed inf a0.le at' tb ht h

theorem block_expansion {l m : ℕ} (rise : (l:ℝ) < gamma*m) : 2^l < 3^m := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold gamma at rise
  rw [div_mul_eq_mul_div, lt_div_iff₀ hp] at rise
  have he : (2:ℝ)^l < (3:ℝ)^m := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    linarith
  exact_mod_cast he

/-- Theorem 6.4 in the block representatives of the limiting times.
The closed subset of the real line is intersected with the open time
interval, so every relatively closed survivor set is included. -/
theorem prescribed_windows {l m : ℕ} (hl : m < l) (rise : (l:ℝ) < gamma*m)
    {F : Set ℝ} (closed : IsClosed F) :
    let P := alphabet (slope_requires_two hl rise) hl
    ∃ x : ℕ → ℕ, (∀ n, 2^(l*4^n) ≤ x n ∧ x n < 2^(l*4^n+1) ∧
      (∀ j < 4^n, word l (step^[l*j] (x n)) = block l m (schedule F n j) ∧
        ones (word l (step^[l*j] (x n))) = m ∧
        P.Follows (schedule F n) 1 (fun i => step^[l*i] (x n)) j) ∧
      ∀ i ≤ l*4^n, |bits (step^[i] (x n)) - ((l:ℝ)*4^n + (gamma*m/l-1)*i)| ≤ 2*l+2) ∧
      ∀ U : Filter ℕ, U.NeBot → U ≤ atTop → P.Survivors F U = F ∩ Ioo 0 1 := by
  let hm := slope_requires_two hl rise
  obtain ⟨x,hx,_⟩ := integer_prescription hm hl closed
  exact ⟨x,hx, fun U _ inf => Alphabet.survivor_exact (l := l) rfl (by omega)
    (block_expansion rise) closed U inf⟩

end Crossings
