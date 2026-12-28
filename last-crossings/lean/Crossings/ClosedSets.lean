module
public import Crossings.Dates

/-! Theorem 6.4 for the last sublevel dates of actual integer orbits.
The exceptional set is tested directly on rational sequences. No external
statement from §§2–3 is used. -/
@[expose] public section
noncomputable section
namespace Crossings
open Function Filter Set
open scoped Topology
variable {F : Set ℝ} {x : ℕ → ℕ} {l m : ℕ} {U : Filter ℕ}

def Uses (x : ℕ → ℕ) (F : Set ℝ) (l m : ℕ) : Prop :=
  ∀ n j, j < 4^n → word l (step^[l*j] (x n)) = block l m (schedule F n j)

theorem along_path (hm : 2 ≤ m) (hl : m < l) (h : Uses x F l m)
    (n : ℕ) {a b : ℝ} (hb : b < 1) (v : ℚ) :
    (alphabet hm hl).RationalPath (schedule F n) (fun j => along (x n) v (l*j))
      (idx a n) (idx b n) := by
  intro j _ hj
  have last : idx b n ≤ 4^n := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_left (by positivity) hb.le
  have he := along_word (x n) v (l*j) l
  rw [h n j (hj.trans_le last), block_ones hm hl, ← Nat.mul_succ] at he
  change (↑(2^l : ℕ) : ℚ) * along (x n) v (l*(j+1)) =
    ↑(3^m : ℕ) * along (x n) v (l*j) +
      ((intercept l (block l m (schedule F n j)) : ℤ) : ℚ)
  push_cast
  exact he

theorem Alphabet.RationalPath.unique {P : Alphabet} {w : ℕ → Colour} {z z' : ℕ → ℚ}
    {a b : ℕ} (h : P.RationalPath w z a b) (h' : P.RationalPath w z' a b)
    (ab : a ≤ b) (e : z a = z' a) : z b = z' b := by
  have eq (i) (lo : a ≤ i) (hi : i ≤ b) : z i = z' i := by
    induction i, lo using Nat.le_induction with
    | base => exact e
    | succ i gi ih =>
      have hp : 0 < P.B := Nat.zero_lt_of_lt P.base
      apply mul_left_cancel₀ (show (P.B:ℚ) ≠ 0 by positivity)
      rw [h i gi hi, h' i gi hi, ih (by omega)]
  exact eq b ab le_rfl

theorem shadow_at_dates (hm : 2 ≤ m) (hl : m < l) (hv : 0 < velocity l m)
    (prof : Profile x l m) (uses : Uses x F l m) (inf : U ≤ atTop)
    {a b : ℝ} (ha : 0 < a) (ab : a < b) (hb : b < 1) :
    ObservedShadow x U (lastDate x l m a) (lastDate x l m b) ↔
      (alphabet hm hl).Shadow F U a b := by
  have h1 := tiny_at_last (by omega) hv prof (show a ∈ Ioo 0 1 from ⟨ha,ab.trans hb⟩) inf
  have h2 := tiny_at_last (by omega) hv prof (show b ∈ Ioo 0 1 from ⟨ha.trans ab,hb⟩) inf
  constructor
  · rintro ⟨u,h,g⟩
    refine ⟨fun n j => along (x n) (u n) (l*j),
      Eventually.of_forall (fun n => along_path hm hl uses n hb (u n)),?_⟩
    exact fun k => (((h1 u).mp h) k).and (((h2 u).mp g) k)
  · rintro ⟨z,path,small⟩
    choose u hu using fun n => along_surjective (x n) (cut l a n) (z n (idx a n))
    refine ⟨u,(h1 u).mpr ?_,(h2 u).mpr ?_⟩
    · intro k
      filter_upwards [small k] with n hn
      exact lt_of_eq_of_lt (congrArg ratSize (hu n)) hn.1
    · intro k
      filter_upwards [small k,path] with n hn hp
      have ord : idx a n ≤ idx b n := Nat.floor_mono
        (mul_le_mul_of_nonneg_right ab.le (by positivity : 0 ≤ (4:ℝ)^n))
      have end_eq := (along_path (a := a) hm hl uses n hb (u n)).unique hp ord (hu n)
      exact end_eq.symm ▸ hn.2

/-- In the affine time coordinate t the last crossing is taken at bit level
(1 + velocity*t) N. The logarithmic level is (1 + velocity*t) log 2. -/
def GoodTimes (x : ℕ → ℕ) (l m : ℕ) (U : Filter ℕ) : Set ℝ :=
  {t ∈ Ioo (0:ℝ) 1 | ¬ ∃ a b : ℝ, 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
    ObservedShadow x U (lastDate x l m a) (lastDate x l m b)}

def level (l m : ℕ) (t : ℝ) := (1 + velocity l m * t) * Real.log 2

/-- Full construction with exact crossing dates. A relatively closed subset
of (0,1) is represented by the intersection of a closed F with that interval.
The same windows work for all nonprincipal ultrafilters. -/
theorem last_crossings_prescribed (hl : m < l) (rise : (l:ℝ) < gamma*m)
    (closed : IsClosed F) :
    ∃ x : ℕ → ℕ, (∀ n, 2^(duration l n) ≤ x n ∧ x n < 2^(duration l n + 1)) ∧
      (∀ n j, j < 4^n → ones (word l (step^[l*j] (x n))) = m) ∧ Profile x l m ∧
      (∀ t ∈ Ioo (0:ℝ) 1,
        (∀ᶠ n in atTop, lastDate x l m t n < duration l n ∧
          IsGreatest (Below x l m t n) (lastDate x l m t n)) ∧
        Tendsto (fun n => (lastDate x l m t n:ℝ) / duration l n) atTop (𝓝 t)) ∧
      ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        GoodTimes x l m U = F ∩ Ioo 0 1 ∧
        level l m '' GoodTimes x l m U = level l m '' (F ∩ Ioo 0 1) := by
  obtain ⟨x,hx,hf⟩ := prescribed_windows hl rise closed
  let hm := slope_requires_two hl rise
  have lp : 0 < l := by omega
  have hv : 0 < velocity l m := sub_pos.mpr
    ((lt_div_iff₀ (show 0 < (l:ℝ) by positivity)).mpr (by simpa using rise))
  have prof : Profile x l m := by
    intro n i hi
    simpa only [duration,velocity,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (hx n).2.2.2 i hi
  have uses : Uses x F l m := fun n j hj => ((hx n).2.2.1 j hj).1
  refine ⟨x,fun n => ⟨(hx n).1,(hx n).2.1⟩,fun n j hj => ((hx n).2.2.1 j hj).2.1,
    prof,fun t ht => ⟨(last_bound lp hv prof ht).mono fun _ h => ⟨h.1,h.2.1⟩,
      last_limit lp hv prof ht⟩,?_⟩
  intro U inf
  have g : GoodTimes x l m U = (alphabet hm hl).Survivors F U := by
    ext t
    constructor
    · rintro ⟨ht,h⟩
      refine ⟨ht,?_⟩
      rintro ⟨a,b,ha,at',tb,hb,e⟩
      exact h ⟨a,b,ha,at',tb,hb,(shadow_at_dates hm hl hv prof uses inf ha (at'.trans tb) hb).mpr e⟩
    · rintro ⟨ht,h⟩
      refine ⟨ht,?_⟩
      rintro ⟨a,b,ha,at',tb,hb,e⟩
      exact h ⟨a,b,ha,at',tb,hb,(shadow_at_dates hm hl hv prof uses inf ha (at'.trans tb) hb).mp e⟩
  have eq := g.trans (hf U inferInstance inf)
  exact ⟨eq,congrArg (Set.image (level l m)) eq⟩
end Crossings
