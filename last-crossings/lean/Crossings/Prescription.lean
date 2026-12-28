module
public import Crossings.Blocks
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Positivity

/-! Deterministic prescription of the exceptional open intervals. At depth n
there are 4^n equal cells. Boundary cells meeting F are always changed.
The argument sees individual points, with no measure or genericity condition. -/
@[expose] public section
noncomputable section
namespace Crossings
open Filter Set
open scoped Classical
def touches (F : Set ℝ) (n i : ℕ) : Prop :=
  ∃ t ∈ F, (i : ℝ) ≤ t * 4^n ∧ t * 4^n ≤ (i : ℝ) + 1

def schedule (F : Set ℝ) (n i : ℕ) : Colour :=
  if touches F n i then some (paint n i) else none

def inside (a b : ℝ) (n i : ℕ) : Prop :=
  a * 4^n < (i : ℝ) ∧ (i : ℝ) + 1 < b * 4^n

/-- A single rational orbit through all complete interior cells.
The numerator bound is uniform. The denominator is coprime to the base. -/
def Alphabet.Small (P : Alphabet) (F : Set ℝ) (a b : ℝ) (k n : ℕ) : Prop :=
  ∃ (q : ℤ) (y : ℕ → ℤ), IsCoprime (P.B : ℤ) q ∧
    q.natAbs < P.B ^ (4^(n-k)) ∧
    ∀ i, inside a b n i → P.Follows (schedule F n) q y i ∧
      2 * (y i).natAbs < P.B ^ (4^(n-k))

theorem empty_window (P : Alphabet) (F : Set ℝ) {a b : ℝ}
    (empty : ∀ x ∈ Ioo a b, x ∉ F) (k : ℕ) :
    ∀ᶠ n in atTop, P.Small F a b k n := by
  let q := (P.B : ℤ) - P.A
  filter_upwards [eventually_ge_atTop (k + q.natAbs + 2*(P.D none).natAbs)] with n hn
  have h : n-k < P.B ^ (4^(n-k)) :=
    lt_trans (Nat.lt_pow_self (by decide : 1 < 4)) (Nat.lt_pow_self P.base)
  refine ⟨q, fun _ => P.D none, P.background_coprime, by omega, ?_⟩
  intro i hi
  refine ⟨P.fixed_background _ i ?_, by dsimp; omega⟩
  have ht : ¬ touches F n i := by
    rintro ⟨x,hx,hl,hr⟩
    have hp : 0 < (4:ℝ)^n := by positivity
    exact empty x ⟨lt_of_mul_lt_mul_right (hi.1.trans_le hl) hp.le,
      lt_of_mul_lt_mul_right (hr.trans_lt hi.2) hp.le⟩ hx
  exact ite_eq_right ht

/-- A base-four cell with both endpoints strictly inside a given interval. -/
theorem interior_cell {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ k m, inside a b k m := by
  have hu := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)
  obtain ⟨k,hk⟩ := (hu.eventually (eventually_gt_atTop (2/(b-a)))).exists
  have hs : 2 < 4^k * (b-a) := (div_lt_iff₀ (by linarith : 0 < b-a)).mp hk
  let u := a * 4^k
  refine ⟨k, ⌊u⌋₊+1, ?_⟩
  unfold inside
  push_cast
  exact ⟨Nat.lt_floor_add_one u, by
    have hle := Nat.floor_le (show 0 ≤ u by unfold u; positivity)
    unfold u at *
    linarith⟩

theorem refined_cell {a b : ℝ} {k m : ℕ} (h : inside a b k m) (r : ℕ)
    {j : ℕ} (hl : 4*m*4^r ≤ j) (hr : j < (4*m+4)*4^r) :
    inside a b (k+1+r) j := by
  obtain ⟨ha,hb⟩ := h
  have p : 0 < (4:ℝ) * 4^r := by positivity
  have l : (4:ℝ)*m*4^r ≤ j := by exact_mod_cast hl
  have u : (j : ℝ)+1 ≤ (4*(m : ℝ)+4)*4^r := by exact_mod_cast hr
  unfold inside
  rw [pow_add, pow_succ]
  constructor
  · exact lt_of_lt_of_le (by linarith [mul_lt_mul_of_pos_right ha p] :
      a * (4^k*4*4^r) < 4*(m : ℝ)*4^r) l
  · exact lt_of_le_of_lt u (by linarith [mul_lt_mul_of_pos_right hb p])

theorem inside.mono {a b c d : ℝ} {n i : ℕ} (h : inside c d n i)
    (hl : a ≤ c) (hr : d ≤ b) : inside a b n i :=
  ⟨(mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (4:ℝ)^n)).trans_lt h.1,
    h.2.trans_le (mul_le_mul_of_nonneg_right hr (by positivity))⟩

/-- In the absence of a gap, colour every cell of the chosen interval.
Two equal quarters would have to continue through the next symbol. -/
theorem dense_obstruction (P : Alphabet) (F : Set ℝ) {a b : ℝ} {k m : ℕ}
    (h : inside a b k m) (r : ℕ)
    (marked : ∀ i, 4*m*4^r ≤ i → i < (4*m+4)*4^r → touches F (k+1+r) i) :
    ¬ P.Small F a b (k+1) (k+1+r) := by
  rintro ⟨q,y,cop,_,steps⟩
  rw [Nat.add_sub_cancel_left] at steps
  have hp : 0 < 4^r := by positivity
  have all (i : ℕ) (l : 4*m*4^r ≤ i) (u : i < (4*m+4)*4^r) :=
    steps i (refined_cell h r l u)
  have col (i : ℕ) (l : 4*m*4^r ≤ i) (u : i < (4*m+4)*4^r) :
      schedule F (k+1+r) i = some (paint (k+1+r) i) := ite_eq_left (marked i l u)
  obtain ⟨same, ne⟩ := quarters k r m
  have e := P.continue_match (i := 4*m*4^r) (j := (4*m+1)*4^r) (L := 4^r) (n := 4^r)
    cop (y := y) (w := schedule F (k+1+r))
    (fun s hs => ⟨(all _ (by omega) (by rw [add_mul]; omega)).1,
      (all _ (by rw [add_mul]; omega) (by simp only [add_mul, one_mul]; omega)).1⟩)
    le_rfl (fun s hs => by
      rw [col _ (by omega) (by rw [add_mul]; omega),
        col _ (by rw [add_mul]; omega) (by simp only [add_mul, one_mul]; omega), same s hs])
    (all _ le_rfl (by rw [add_mul]; omega)).2
    (all _ (by rw [add_mul]; omega) (by simp only [add_mul, one_mul]; omega)).2
  rw [show 4*m*4^r+4^r = (4*m+1)*4^r by ring,
    show (4*m+1)*4^r+4^r = (4*m+2)*4^r by ring,
    col _ (by rw [add_mul]; omega) (by simp only [add_mul, one_mul]; omega),
    col _ (by rw [add_mul]; omega) (by simp only [add_mul]; omega)] at e
  exact ne (Option.some.inj e)
/-- A gap to the left locks the entire following string of complete cells
to the background, even if the next marked cell contains only one point. -/
theorem gap_obstruction (P : Alphabet) (F : Set ℝ) {a b c d t : ℝ} {k m : ℕ}
    (ac : a ≤ c) (dt : d ≤ t) (ht : t ∈ F) (tn : 0 ≤ t)
    (empty : ∀ x ∈ Ioo c d, x ∉ F) (h : inside c d k m) (r : ℕ)
    (room : t * 4^(k+1+r) + 1 < b * 4^(k+1+r)) :
    ¬ P.Small F a b (k+1) (k+1+r) := by
  rintro ⟨q,y,cop,_,steps⟩
  rw [Nat.add_sub_cancel_left] at steps
  let N := k+1+r
  let u := 4*m*4^r
  let j := ⌊t * 4^N⌋₊
  have hp : 0 < (4:ℝ)^N := by positivity
  have jl : (j : ℝ) ≤ t * 4^N := Nat.floor_le (mul_nonneg tn hp.le)
  have ju : t * 4^N < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have mark : schedule F N j ≠ none := by
    have hit : touches F N j := ⟨t,ht,jl,ju.le⟩
    simp [schedule, hit]
  have hp' : 0 < 4^r := by positivity
  have run (i : ℕ) (l : u ≤ i) (g : i ≤ u+4^r) : inside c d N i := by
    apply refined_cell h r l
    unfold u at g
    rw [add_mul]
    omega
  have bg (i : ℕ) (l : u ≤ i) (g : i ≤ u+4^r) : schedule F N i = none := by
    have bounds := run i l g
    apply ite_eq_right
    rintro ⟨x,hx,h1,h2⟩
    exact empty x ⟨lt_of_mul_lt_mul_right (bounds.1.trans_le h1) hp.le,
      lt_of_mul_lt_mul_right (h2.trans_lt bounds.2) hp.le⟩ hx
  have far : u+4^r < j := by
    have h1 := (run (u+4^r) (by omega) le_rfl).2
    have h2 := mul_le_mul_of_nonneg_right dt hp.le
    have h3 : ((u+4^r : ℕ) : ℝ) < j := by linarith
    exact_mod_cast h3
  have ok (i : ℕ) (l : u ≤ i) (g : i ≤ j) := steps i (by
    have h1 := mul_le_mul_of_nonneg_right ac hp.le
    have h2 := (run u le_rfl (by omega)).1
    have h3 : (u : ℝ) ≤ i := by exact_mod_cast l
    have h4 : (i : ℝ) ≤ j := by exact_mod_cast g
    change a * 4^N < (i : ℝ) ∧ (i : ℝ) + 1 < b * 4^N
    change t * 4^N + 1 < b * 4^N at room
    exact ⟨h1.trans_lt (h2.trans_le h3), by linarith⟩)
  have eq : ∀ s ≤ j-u-1, schedule F N (u+s) = schedule F N (u+1+s) := by
    have base := P.equal_start (i := u) (j := u+1) (L := 4^r)
      (w := schedule F N) (q := q) (y := y)
      (fun s hs => ⟨(ok _ (by omega) (by omega)).1, (ok _ (by omega) (by omega)).1⟩)
      (fun s hs => (bg _ (by omega) (by omega)).trans (bg _ (by omega) (by omega)).symm)
      (by have := Int.natAbs_sub_le (y u) (y (u+1))
          have hu := (ok u le_rfl (by omega)).2
          have hv := (ok (u+1) (by omega) (by omega)).2
          omega)
    have identical (s : ℕ) (hs : s ≤ j-u-1) : y (u+s) = y (u+1+s) := by
      induction s with
      | zero => exact base
      | succ s ih =>
        exact (P.unique_next cop (ok _ (by omega) (by omega)).1 (ok _ (by omega) (by omega)).1
          (ih (by omega))).2
    exact fun s hs => (P.unique_next cop (ok _ (by omega) (by omega)).1
      (ok _ (by omega) (by omega)).1 (identical s hs)).1
  have constant (s : ℕ) (hs : s ≤ j-u) : schedule F N (u+s) = none := by
    induction s with
    | zero => exact bg u le_rfl (by omega)
    | succ s ih =>
      rw [show u+s.succ = u+1+s by omega, ← eq s (by omega)]
      exact ih (by omega)
  exact mark (by simpa only [Nat.add_sub_of_le (show u ≤ j by omega)] using constant (j-u) le_rfl)

/-- One fixed exponential tolerance rules out every subsequent depth,
uniformly over the rational witnesses. -/
theorem marked_window (P : Alphabet) {F : Set ℝ} (closed : IsClosed F)
    {a b t : ℝ} (ha : 0 ≤ a) (at' : a < t) (tb : t < b) (ht : t ∈ F) :
    ∃ k, ∀ᶠ n in atTop, ¬ P.Small F a b k n := by
  by_cases full : Ioo a t ⊆ F
  · obtain ⟨k,m,h⟩ := interior_cell ha at'
    refine ⟨k+1, ?_⟩
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    apply dense_obstruction P F (h.mono le_rfl tb.le) r
    intro i hl hu
    obtain ⟨lo,up⟩ := refined_cell h r hl hu
    have pos : 0 < (4:ℝ)^(k+1+r) := by positivity
    refine ⟨i/((4:ℝ)^(k+1+r)), full ⟨(lt_div_iff₀ pos).mpr lo,
      (div_lt_iff₀ pos).mpr (by linarith)⟩, ?_⟩
    rw [div_mul_cancel₀ _ pos.ne']
    exact ⟨le_rfl, by linarith⟩
  obtain ⟨x,hx,hf⟩ := not_subset.mp full
  obtain ⟨c,d,cd,hgap⟩ := (isOpen_Ioo.inter closed.isOpen_compl).exists_Ioo_subset
    ⟨x,hx,hf⟩
  have sub : Ioo c d ⊆ Ioo a t := fun _ h => (hgap h).1
  obtain ⟨ac,dt⟩ := (Set.Ioo_subset_Ioo_iff cd).mp sub
  obtain ⟨k,m,h⟩ := interior_cell (ha.trans ac) cd
  refine ⟨k+1, ?_⟩
  have big := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).eventually
    (eventually_gt_atTop (1/(b-t)))
  filter_upwards [eventually_ge_atTop (k+1),big] with n hn hb
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply gap_obstruction P F ac dt ht (ha.trans at'.le) (fun _ h => (hgap h).2) h r
  have h1 := (div_lt_iff₀ (sub_pos.mpr tb)).mp hb
  linarith

/-- Exact deterministic prescription, simultaneously for every nonprincipal
ultrafilter (in fact for every nontrivial filter tending to infinity).
F may be replaced by its closure in the real line before restricting to (0,1). -/
theorem prescribe (P : Alphabet) {F : Set ℝ} (closed : IsClosed F)
    (U : Filter ℕ) [U.NeBot] (inf : U ≤ atTop) {a b : ℝ} (ha : 0 ≤ a) :
    (∀ k, ∀ᶠ n in U, P.Small F a b k n) ↔ ∀ t ∈ Ioo a b, t ∉ F := by
  constructor
  · intro small t h ht
    obtain ⟨k,hk⟩ := marked_window P closed ha h.1 h.2 ht
    obtain ⟨_,yes,no⟩ := ((small k).and (hk.filter_mono inf)).exists
    exact no yes
  · exact fun h k => (empty_window P F h k).filter_mono inf

end Crossings
