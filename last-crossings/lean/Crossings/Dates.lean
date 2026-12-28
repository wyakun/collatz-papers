module
public import Crossings.Motion

/-! Last dates for the constructed linear profiles. Bounds and limits use
actual positive integer inputs, before the choice of any ultrafilter. -/
@[expose] public section
noncomputable section
namespace Crossings
open Filter Function Set
open scoped Classical Topology

def duration (l n : ℕ) := l*4^n
def velocity (l m : ℕ) := gamma*m/l-1
def Below (x : ℕ → ℕ) (l m : ℕ) (t : ℝ) (n : ℕ) : Set ℕ :=
  {i | i ≤ duration l n ∧
    bits (step^[i] (x n)) ≤ (1 + velocity l m * t) * duration l n}

def lastDate (x : ℕ → ℕ) (l m : ℕ) (t : ℝ) (n : ℕ) : ℕ :=
  if h : ∃ i, IsGreatest (Below x l m t n) i then h.choose else 0

def Profile (x : ℕ → ℕ) (l m : ℕ) : Prop :=
  ∀ n i, i ≤ duration l n →
    |bits (step^[i] (x n)) - ((duration l n:ℝ) + velocity l m*i)| ≤ 2*l+2

theorem duration_large {l : ℕ} (hl : 0 < l) :
    Tendsto (fun n => (duration l n:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans ((Nat.lt_pow_self (by decide : 1 < 4)).le.trans
    (Nat.le_mul_of_pos_left _ hl))

variable {x : ℕ → ℕ} {l m : ℕ}

theorem last_bound (hl : 0 < l) (hv : 0 < velocity l m)
    (prof : Profile x l m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, lastDate x l m t n < duration l n ∧
      IsGreatest (Below x l m t n) (lastDate x l m t n) ∧
      |(lastDate x l m t n:ℝ) - t * duration l n| ≤
        (2*l+2+velocity l m)/velocity l m := by
  let v := velocity l m
  let E : ℝ := 2*l+2
  have p : 0 < v*t := mul_pos hv ht.1
  have r : 0 < v*(1-t) := mul_pos hv (sub_pos.mpr ht.2)
  filter_upwards [(duration_large hl).eventually (eventually_gt_atTop (E/(v*t))),
    (duration_large hl).eventually (eventually_gt_atTop (E/(v*(1-t))))] with n he hg
  let N : ℝ := duration l n
  have h1 : N + E ≤ (1+v*t)*N := by
    have u : E < N*(v*t) := (div_lt_iff₀ p).mp he
    linarith
  have h2 : (1+v*t)*N < N + v*N - E := by
    have u : E < N*(v*(1-t)) := (div_lt_iff₀ r).mp hg
    linarith
  obtain ⟨i,hi,gt,bd⟩ := crossing_location (fun j => bits (step^[j] (x n))) (prof n) h1 h2 hv
  change IsGreatest (Below x l m t n) i at gt
  have eq : lastDate x l m t n = i := by
    have ex : ∃ i, IsGreatest (Below x l m t n) i := ⟨i,gt⟩
    rw [lastDate,dite_eq_left ex]
    exact ex.choose_spec.unique gt
  rw [eq]
  have hx : ((1+v*t)*N-N)/v = t*N := by
    have vpos : 0 < v := hv
    field_simp
    ring
  exact ⟨hi,gt,by rw [← hx]; exact bd⟩

/-- In the scale H=N the crossing function in the time coordinate is
the identity. Hence it has no discontinuities to delete. -/
theorem last_limit (hl : 0 < l) (hv : 0 < velocity l m)
    (prof : Profile x l m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => (lastDate x l m t n:ℝ) / duration l n) atTop (𝓝 t) := by
  let C := (2*(l:ℝ)+2+velocity l m)/velocity l m
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [last_bound hl hv prof ht, (duration_large hl).eventually
    (eventually_gt_atTop (C/ε))] with n hn hg
  have hp : 0 < (duration l n:ℝ) := by unfold duration; positivity
  rw [Real.dist_eq, div_sub' hp.ne', mul_comm (duration l n:ℝ) t, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have h := (div_lt_iff₀ hε).mp hg
  have b := hn.2.2
  unfold C at h
  linarith

def ObservedShadow (x : ℕ → ℕ) (U : Filter ℕ) (a b : ℕ → ℕ) : Prop :=
  ∃ u : ℕ → ℚ, Tiny U (fun n => along (x n) (u n) (a n)) ∧
    Tiny U (fun n => along (x n) (u n) (b n))

def cut (l : ℕ) (t : ℝ) (n : ℕ) := l * idx t n

theorem tiny_at_last (hl : 0 < l) (hv : 0 < velocity l m)
    (prof : Profile x l m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    {U : Filter ℕ} (inf : U ≤ atTop) (u : ℕ → ℚ) :
    Tiny U (fun n => along (x n) (u n) (lastDate x l m t n)) ↔
    Tiny U (fun n => along (x n) (u n) (cut l t n)) := by
  obtain ⟨C,big⟩ := exists_nat_gt ((2*(l:ℝ)+2+velocity l m)/velocity l m+l)
  have dist : ∀ᶠ n in U, lastDate x l m t n - cut l t n +
      (cut l t n - lastDate x l m t n) ≤ C := by
    filter_upwards [(last_bound hl hv prof ht).filter_mono inf] with n h
    let i := lastDate x l m t n
    let j := cut l t n
    have hl' : 0 < (l:ℝ) := by positivity
    have h1 : (idx t n : ℝ) ≤ t*4^n := Nat.floor_le (by have := ht.1; positivity)
    have h2 : t*4^n < (idx t n:ℝ)+1 := Nat.lt_floor_add_one _
    have h3 : (j:ℝ) ≤ t * duration l n := by
      unfold j cut duration
      push_cast
      linarith [mul_le_mul_of_nonneg_left h1 hl'.le]
    have h4 : t*duration l n < (j:ℝ)+l := by
      unfold j cut duration
      push_cast
      linarith [mul_lt_mul_of_pos_left h2 hl']
    obtain ⟨lo,hi⟩ := abs_le.mp h.2.2
    have a : (i:ℝ) ≤ j + (C:ℝ) := by unfold i; linarith
    have b : (j:ℝ) ≤ i + (C:ℝ) := by unfold i; linarith
    have c : i ≤ j+C := by exact_mod_cast a
    have d : j ≤ i+C := by exact_mod_cast b
    change i-j+(j-i) ≤ C
    omega
  constructor
  · exact tiny_move inf (dist.mono fun n hn => by rw [add_comm]; exact hn)
  · exact tiny_move inf dist

end Crossings
