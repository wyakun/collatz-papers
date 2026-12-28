module

public import Histories.Push
public import Histories.Observed

/-! Identification of the limiting array, including its zero coordinates. Each odd component appears exactly once. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

def observed (n : ℕ) (p : ℕ × ℕ) :=
  ∑ x ∈ labels n, put (seen n x) (score n x) p

def limitArray := grouped atom tag
def named := grouped atom name
def Representative (x : ℕ) := x%2 = 1 ∧ name x = x

lemma rep_name (hx : x%2 = 1) : Representative (name x) :=
  ⟨(name_spec hx).2.odd,congrArg Prod.fst (tag_name hx)⟩

lemma rep_one : Representative 1 := ⟨rfl,name_one⟩

lemma rep_unique (hx : Representative x) (hy : Representative y) (hm : Meets x y) : x = y :=
  hx.2.symm.trans (((name_eq hx.1 hy.1).mpr hm).trans hy.2)

lemma named_eq (hx : x%2 = 1) : named (name x) = component x := by
  apply tsum_congr
  intro z
  by_cases hz : Permanent z
  · simp only [put,inPart,(name_eq hx hz.odd)]
  simp [put,inPart,atom_zero hz]

lemma named_other (h : ¬ Representative x) : named x = 0 := by
  unfold named grouped
  refine (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_).trans (by simp)
  intro z
  by_cases hz : Permanent z
  · have hh : x ≠ name z := fun he => h (he.symm ▸ rep_name hz.odd)
    simp [put,hh]
  simp [put,atom_zero hz]

theorem named_value (x : ℕ) : named x = if Representative x then component x else 0 := by
  split
  · rename_i hx
    exact (congrArg named hx.2.symm).trans (named_eq hx.1)
  exact named_other ‹_›

lemma named_nn (x : ℕ) : 0 ≤ named x := grouped_nn atom_nn name x
lemma named_sum : Summable named := (grouped_sum atom_nn atom_summable name).1
lemma named_total : ∑' x, named x = total := (grouped_sum atom_nn atom_summable name).2

theorem array_at (hx : x%2 = 1) : limitArray (tag x) = component x := by
  apply tsum_congr
  intro z
  by_cases hz : Permanent z
  · simp only [put,inPart,tag_eq hx hz.odd]
  simp [put,inPart,atom_zero hz]

theorem array_other {p : ℕ × ℕ} (h : ¬ ∃ x, x%2 = 1 ∧ tag x = p) : limitArray p = 0 := by
  unfold limitArray grouped
  refine (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_).trans (by simp)
  intro z
  by_cases hz : Permanent z
  · have he : p ≠ tag z := fun he => h ⟨z,hz.odd,he.symm⟩
    simp [put,he]
  simp [put,atom_zero hz]

theorem array_sum : Summable limitArray ∧ ∑' p, limitArray p = total :=
  grouped_sum atom_nn atom_summable tag

theorem recovery_l1 :
    Tendsto (fun n => ∑' p, |observed n p - limitArray p|) atTop (𝓝 0) := by
  have he (n : ℕ) : observed n = grouped (mass n) (seen n) :=
    funext fun p => (grouped_finite _ _ p).symm
  simp only [he, limitArray]
  exact grouped_l1 seen_eventual

def cycleTerm (z : ℕ) := if z ≠ 1 ∧ Cyclic z then named z else 0
def escapeTerm (z : ℕ) := if Escapes z then named z else 0
def cycleTotal := ∑' z, cycleTerm z
def escapeTotal := ∑' z, escapeTerm z

lemma restricted {P : ℕ → Prop} [DecidablePred P] :
    Summable fun z => if P z then named z else 0 := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) named_sum
  · split <;> simp [named_nn]
  split <;> simp [named_nn]

theorem cycle_summable : Summable cycleTerm := restricted (P := fun z => z ≠ 1 ∧ Cyclic z)
theorem escape_summable : Summable escapeTerm := restricted (P := Escapes)

lemma split_named (z : ℕ) :
    named z = (if z = 1 then log (4/3) else 0) + cycleTerm z + escapeTerm z := by
  by_cases he : z = 1
  · subst z
    have hc : Cyclic 1 := Returns.cyclic (m := 0) (r := 1) ⟨one_pos,U_one⟩
    rw [named_value,ite_eq_left rep_one,component_one]
    simp [cycleTerm,escapeTerm,not_escape_iff.mpr hc]
  by_cases hz : Escapes z
  · have hh : ¬ Cyclic z := fun h => not_escape_iff.mpr h hz
    simp [cycleTerm,escapeTerm,hz,he,hh]
  simp [cycleTerm,escapeTerm,hz,he,not_escape_iff.mp hz]

theorem scalar_identity : total = log (4/3) + cycleTotal + escapeTotal := by
  have hh := hasSum_ite_eq (1:ℕ) (log (4/3))
  rw [← named_total]
  exact (tsum_congr split_named).trans
    ((hh.add cycle_summable.hasSum).add escape_summable.hasSum).tsum_eq

theorem scalar_recovery :
    Tendsto board atTop (𝓝 (log (4/3) + cycleTotal + escapeTotal)) := by
  rw [← scalar_identity]
  exact board_limit

end
end Collatz.Histories
