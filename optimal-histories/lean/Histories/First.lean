module

public import Histories.Orbits
public import Histories.PathTail

/-! A uniform first-meeting bound. The phase is unrestricted. Only the threshold and the base orbit enter the bound. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

def infinityCost (x : ℕ) := ⨆ n, cost n x
def Below (x : ℕ) (b : ℝ) := ∃ n, b < cost n x
def roof (x : ℕ) := {b : ℝ | Escapes x ∧ b = infinityCost x}

def First (x z n k : ℕ) :=
  U^[n] x = U^[k] z ∧ (0 < n → 0 < k → U^[n-1] x ≠ U^[k-1] z)

lemma cost_pos (hx : x%2 = 1) (hn : 0 < n) : 0 < cost n x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [cost_cons]
  exact add_pos_of_pos_of_nonneg (toll_pos hx) (cost_nn _ _)

lemma cost_bdd (hx : x%2 = 1) (he : Escapes x) : BddAbove (Set.range fun n => cost n x) := by
  refine ⟨25000,?_⟩
  rintro _ ⟨n,rfl⟩
  exact path_bound hx (he.simple n)

lemma infinity_limit (hx : x%2 = 1) (he : Escapes x) :
    Tendsto (fun n => cost n x) atTop (𝓝 (infinityCost x)) :=
  tendsto_atTop_ciSup (cost_mono x) (cost_bdd hx he)

lemma cost_lt_infinity (hx : x%2 = 1) (he : Escapes x) (n : ℕ) :
    cost n x < infinityCost x := by
  refine lt_of_lt_of_le ?_ (le_ciSup (cost_bdd hx he) (n+1))
  rw [cost_succ]
  exact lt_add_of_pos_right _ (toll_pos (odd_iter hx _))

lemma cycle_multiple (hp : IsPeriodicPt U r x) (d : ℕ) :
    cost (r*d) x = d * cost r x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : U^[r*d] x = x := hp.mul_const d
    rw [Nat.mul_succ,cost_add,he,ih,Nat.cast_succ]
    ring

theorem Cyclic.above (hc : Cyclic x) (hx : x%2 = 1) (b : ℝ) : Below x b := by
  obtain ⟨m,h⟩ := hc.returns
  obtain ⟨n,hn⟩ := exists_nat_gt (b / cost (period x) (U^[m] x))
  have he := (div_lt_iff₀ (cost_pos (odd_iter hx m) h.1)).mp hn
  refine ⟨m+period x*n,?_⟩
  rw [cost_add,cycle_multiple h.2]
  exact he.trans_le (le_add_of_nonneg_left (cost_nn _ _))

theorem below_iff (hx : x%2 = 1) (he : Escapes x) (b : ℝ) :
    Below x b ↔ b < infinityCost x := by
  constructor
  · rintro ⟨n,hn⟩
    exact hn.trans (cost_lt_infinity hx he n)
  intro h
  exact ((infinity_limit hx he).eventually (lt_mem_nhds h)).exists

lemma first_reduce (h : U^[n] x = U^[k] z) :
    ∃ a b d, n = a+d ∧ k = b+d ∧ First x z a b := by
  induction n generalizing k with
  | zero => exact ⟨0,k,0,rfl,rfl,h,by omega⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨n+1,0,0,rfl,rfl,h,by omega⟩
    | succ k =>
      by_cases he : U^[n] x = U^[k] z
      · obtain ⟨a,b,d,h₁,h₂,hf⟩ := ih he
        exact ⟨a,b,d+1,by omega,by omega,hf⟩
      exact ⟨n+1,k+1,0,rfl,rfl,h,fun _ _ => he⟩

lemma First.simple (hf : First x z n k) (hn : m < n) (hr : Returns x m r) : Simple k z := by
  have no : ∀ i j : ℕ, i < j → j < k → U^[i] z ≠ U^[j] z := by
    intro i j hij hj he
    have ht := (return_at hij he).later (show i ≤ k-1 by omega)
    have hx := hr.later (show m ≤ n-1 by omega)
    apply hf.2 (by omega) (by omega)
    apply hx.2.eq_of_apply_eq ht.2 hx.1 ht.1
    rw [← iterate_succ_apply' U (n-1) x,← iterate_succ_apply' U (k-1) z,
        show (n-1).succ=n by omega,show (k-1).succ=k by omega]
    exact hf.1
  intro i j hi hj he
  rcases lt_trichotomy i j with h|h|h
  · exact (no i j h hj he).elim
  · exact h
  exact (no j i h hi he.symm).elim

lemma First.excludes (hf : First x z n k) (he : Escapes x)
    (h : U^[a] x = U^[b] (U^[j] z)) (ha : a < n) (hj : j < k) : False := by
  rw [← it_add] at h
  have hb := he.phase hf.1 h
  apply hf.2 (by omega) (by omega)
  have h' := extend_meet h (n-1-a)
  rwa [show a+(n-1-a)=n-1 by omega,show j+b+(n-1-a)=k-1 by omega] at h'

lemma Escapes.avoid (he : Escapes x) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ z k, First x z n k → ∀ j < k, M ≤ U^[j] z := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ w ∈ range M,
      Meets x w → ∃ a b, a < n ∧ U^[a] x = U^[b] w := by
    apply (eventually_all_finset _).mpr
    intro w _
    by_cases hw : Meets x w
    · obtain ⟨a,b,e⟩ := hw
      filter_upwards [eventually_gt_atTop a] with n hn using fun _ => ⟨a,b,hn,e⟩
    exact Eventually.of_forall fun _ h' => (hw h').elim
  filter_upwards [h] with n hn
  intro z k hf j hj
  by_contra! ht
  obtain ⟨a,b,ha,hb⟩ := hn _ (mem_range.mpr ht)
    (Meets.trans ⟨n,k,hf.1⟩ (meets_iter j z))
  exact hf.excludes he hb ha hj

theorem late_first (hx : x%2 = 1) {c : ℝ} (hc : Below x c) :
    ∀ᶠ n : ℕ in atTop, ∀ z k, z%2 = 1 → First x z n k → c < cost n x - cost k z := by
  by_cases he : Escapes x
  · obtain ⟨a,ha⟩ := hc
    obtain ⟨M,hM⟩ := small_cost (sub_pos.mpr ha)
    filter_upwards [he.avoid M,eventually_ge_atTop a] with n h hn
    intro z k hz hf
    have hs := (he.transfer ⟨n,k,hf.1⟩).simple k
    linarith only [hM hz hs (h z k hf),cost_mono x hn]
  obtain ⟨m,hm⟩ := (not_escape_iff.mp he).returns
  obtain ⟨a,ha⟩ := (not_escape_iff.mp he).above hx (c+25000)
  filter_upwards [eventually_gt_atTop m,eventually_ge_atTop a] with n hn hn'
  intro z k hz hf
  linarith only [ha,path_bound hz (hf.simple hn hm),cost_mono x hn']

end
end Collatz.Histories
