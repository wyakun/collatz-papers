module

public import Histories.First
public import Histories.Predecessor

/-! Logarithmic phase coordinates. A segment can always be extended to a later common time without changing its coordinate. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {i l : ℤ} {c d : ℝ}

/-- A source, phase and log coordinate. The base-odd hypothesis is carried by the results. -/
def Point (x : ℕ) (i : ℤ) (z : ℕ) (c : ℝ) :=
  z%2 = 1 ∧ ∃ n k : ℕ, (n:ℤ)-k = i ∧ U^[n] x = U^[k] z ∧ cost n x - cost k z = c

def points (x : ℕ) (i : ℤ) := {c | ∃ z, Point x i z c}
def units (x : ℕ) (i : ℤ) := {c | ∃ z, Point x i z c ∧ z%3 ≠ 0}
def future (x : ℕ) (i : ℤ) := {c | ∃ l, i ≤ l ∧ c ∈ points x l}
def futureUnits (x : ℕ) (i : ℤ) := {c | ∃ l, i ≤ l ∧ c ∈ units x l}

lemma points_subset (x : ℕ) (i : ℤ) : points x i ⊆ future x i :=
  fun _ h => ⟨i,le_rfl,h⟩

lemma units_subset (x : ℕ) (i : ℤ) : units x i ⊆ points x i :=
  fun _ ⟨z,h,_⟩ => ⟨z,h⟩

lemma future_mono (x : ℕ) (h : i ≤ l) : future x l ⊆ future x i :=
  fun _ ⟨j,hj,ha⟩ => ⟨j,h.trans hj,ha⟩

lemma unit_points (x : ℕ) (i : ℤ) : (units x i).Nonempty := by
  let n := i.toNat + 1
  let k := (-i).toNat + 1
  obtain ⟨z,hz,h⟩ := unit_history (unit_iter x (show 0 < n by unfold n; omega)) k
  exact ⟨_,z,⟨hz.1,n,k,by unfold n k; omega,h.symm,rfl⟩,hz.2⟩

lemma Point.meets (h : Point x i z c) : Meets x z := by
  obtain ⟨_,n,k,_,he,_⟩ := h
  exact ⟨_,_,he⟩

lemma Point.below (hx : x%2 = 1) (h : Point x i z c) : Below x c := by
  obtain ⟨_,n,k,_,_,rfl⟩ := h
  refine ⟨n+1,?_⟩
  rw [cost_succ]
  linarith only [cost_nn k z,toll_pos (odd_iter hx n)]

lemma future_below (hx : x%2 = 1) (h : c ∈ future x i) : Below x c := by
  obtain ⟨_,_,_,hz⟩ := h
  exact hz.below hx

lemma advance (e : U^[n] x = U^[k] z) (a : ℕ) :
    cost (n+a) x - cost (k+a) z = cost n x - cost k z := by
  rw [cost_add,cost_add,e]
  ring

lemma Point.first (h : Point x i z c) :
    ∃ n k : ℕ, (n:ℤ)-k = i ∧ First x z n k ∧ cost n x - cost k z = c := by
  obtain ⟨_,n,k,hi,he,rfl⟩ := h
  obtain ⟨a,b,j,rfl,rfl,hf⟩ := first_reduce he
  exact ⟨a,b,by omega,hf,(advance hf.1 j).symm⟩

lemma point_at (h : U^[n] x = U^[k] z) (hc : cost n x - cost k z = c)
    (ht : n ≤ m) (hs : n + b = m + k) :
    U^[m] x = U^[b] z ∧ cost m x - cost b z = c := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show b=k+d by omega]
  exact ⟨extend_meet h d,(advance h d).trans hc⟩

theorem Point.eventually (h : Point x i z c) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (n:ℤ)-k = i ∧ U^[n] x = U^[k] z ∧
      cost n x - cost k z = c := by
  obtain ⟨_,n,k,hi,he,hc⟩ := h
  filter_upwards [eventually_ge_atTop n] with m hm
  exact ⟨k+(m-n),by omega,point_at he hc hm (by omega)⟩

lemma Point.equal (h : Point x i z c) (h' : Point x i z d) : c = d := by
  obtain ⟨n,⟨k,hk,_,hc⟩,j,hj,_,hd⟩ := (h.eventually.and h'.eventually).exists
  rw [show j=k by omega] at hd
  exact hc.symm.trans hd

theorem Point.unique (h : Point x i z c) (h' : Point x i u c) : z = u := by
  obtain ⟨n,⟨k,hk,he,hc⟩,j,hj,hf,hd⟩ := (h.eventually.and h'.eventually).exists
  have e : j = k := by omega
  subst j
  have ht : cost k z = cost k u := by linarith only [hc,hd]
  rw [energy_gain h.1,energy_gain h'.1,← he,← hf,sub_right_inj] at ht
  exact price_unique h.1 h'.1 (log_injOn_pos
    (Set.mem_Ioi.mpr (mul_pos (gain_pos _ _) (real_pos h.1)))
    (Set.mem_Ioi.mpr (mul_pos (gain_pos _ _) (real_pos h'.1))) ht)

lemma point_units_back (h : Point x (i+1) z c) (hy : y%2 = 1) (he : U y = z) :
    Point x i y (c - toll y) := by
  obtain ⟨_,n,k,hi,h,hc⟩ := h
  refine ⟨hy,n,k+1,by omega,by rw [iterate_succ_apply,he,← h],?_⟩
  rw [cost_cons,he]
  linarith only [hc]

lemma Point.forward (h : Point x i z c) (k : ℕ) :
    Point x (i+k) (U^[k] z) (c+cost k z) := by
  obtain ⟨n,m,hi,he,hc⟩ := h.eventually.exists
  have hs := advance he k
  refine ⟨odd_iter h.1 k,n+k,m,by omega,?_,?_⟩
  · rw [it_add,he,← it_add,Nat.add_comm,it_add]
  rw [Nat.add_comm m k,cost_add k m] at hs
  linarith only [hc,hs]

lemma Point.escape_eq (h : Point x i z c) (hx : x%2 = 1) (he : Escapes x) :
    c = infinityCost x - infinityCost z := by
  have hz := he.transfer h.meets
  obtain ⟨ho,n,k,_,e,hc⟩ := h
  have ht := ((tendsto_add_atTop_iff_nat n).mpr (infinity_limit hx he)).sub
    ((tendsto_add_atTop_iff_nat k).mpr (infinity_limit ho hz))
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht (Eventually.of_forall ?_)
  intro a
  simp only [Nat.add_comm a n,Nat.add_comm a k]
  exact ((advance e a).trans hc).symm

/-- The cutoff in base time is uniform even without a lower bound on phase. -/
theorem common_time (hx : x%2 = 1) (hc : Below x c) :
    ∃ N : ℕ, ∀ ⦃i z d⦄, Point x i z d → d ≤ c →
      ∃ k : ℕ, (N:ℤ)-k = i ∧ U^[N] x = U^[k] z ∧ cost N x - cost k z = d := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (late_first hx hc)
  refine ⟨N,?_⟩
  intro i z d hp hd
  obtain ⟨n,k,hi,hf,he⟩ := hp.first
  have hn : n ≤ N := by
    by_contra! ht
    exact (hN n ht.le z k hp.1 hf).not_ge (he.trans_le hd)
  exact ⟨k+(N-n),by omega,point_at hf.1 he hn (by omega)⟩

end
end Collatz.Histories
