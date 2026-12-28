module

public import Histories.Phase
public import Mathlib.Topology.DerivedSet
public import Mathlib.Order.WellFoundedSet

/-! At a fixed horizon an energy can be approached by different energies only from above. Every such limit deletes at least one initial step. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

variable {c d : ℝ}

lemma significant_endpoint (k : ℕ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ z, z%2 = 1 → c ≤ cost k z → U^[k] z < M := by
  induction k generalizing c with
  | zero =>
    refine ⟨0,fun z _ h => ?_⟩
    rw [cost_zero] at h
    exact (hc.not_ge h).elim
  | succ k ih =>
    obtain ⟨M,hM⟩ := ih (half_pos hc)
    obtain ⟨N,hN⟩ := toll_small (half_pos hc)
    refine ⟨2*(M+N+1),?_⟩
    intro z hz h
    have h₁ : U^[k] z < M+N := by
      by_contra! hu
      have h₂ := hN _ (show N ≤ U^[k] z by omega)
      rw [cost_succ] at h
      have := hM z hz (by linarith)
      omega
    obtain ⟨_,a,ha,he⟩ := odd_step (odd_iter hz k)
    have ht := Nat.mul_le_mul_right (U (U^[k] z))
      (show 2 ≤ 2^a by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha)
    rw [he] at ht
    rw [iterate_succ_apply']
    omega

lemma significant_last (k : ℕ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ z, z%2 = 1 → c ≤ cost (k+1) z → U^[k] z < M := by
  obtain ⟨M,hM⟩ := significant_endpoint k (half_pos hc)
  obtain ⟨N,hN⟩ := toll_small (half_pos hc)
  refine ⟨M+N,?_⟩
  intro z hz h
  by_contra! hu
  have h₂ := hN _ (show N ≤ U^[k] z by omega)
  rw [cost_succ] at h
  have := hM z hz (by linarith)
  omega

def Shorter (y k : ℕ) (c : ℝ) :=
  ∃ j w, j < k ∧ UnitOdd w ∧ U^[j] w = y ∧ cost j w = c

/-- One-sided local description of the energies, also at zero. -/
theorem cost_local (k : ℕ) (y : ℕ) (c : ℝ) :
    ∀ᶠ d in 𝓝 c, ∀ z, z%2 = 1 → U^[k] z = y → cost k z = d →
      c ≤ d ∧ (c < d → Shorter y k c) := by
  induction k generalizing c y with
  | zero =>
    by_cases h : c = 0
    · subst c
      exact Eventually.of_forall fun d z _ _ e => by rw [← e,cost_zero]; simp
    filter_upwards [eventually_ne_nhds h] with d hd z _ _ e
    exact (hd (e.symm.trans (cost_zero z))).elim
  | succ k ih =>
    rcases lt_trichotomy c 0 with h|h|h
    · filter_upwards [gt_mem_nhds h] with d hd z _ _ e
      exact (hd.not_ge (e ▸ cost_nn _ _)).elim
    · subst c
      refine Eventually.of_forall ?_
      intro d z _ e hd
      have hy : UnitOdd y := e ▸ unit_iter z (Nat.succ_pos k)
      exact ⟨hd ▸ cost_nn _ _,fun _ => ⟨0,y,Nat.succ_pos _,hy,rfl,cost_zero _⟩⟩
    obtain ⟨M,hM⟩ := significant_last k (half_pos h)
    have hl : ∀ᶠ d in 𝓝 c, ∀ w ∈ range M, ∀ z, z%2 = 1 → U^[k] z = w →
        cost k z = d - toll w → c - toll w ≤ d - toll w ∧
          (c - toll w < d - toll w → Shorter w k (c - toll w)) := by
      apply (eventually_all_finset _).mpr
      intro w _
      exact (tendsto_id.sub_const (toll w)).eventually (ih w (c-toll w))
    filter_upwards [lt_mem_nhds (half_lt_self h),hl] with d hd hl' z hz he hcost
    obtain ⟨h₁,h₂⟩ := hl' _ (mem_range.mpr (hM z hz (by linarith))) z hz rfl
      (by rw [cost_succ] at hcost; linarith)
    refine ⟨by linarith only [h₁],?_⟩
    intro hcd
    obtain ⟨j,w,hj,hw,e,g⟩ := h₂ (by linarith only [hcd])
    exact ⟨j+1,w,by omega,hw,by rw [iterate_succ_apply',e,← iterate_succ_apply' U,he],
      by rw [cost_succ,e,g]; ring⟩

/-- Below the roof, nearby normalized points lie to the left and
a nonconstant approach forces a later unit source. -/
theorem future_local (hx : x%2 = 1) (i : ℤ) (hc : Below x c) :
    ∀ᶠ d in 𝓝 c, d ∈ future x i → d ≤ c ∧ (d < c → c ∈ futureUnits x (i+1)) := by
  obtain ⟨n,hn⟩ := hc
  obtain ⟨b,hb,hb'⟩ := exists_between hn
  obtain ⟨N,hN⟩ := common_time hx (c := b) ⟨n,hb'⟩
  let M := N + (-i).toNat + 1
  have hl : ∀ᶠ d in 𝓝 c, ∀ k ∈ range M, ∀ z, z%2 = 1 → U^[k] z = U^[N] x →
      cost k z = cost N x - d → cost N x - c ≤ cost N x - d ∧
        (cost N x - c < cost N x - d → Shorter (U^[N] x) k (cost N x - c)) := by
    apply (eventually_all_finset _).mpr
    intro k _
    exact (tendsto_const_nhds.sub tendsto_id).eventually (cost_local k (U^[N] x) (cost N x-c))
  filter_upwards [gt_mem_nhds hb,hl] with d hd h
  rintro ⟨l,hi,z,hz⟩
  obtain ⟨k,hk,he,hc⟩ := hN hz hd.le
  obtain ⟨h₁,h₂⟩ := h k (mem_range.mpr (by unfold M; omega)) z hz.1 he.symm
    (by linarith only [hc])
  refine ⟨by linarith only [h₁],?_⟩
  intro hdc
  obtain ⟨j,w,hj,hw,e,g⟩ := h₂ (by linarith only [hdc])
  exact ⟨(N:ℤ)-j,by omega,w,⟨hw.1,N,j,rfl,e.symm,by linarith only [g]⟩,hw.2⟩

end
end Collatz.Histories
