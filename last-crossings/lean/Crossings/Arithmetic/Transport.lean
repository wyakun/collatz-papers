module
public import Crossings.Arithmetic.Growth

/-! The change-of-basis inequality for arbitrary small coefficients. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter External Set Submodule

open scoped Topology
namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)


variable {I J : Type*}

def grid (z : I → s.L) (g : J → s.K) (p : I × J) : s.L :=
  z p.1 * (g p.2).val

theorem grid_free {z : I → s.L} (hz : LinearIndependent s.K z)
    {g : J → s.K} (hg : LinearIndependent ℚ g) :
    LinearIndependent ℚ (s.grid z g) := by
  have f := (linearIndependent_smul hg hz).comp (Equiv.prodComm I J) (Equiv.prodComm I J).injective
  have eq : s.grid z g = (fun p : J × I => g p.1 • z p.2) ∘ Equiv.prodComm I J := by
    ext p
    change (z p.1 * (g p.2).val).val = ((g p.2).val * z p.1).val
    rw [mul_comm]
  rwa [eq]

theorem grid_w {z : I → s.L} (hz : LinearIndependent s.K z)
    {g : J → s.K} (hg : LinearIndependent ℚ g) (v : Place) (p : I × J) :
    s.w v (s.grid z g p) = s.w v (z p.1) := by
  have hn : (g p.2).val ≠ 0 := fun e => hg.ne_zero p.2 (Subtype.ext e)
  rw [grid,s.w_mul v (hz.ne_zero _) hn,s.w_small _ (g _).property,add_zero]

variable [Fintype I] [Fintype J]

theorem grid_sum {z : I → s.L} (hz : LinearIndependent s.K z)
    {g : J → s.K} (hg : LinearIndependent ℚ g) (v : Place) :
    ∑ p, s.w v (s.grid z g p) = Fintype.card J * ∑ i, s.w v (z i) := by
  simp only [s.grid_w hz hg,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]

theorem grid_mem {σ : Type*} [Fintype σ] (c : σ → s.K)
    (t : ℕ) (z : I → s.L) (a : I → σ) (b : s.L) (hb : ∑ i, c (a i) • z i = b)
    (j : Fin (Box.size c t)) :
    b * (Box.g c t j).val ∈ span ℚ (range (s.grid z (Box.g c (t+1)))) := by
  rw [← hb,Finset.sum_mul]
  apply sum_mem
  intro i _
  let u : s.K := c (a i) * Box.g c t j
  have h : u ∈ span ℚ (range (Box.g c (t+1))) := by
    rw [Box.gen]
    exact Box.multiply _ _ _ (Box.mem _ _ _)
  obtain ⟨d,hd⟩ := (mem_span_range_iff_exists_fun ℚ).mp h
  have eq : c (a i) • z i * (Box.g c t j).val = u • z i := by
    unfold u
    change (c (a i)).val * z i * (Box.g c t j).val =
      ((c (a i)).val * (Box.g c t j).val) * z i
    ring
  rw [eq,← hd,Finset.sum_smul]
  apply sum_mem
  intro l _
  rw [smul_assoc]
  have eq' : Box.g c (t+1) l • z i = s.grid z (Box.g c (t+1)) (i,l) :=
    mul_comm (Box.g c (t+1) l).val (z i)
  rw [eq']
  exact smul_mem _ _ (subset_span (mem_range_self _))

theorem grid_cost [Nonempty I] [Nonempty J] (S : Finset Place)
    {z : I → s.L} (hz : LinearIndependent s.K z)
    {g : J → s.K} (hg : LinearIndependent ℚ g) :
    s.A S (s.grid z g) ≤ s.A S z :=
  s.A_tensor S (g := fun j => (g j).val) hz.ne_zero
    (fun j e => hg.ne_zero j (Subtype.ext e)) (fun j => (g j).property)

theorem low_w (z : I → s.L) (v : Place) (i : I) :
    -(∑ j, s.h (z j)) ≤ s.w v (z i) := by
  have h := (s.abs_w_le v (z i)).trans (Finset.single_le_sum (f := fun j => s.h (z j))
    (fun _ _ => s.h_nonneg _) (Finset.mem_univ i))
  exact (abs_le.mp h).1

/-- Lemma 2.1. This version only needs membership in the fixed span
and independence at each place. -/
theorem transport [Nonempty I] (input : Schlickewei)
    (S : Finset Place) (hi : none ∈ S)
    (z : I → s.L) (hz : LinearIndependent s.K z)
    (b : Place → I → s.L)
    (hb : ∀ v ∈ S, LinearIndependent s.K (b v))
    (hs : ∀ v ∈ S, ∀ i, b v i ∈ span s.K (range z)) :
    ∑ v ∈ S, ∑ i, s.w v (b v i) ≤ Fintype.card I * s.A S z := by
  classical
  choose a ha using fun v : S => fun i =>
    (mem_span_range_iff_exists_fun s.K).mp (hs v v.property i)
  let c : S × I × I → s.K := fun p => a p.1 p.2.1 p.2.2
  let C := ∑ i, s.h (z i)
  let D := (S.card:ℝ) * (Fintype.card I * C)
  apply le_of_add_le_add_right (a := D)
  apply growth_barrier (Box.size c) _ (Box.pos c) (Box.bound c)
  intro t
  let g := Box.g c t
  let f := Box.g c (t+1)
  let _ : NeZero (Box.size c (t+1)) := ⟨(Box.pos _ _).ne'⟩
  have hf : LinearIndependent ℚ f := Box.free _ _
  have hg : LinearIndependent ℚ g := Box.free _ _
  have hm : ∀ v ∈ S, ∀ j, s.grid (b v) g j ∈ span ℚ (range (s.grid z f)) := by
    rintro v hv ⟨i,j⟩
    exact s.grid_mem c t z (fun k => (⟨v,hv⟩,i,k)) (b v i) (ha ⟨v,hv⟩ i) j
  have low (v : Place) (_ : v ∈ S) (p : I × Fin (Box.size c (t+1))) :
      -C ≤ s.w v (s.grid z f p) := by
    rw [s.grid_w hz hf]
    exact s.low_w z v p.1
  have h := s.fixed_incomplete input S hi (s.grid z f) (s.grid_free hz hf)
    (fun v => s.grid (b v) g) (fun v hv => s.grid_free (hb v hv) hg) hm C low
  have eq : (∑ v ∈ S, ∑ p, s.w v (s.grid (b v) g p)) =
      (Box.size c t:ℝ) * ∑ v ∈ S, ∑ i, s.w v (b v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [s.grid_sum (hb v hv) hg,Fintype.card_fin]
  rw [eq] at h
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
  have cost := mul_le_mul_of_nonneg_left (s.grid_cost S hz hf)
    (show (0:ℝ) ≤ (Fintype.card I:ℝ) * (Box.size c (t+1):ℝ) by positivity)
  unfold D
  linarith only [h,cost]

end Scale
end Crossings.Arithmetic
