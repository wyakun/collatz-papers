module
public import Crossings.Applications.Windows
public import Crossings.Finite.Encoding

/-! The order of the limits in the minimax formula.
A single rational parameter can describe both halves of a short block. -/
@[expose] public section
noncomputable section
namespace Crossings.Finite
open Finset Filter Geometry
open scoped Classical Topology

variable {k s L : ℕ} {C : Format} {β : ℝ}

/-- A block of radius L costs at most L log 4 in coefficient height. -/
theorem cover_by_centres (x N : ℕ) (a b : ℝ) (band : Band x N a b)
    (budget : L * Real.log 4 ≤ β*N) (cover : N ≤ s*(2*L+1)) :
    ∃ B : Finset ℂ, B.card ≤ s ∧ blocked x N a b β B = levels a b := by
  let j := fun t : ℕ => t*(2*L+1)+L
  let z := fun t : ℕ => px x (j t) * (step^[j t] x : ℚ)
  let B := (range s).image fun t => (z t : ℂ)
  refine ⟨B,card_image_le.trans (card_range s).le,?_⟩
  apply filter_true_of_mem
  intro m hm
  obtain ⟨am,mb⟩ := mem_levels.mp hm
  let i := hits x N m
  have hi : i < N := hits_lt (band.1.trans am.le) (mb.trans_le band.2.2)
  let t := i / (2*L+1)
  have ht : t < s := (Nat.div_lt_iff_lt_mul (by omega)).mpr (hi.trans_le cover)
  refine ⟨z t,mem_image_of_mem (fun t => (z t : ℂ)) (mem_range.mpr ht),?_⟩
  have h0 : along x (-z t) (j t) = 0 := by
    rw [along_eq]
    dsimp only [z]
    have := px_ne x (j t)
    field_simp
    ring
  have near : |(i : ℝ) - j t| ≤ (L : ℝ) := by
    have h : t*(2*L+1)+i%(2*L+1) = i := by
      rw [mul_comm]
      exact Nat.div_add_mod _ _
    have h' := Nat.mod_lt i (by omega : 0 < 2*L+1)
    rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
    exact_mod_cast (show i ≤ L+j t ∧ j t ≤ L+i from by unfold j; omega)
  refine (along_height x (-z t) i (j t)).trans ?_
  rw [h0]
  simpa using (mul_le_mul_of_nonneg_right near (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))).trans budget

theorem Mode.centre_min (mode : Mode) (hk : 0 < k) (f : FullFormat C)
    {x N : ℕ} {a b : ℝ} (band : Band x N a b) (hb : 0 ≤ β)
    (budget : L * Real.log 4 ≤ β*N) (cover : N ≤ s*(2*L+1)) :
    best s (mode.count k C x N a b β) = 0 := by
  obtain ⟨B,hB,e⟩ := cover_by_centres x N a b band budget cover
  apply Nat.eq_zero_of_le_zero
  apply (best_le _ hB).trans
  apply (mode.sandwich k C B band hb).2.trans
  apply (exactCount_le_unblocked k f _ _ _ _ _ _).trans
  simp [e,hk.ne']

theorem radius_exists (N : ℕ) (hb : 0 < β) (enough : Real.log 4 ≤ s * β) :
    ∃ L : ℕ, L * Real.log 4 ≤ β*N ∧ N ≤ s*(2*L+1) := by
  have p : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let L := ⌊β*N/Real.log 4⌋₊
  have q : (L:ℝ) ≤ β*N/Real.log 4 := Nat.floor_le (by positivity)
  refine ⟨L,(le_div_iff₀ p).mp q,?_⟩
  have u : β*N/Real.log 4 < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have lt : β*N/Real.log 4 ≤ ((2*L+1:ℕ):ℝ) := by
    push_cast
    linarith [show 0 ≤ (L:ℝ) by positivity]
  have le : (N:ℝ) ≤ (s:ℝ)*((2*L+1:ℕ):ℝ) := by
    calc
      _ = Real.log 4 * N / Real.log 4 := by field_simp
      _ ≤ s * β * N / Real.log 4 := by gcongr
      _ = s * (β*N/Real.log 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lt (by positivity)
  exact_mod_cast le

/-- All three minima vanish on every window for a sufficiently long
list at a fixed positive tolerance. No limiting profile is needed. -/
theorem Mode.budget_zero (mode : Mode) (hk : 0 < k) (f : FullFormat C)
    {x N : ℕ} {a b : ℝ} (band : Band x N a b) (hb : 0 < β)
    (enough : Real.log 4 ≤ s * β) :
    best s (mode.count k C x N a b β) = 0 := by
  obtain ⟨L,b,c⟩ := radius_exists N hb enough
  exact mode.centre_min hk f band hb.le b c

variable {U : Ultrafilter ℕ} {x N : ℕ → ℕ} {a b : ℕ → ℝ}

/-- The reversed limit for the same three counting conventions. -/
theorem Mode.reverse_limits (mode : Mode) (hk : 0 < k) (f : FullFormat C)
    (W : Window U (size N) N x)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n)) :
    (∀ β : ℝ, 0 < β → ∀ᶠ s in atTop, mode.F U k C x N a b s β = 0) ∧
    Tendsto (fun β => limUnder atTop (fun s => mode.F U k C x N a b s β))
      (𝓝[>] 0) (𝓝 0) := by
  have z (β : ℝ) (p : 0 < β) : ∀ᶠ s in atTop, mode.F U k C x N a b s β = 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.log 4 / β))]
      with s hs
    refine tendsto_nhds_unique (mode.F_lim W band k s C β) (tendsto_const_nhds.congr' ?_)
    filter_upwards [band] with n bn
    simp [Mode.rate,mode.budget_zero hk f bn p ((div_le_iff₀ p).mp hs)]
  refine ⟨z,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with β p
  have te : Tendsto (fun s => mode.F U k C x N a b s β) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((z β p).mono fun _ e => e.symm)
  exact te.limUnder_eq.symm

end Crossings.Finite
