module
public import Crossings.Finite.Balance

/-! Dates and inserted observations in the ordinary, unshortened orbit.
The projection to the shortcut clock is nonexpanding and at most
two-to-one. Both properties are used in tuple counting. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {x N i j : ℕ} {S : Finset ℕ} {β : ℝ}

def ordinaryStep (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else 3*n+1

/-- Ordinary time at the start of a shortcut step. -/
def offset (x i : ℕ) : ℕ := i + (odds x i).card

theorem offset_succ (x i : ℕ) :
    offset x (i+1) = offset x i + 1 + if IsOdd x i then 1 else 0 := by
  rw [offset,offset,odds_succ]
  omega

@[simp] theorem offset_zero (x : ℕ) : offset x 0 = 0 := by simp [offset,odds]

theorem offset_strict (x : ℕ) : StrictMono (offset x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [offset_succ]
  omega

theorem offset_exists (x j : ℕ) : ∃ i : ℕ, j < offset x (i+1) :=
  ⟨j,by unfold offset; omega⟩

def project (x j : ℕ) := Nat.find (offset_exists x j)

theorem project_spec (x j : ℕ) :
    offset x (project x j) ≤ j ∧ j < offset x (project x j + 1) := by
  refine ⟨?_,Nat.find_spec (offset_exists x j)⟩
  by_cases z : project x j = 0
  · simp [z]
  · have h : ¬ j < offset x (project x j - 1 + 1) :=
      Nat.find_min (offset_exists x j) (show project x j - 1 < project x j by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact le_of_not_gt h

theorem project_lt (x j i : ℕ) : project x j < i ↔ j < offset x i := by
  obtain ⟨l,u⟩ := project_spec x j
  exact ⟨fun e => u.trans_le ((offset_strict x).monotone e),
    fun e => (offset_strict x).lt_iff_lt.mp (l.trans_lt e)⟩

theorem project_at (x i : ℕ) : project x (offset x i) = i := by
  have l := project_lt x (offset x i) i
  have u := (project_lt x (offset x i) (i+1)).mpr (offset_strict x (by omega))
  omega

theorem project_after (e : IsOdd x i) : project x (offset x i+1) = i := by
  have l := project_lt x (offset x i+1) i
  have u := (project_lt x (offset x i+1) (i+1)).mpr
    (by rw [offset_succ,ite_eq_left e]; omega)
  omega

theorem project_cases (x j : ℕ) :
    j = offset x (project x j) ∨
      j = offset x (project x j)+1 ∧ IsOdd x (project x j) := by
  obtain ⟨l,u⟩ := project_spec x j
  rw [offset_succ] at u
  by_cases e : IsOdd x (project x j)
  · rw [ite_eq_left e] at u
    exact or_iff_not_imp_left.mpr (fun ne => ⟨by omega,e⟩)
  · rw [ite_eq_right e] at u
    exact Or.inl (by omega)

theorem project_mono (x : ℕ) : Monotone (project x) := by
  intro i j ij
  exact Nat.le_of_lt_succ ((project_lt x i _).mpr (ij.trans_lt (project_spec x j).2))

theorem project_lip (x i j : ℕ) :
    |(project x j:ℝ)-project x i| ≤ |(j:ℝ)-i| := by
  wlog l : i ≤ j generalizing i j
  · rw [abs_sub_comm,abs_sub_comm (j:ℝ)]
    exact this j i (le_of_not_ge l)
  have q := project_mono x l
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr q)),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr l))]
  rcases q.eq_or_lt with e|lt
  · rw [e,sub_self]
    exact sub_nonneg.mpr (Nat.cast_le.mpr l)
  have sub : odds x (project x i+1) ⊆ odds x (project x j) := by
    intro n hn
    exact mem_odds.mpr ⟨(mem_odds.mp hn).1.trans_le lt,(mem_odds.mp hn).2⟩
  have t := card_le_card sub
  have a := (project_spec x i).2
  have b := (project_spec x j).1
  unfold offset at a b
  have w : (project x j:ℝ) + i ≤ j + project x i := by
    exact_mod_cast (show project x j + i ≤ j + project x i by omega)
  linarith

def ordinary (x j : ℕ) : Point :=
  let p := shortcut x (project x j)
  if j = offset x (project x j) then p else attached p

theorem ordinary_at (x i : ℕ) :
    ordinary x (offset x i) = shortcut x i := by simp [ordinary,project_at]

theorem ordinary_after (e : IsOdd x i) :
    ordinary x (offset x i+1) = attached (shortcut x i) := by
  simp [ordinary,project_after e]

theorem ordinary_offset (x i : ℕ) :
    ordinaryStep^[offset x i] x = step^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [offset_succ,iterate_succ_apply' step]
    split
    next p =>
      rw [iterate_succ_apply',iterate_succ_apply',ih]
      have v (n : ℕ) (hn : n % 2 = 1) : ordinaryStep (ordinaryStep n) = step n := by
        rw [ordinaryStep,ordinaryStep,ite_eq_right (show n % 2 ≠ 0 by omega),
          ite_eq_left (show (3*n+1)%2=0 by omega),step,ite_eq_right (by omega)]
      exact v _ p
    next p =>
      rw [Nat.add_zero,iterate_succ_apply',ih]
      unfold IsOdd at p
      rw [ordinaryStep,step,ite_eq_left (by omega),ite_eq_left (by omega)]

theorem ordinary_n (x j : ℕ) : (ordinary x j).n = ordinaryStep^[j] x := by
  rcases project_cases x j with u|⟨u,p⟩
  · conv_lhs => rw [u,ordinary_at]
    conv_rhs => rw [u,ordinary_offset]
    rfl
  · conv_lhs => rw [u,ordinary_after p]
    conv_rhs => rw [u,iterate_succ_apply',ordinary_offset]
    unfold IsOdd at p
    rw [ordinaryStep,ite_eq_right (by omega)]
    rfl

def lifts (x : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (offset x) ∪ (S.filter (IsOdd x)).image (fun i => offset x i + 1)

@[simp] theorem mem_lifts : j ∈ lifts x S ↔ project x j ∈ S := by
  constructor
  · intro h
    rcases mem_union.mp h with l|r
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp l
      rwa [project_at]
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp r
      obtain ⟨s,p⟩ := mem_filter.mp hi
      rwa [project_after p]
  · intro h
    rcases project_cases x j with u|⟨u,p⟩
    · exact mem_union.mpr <| Or.inl (mem_image.mpr ⟨_,h,u.symm⟩)
    · exact mem_union.mpr <| Or.inr (mem_image.mpr ⟨_,mem_filter.mpr ⟨h,p⟩,u.symm⟩)

theorem lift_card (x : ℕ) (S : Finset ℕ) :
    (lifts x S).card = S.card + (S.filter (IsOdd x)).card := by
  have d : Disjoint (S.image (offset x))
      ((S.filter (IsOdd x)).image (fun i => offset x i + 1)) := by
    rw [disjoint_left]
    intro j h t
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,e⟩ := mem_image.mp t
    have l := project_after (mem_filter.mp hb).2
    rw [e,project_at] at l
    subst b
    omega
  have inj : Injective (fun i => offset x i + 1) :=
    fun _ _ h => (offset_strict x).injective (Nat.add_right_cancel h)
  rw [lifts,card_union_of_disjoint d,card_image_of_injective _ (offset_strict x).injective,
    card_image_of_injective _ inj]

theorem lift_size (x : ℕ) (S : Finset ℕ) : (lifts x S).card ≤ 2*S.card := by
  rw [lift_card]
  have h := card_filter_le S (IsOdd x)
  omega

theorem lift_sub (l : S ⊆ range N) : lifts x S ⊆ range (offset x N) := by
  intro j h
  exact mem_range.mpr ((project_lt _ _ _).mp (mem_range.mp (l (mem_lifts.mp h))))

theorem lifts_range (x N : ℕ) : lifts x (range N) = range (offset x N) := by
  ext j
  rw [mem_lifts,mem_range,project_lt,mem_range]

theorem attached_height (p : Point) : bits (attached p).n ≤ bits p.n + 2 := by
  have e : (((3*p.n+1:ℕ):ℝ)+1) ≤ 2^2 * ((p.n:ℝ)+1) := by
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) p.n]
  have h := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  push_cast at h
  change bits (3*p.n+1) ≤ _
  rw [bits,bits,div_le_iff₀ log_two_pos,add_mul,div_mul_cancel₀ _ log_two_pos.ne']
  push_cast
  linarith

theorem ordinary_height (x i : ℕ) :
    bits (ordinary x i).n ≤ levelAt x (project x i) + 2 := by
  unfold ordinary
  dsimp only
  split
  · exact le_add_of_nonneg_right (by norm_num)
  · exact attached_height _

theorem ordinary_jump (x j : ℕ) :
    Jump (Real.log 3) (shortcut x (project x j)) (ordinary x j) := by
  unfold ordinary
  dsimp only
  split
  · exact (Jump.refl _).mono log_three_pos.le
  · exact attached_jump _


theorem ordinary_projects (hx : 0 < x) (bp : 0 ≤ β) (np : 1 ≤ (N:ℝ))
    (bd : ∀ i ∈ S, levelAt x i ≤ 3*N) :
    Projects x (offset x N) (ordinary x) (project x) (lifts x S) S loading β (β*(5*N)) := by
  refine ⟨fun _ h => mem_lifts.mp h,?_,?_,?_,?_⟩
  · intro F
    have sub : ((lifts x S).filter fun i => project x i ∈ F) ⊆ lifts x F :=
      fun _ h => mem_lifts.mpr (mem_filter.mp h).2
    exact_mod_cast (card_le_card sub).trans (lift_size x F)
  · intro i hi
    exact mul_le_mul_of_nonneg_left
      (by linarith [ordinary_height x i,bd _ (mem_lifts.mp hi)]) bp
  · intro i _
    exact allowance_height bp hx (ordinary_height x i)
  intro i _ j mv
  have m := project_lip x i j
  have low := mul_le_mul_of_nonneg_right (m.trans mv.2) cost_pos.le
  apply ((shortcut_jump x (project x i) (project x j)).trans (ordinary_jump x j)).mono
  exact le_trans (by gcongr) (allowance_jump bp hx (ordinary_height x i))

theorem Effective.ordinary_count {k s : ℕ} {C : Format} {ε : ℝ} {B : Finset ℂ}
    (h : Effective k s C x N S loading β ε)
    (hx : 0 < x) (bp : 0 ≤ β) (np : 1 ≤ (N:ℝ)) (b : B.card ≤ s)
    (sub : S ⊆ range N) (bd : ∀ i ∈ S, levelAt x i ≤ 3*N) :
    (max ((S.card:ℝ) + (S.filter (IsOdd x)).card - ε*N) 0)^k ≤
      scaledCount k C B (ordinary x) (offset x N) (range (offset x N)) β := by
  have t := h (ordinary_projects hx bp np bd) b
  rw [lift_card,Nat.cast_add] at t
  exact t.trans (Nat.cast_le.mpr (scaled_mono (lift_sub sub)))

end Finite
end Crossings
