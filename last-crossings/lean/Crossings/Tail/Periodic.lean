module
public import Crossings.Tail.Signed
public import Crossings.PrescriptionBridge.Data

/-! Periodic tails and their single shared parameter. -/
@[expose] public section
noncomputable section
namespace Crossings.Tail
open Crossings.Finite Finset Function Filter
open scoped Classical Topology

variable {l m x M j i : ℕ} {C : Format} {h : ℝ}

/-- The fixed point of the affine map of the background word. -/
def fixed (l m : ℕ) : ℚ :=
  intercept l (block l m none) / ((2:ℚ)^l-3^m)

/-- The rational state at each phase of a periodic copy of the background. -/
def phase (l m : ℕ) (r : Fin l) : ℚ :=
  let w := block l m none ∘ Fin.castLE r.isLt.le
  ((3:ℚ)^ones w * fixed l m + intercept r w) / 2^r.val

def parameter (x l m j : ℕ) : ℚ :=
  px x (l*j) * ((step^[l*j] x : ℚ) - fixed l m)

theorem start (x l m j : ℕ) :
    along x (-parameter x l m j) (l*j) = fixed l m := by
  unfold along parameter px
  field_simp
  ring

theorem fixed_eq (hl : 0 < l) (hv : 0 < velocity l m) :
    2^l * fixed l m = 3^m * fixed l m + intercept l (block l m none) := by
  have rise : (l:ℝ) < gamma*m := by
    unfold velocity at hv
    have e := (lt_div_iff₀ (show 0 < (l:ℝ) by positivity)).mp
      (show 1 < gamma*m/l by linarith)
    simpa using e
  have ne : (2:ℚ)^l - 3^m ≠ 0 := sub_ne_zero.mpr (ne_of_lt
    (by exact_mod_cast block_expansion rise))
  unfold fixed
  field_simp
  ring

def Periodic (x l m j M : ℕ) : Prop :=
  ∀ k, j ≤ k → k < M → word l (step^[l*k] x) = block l m none

theorem Periodic.aligned (p : Periodic x l m j M) (hm : 2 ≤ m) (hu : m < l)
    (hv : 0 < velocity l m) {k : ℕ} (lo : j ≤ k) (hi : k ≤ M) :
    along x (-parameter x l m j) (l*k) = fixed l m := by
  induction k, lo using Nat.le_induction with
  | base => exact start _ _ _ _
  | succ k hk ih =>
    have e := along_word x (-parameter x l m j) (l*k) l
    rw [p k hk hi, block_ones hm hu, ih (by omega), ← Nat.mul_succ] at e
    apply mul_left_cancel₀ (show (2:ℚ)^l ≠ 0 by positivity)
    rw [e, fixed_eq (by omega) hv]

theorem Periodic.along_phase (p : Periodic x l m j M) (hm : 2 ≤ m) (hu : m < l)
    (hv : 0 < velocity l m) (lo : l*j ≤ i) (hi : i < l*M) :
    ∃ r : Fin l, along x (-parameter x l m j) i = phase l m r := by
  have lp : 0 < l := by omega
  let k := i/l
  let r : Fin l := ⟨i%l, Nat.mod_lt i lp⟩
  have kl : j ≤ k := (Nat.le_div_iff_mul_le lp).mpr (by rwa [Nat.mul_comm])
  have ku : k < M := (Nat.div_lt_iff_lt_mul lp).mpr (by rwa [Nat.mul_comm])
  have e : l*k + r.val = i := Nat.div_add_mod _ _
  have eq := along_word x (-parameter x l m j) (l*k) r.val
  have pref : word r.val (step^[l*k] x) = block l m none ∘ Fin.castLE r.isLt.le := by
    rw [← p k kl ku]
    rfl
  rw [e, pref, p.aligned hm hu hv kl ku.le] at eq
  refine ⟨r,?_⟩
  unfold phase
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans eq)

/-- The same complex number, obtained from the state at the beginning
of the periodic tail, excludes all its states in the finite format. -/
theorem Periodic.obstruct (p : Periodic x l m j M) (hm : 2 ≤ m) (hu : m < l)
    (hv : 0 < velocity l m) (f : FullFormat C) (hr : ∀ r, Offset C h (phase l m r)) :
    Obstruction C {(parameter x l m j : ℂ)} h x (l*M) (l*j) := by
  intro i lo hi
  obtain ⟨r,he⟩ := p.along_phase hm hu hv lo hi
  refine ⟨_,_,f.primes i (ones (word i x)),.inr (mem_singleton_self _),_,hr r,?_⟩
  rw [← he, along]
  push_cast
  ring

def PhaseSupport (C : Format) (l m : ℕ) : Prop :=
  ∀ r : Fin l, Supported C (phase l m r)

theorem offsets_of_height
    (hh : (∑ r : Fin l, ratHeight (phase l m r)) ≤ h) :
    ∀ r, Offset C h (phase l m r) := by
  intro r
  exact offset_height ((single_le_sum (f := fun r => ratHeight (phase l m r))
    (fun _ _ => Arithmetic.ht_nonneg _) (mem_univ r)).trans hh) _

theorem PhaseSupport.offsets (p : PhaseSupport C l m) (hh : 0 ≤ h) :
    ∀ r, Offset C h (phase l m r) :=
  fun r => (p r).offset hh

end Crossings.Tail
