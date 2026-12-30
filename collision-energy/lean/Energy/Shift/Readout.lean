module

public import Energy.Shift.Graph
public import Energy.Transfer
public import Energy.Shift.Typical
public import Energy.Shift.Column

@[expose] public section

/-! A finite decomposition of the tilted residue probabilities,
stopping after t binary bits even if fewer than t gaps are complete. -/

namespace Energy.Binary
noncomputable section
open Finset

def atom (n x : ℕ) : ℝ := tilt n x / 3^n

lemma atom_level (n : ℕ) : Level n (atom n) := by
  intro x
  rw [atom,atom,tilt_level n x]

lemma atom_pos (n x : ℕ) : 0 ≤ atom n x :=
  div_nonneg (tilt_nonneg n x) (by positivity)

lemma atom_total (n : ℕ) : ∑ x ∈ range (3^n), atom n x = 1 := by
  unfold atom
  rw [← sum_div]
  exact tilt_mean n

lemma atom_step (n x : ℕ) :
    atom (n+1) x = 1/4 * atom (n+1) (2*x) + 3/4 * branch (atom n) x := by
  simp only [atom,branch]
  rw [tilt_step n x,pow_succ]
  rw [branch]
  split <;> ring

def part : Word → ℕ → Row
  | [], n => atom n
  | false::w, n => fun x => 1/4 * part w n (2*x)
  | true::w, n => fun x => 3/4 * branch (part w (n-1)) x

lemma part_nn (w : Word) (n x : ℕ) : 0 ≤ part w n x := by
  induction w generalizing n x with
  | nil => exact atom_pos n x
  | cons i w ih =>
    cases i with
    | false => exact mul_nonneg (by norm_num) (ih _ _)
    | true =>
      simp only [part,branch]
      split
      · exact mul_nonneg (by norm_num) (ih _ _)
      exact (mul_zero _).symm.le

lemma part_level {w : Word} {n : ℕ} (h : w.length ≤ n) : Level n (part w n) := by
  induction w generalizing n with
  | nil => exact atom_level n
  | cons i w ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have ht := Nat.le_of_succ_le_succ h
      cases i with
      | false =>
        intro x
        exact congrArg (fun a : ℝ => 1/4*a) (periodic_mul (ih (ht.trans n.le_succ)) 2 x)
      | true =>
        intro x
        exact congrArg (fun a : ℝ => 3/4*a) (periodic_branch (ih ht) x)

lemma part_total {w : Word} {n : ℕ} (h : w.length ≤ n) :
    ∑ x ∈ range (3^n), part w n x = wt w := by
  induction w generalizing n with
  | nil => exact atom_total n
  | cons i w ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have ht := Nat.le_of_succ_le_succ h
      cases i with
      | false =>
        have hp := ht.trans n.le_succ
        simp only [part,← mul_sum,sum_double (part_level hp),ih hp,wt,piBit]
      | true =>
        simp only [part,Nat.add_sub_cancel,← mul_sum,sum_branch (part_level ht),ih ht,wt,piBit]

theorem parts_sum (t n x : ℕ) (ht : t ≤ n) :
    ∑ w ∈ words t, part w n x = atom n x := by
  induction t generalizing n x with
  | zero => simp [words,part]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hh := Nat.le_of_succ_le_succ ht
      rw [words_head,atom_step n x]
      simp only [part,Nat.add_sub_cancel,← mul_sum,ih _ _ (hh.trans n.le_succ),branch]
      split <;> simp [ih n _ hh]

theorem part_odd (t : ℕ) {w : Word} (hw : w.length ≤ t+1) :
    ∑ x ∈ range (3^t), part w (t+1) (3*x+1) ≤ wt w := by
  rw [← part_total hw,pow_succ' (3:ℕ),chunks]
  have h := single_le_sum (s:=range 3)
    (f := fun i => ∑ x ∈ range (3^t), part w (t+1) (i+3*x))
    (fun i _ => sum_nonneg fun x _ => part_nn _ _ _) (mem_range.mpr (by decide : 1 < 3))
  simpa only [Nat.add_comm 1] using h

end
end Energy.Binary

/-! Every nonzero overlap supplies an actual integral path. -/

namespace Energy.Binary
noncomputable section

def Holds (s : State) (x y : ℕ) : Prop :=
  (3:ℤ)^s.b * y = 3^s.a * x + s.c

lemma peel_bit {n x : ℕ} {w : Word} {i : Bool}
    (h : 0 < part (i::w) n x) :
    ∃ u m : ℕ, 3^i.toNat * u + i.toNat = 2*x ∧ 0 < part w m u := by
  cases i with
  | false =>
    simp only [part] at h
    exact ⟨2*x,n,by simp,by linarith⟩
  | true =>
    simp only [part,branch] at h
    split at h
    · rename_i hv
      exact ⟨pre x,n-1,by simpa using pre_eq hv,by linarith⟩
    linarith

lemma integral_edge {i j : Bool} {s : State} {x y u v : ℕ}
    (hs : Holds s x y)
    (hu : 3^i.toNat * u + i.toNat = 2*x)
    (hv : 3^j.toNat * v + j.toNat = 2*y) :
    ∃ r : State, Edge s i j r ∧ Holds r u v := by
  let m := min (s.a+i.toNat) (s.b+j.toNat)
  let a := s.a+i.toNat-m
  let b := s.b+j.toNat-m
  let c := (3:ℤ)^b*v - 3^a*u
  have p : a = 0 ∨ b = 0 := by dsimp [a,b,m]; omega
  have ha : s.a+i.toNat = a+m := by dsimp [a,m]; omega
  have hb : s.b+j.toNat = b+m := by dsimp [b,m]; omega
  refine ⟨⟨a,b,c,p⟩,⟨m,ha,hb,?_⟩,?_⟩
  · have eu : (3:ℤ)^i.toNat * u + i.toNat = 2*x := by exact_mod_cast hu
    have ev : (3:ℤ)^j.toNat * v + j.toNat = 2*y := by exact_mod_cast hv
    unfold Holds at hs
    change 3^m * ((3:ℤ)^b*v - 3^a*u) = _
    rw [mul_sub,← mul_assoc,← mul_assoc _ _ (u:ℤ),← pow_add,← pow_add,
      Nat.add_comm m b,Nat.add_comm m a,← ha,← hb,pow_add,pow_add]
    linear_combination (-(3:ℤ)^s.a) * eu + (3:ℤ)^s.b * ev + 2 * hs
  · change (3:ℤ)^b*v = 3^a*u + c
    unfold c; ring

theorem support_path {x y n d : ℕ} {w v : Word} {s : State}
    (hs : Holds s x y) (hl : w.length = v.length)
    (hw : 0 < part w n x) (hv : 0 < part v d y) :
    ∃ r, Track s w v r := by
  induction w generalizing s v x y n d with
  | nil =>
    have : v = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst v
    exact ⟨s,.nil s⟩
  | cons i w ih =>
    cases v with
    | nil => simp at hl
    | cons j v =>
      obtain ⟨u,k,hu,he⟩ := peel_bit hw
      obtain ⟨z,l,hz,hf⟩ := peel_bit hv
      obtain ⟨t,ht,hg⟩ := integral_edge (i:=i) (j:=j) hs hu hz
      obtain ⟨r,hr⟩ := ih hg (Nat.succ.inj hl) he hf
      exact ⟨r,.cons ht hr⟩

lemma start_holds (x : ℕ) : Holds start x (3*x+1) := by simp [Holds,start]

end
end Energy.Binary

/-! Removing atypical prefixes costs only the square root of their mass. -/

namespace Energy.Binary
noncomputable section
open Finset Real
open scoped Classical

def loss (b : ℝ) (n d x : ℕ) :=
  ∑ w ∈ words n, if Good b n w then 0 else part w d x

def keep (b : ℝ) (n d : ℕ) (w : Word) (x : ℕ) :=
  if Good b n w then √(part w d x) else 0

lemma keep_nn (b : ℝ) (n d : ℕ) (w : Word) (x : ℕ) : 0 ≤ keep b n d w x := by
  rw [keep]
  split <;> positivity

lemma loss_nn (b : ℝ) (n d x : ℕ) : 0 ≤ loss b n d x := by
  refine sum_nonneg fun w _ => ?_
  split
  · exact le_rfl
  exact part_nn _ _ _

lemma loss_le (b : ℝ) {n d : ℕ} (h : n ≤ d) (x : ℕ) :
    loss b n d x ≤ atom d x := by
  rw [← parts_sum n d x h,loss]
  apply sum_le_sum
  intro w _
  split
  · exact part_nn _ _ _
  exact le_rfl

lemma prune (b : ℝ) {n d : ℕ} (h : n ≤ d) (x : ℕ) :
    √(atom d x) - √(loss b n d x) ≤ ∑ w ∈ words n, keep b n d w x := by
  have he : atom d x = (∑ w ∈ words n, keep b n d w x ^ 2) + loss b n d x := by
    rw [← parts_sum n _ _ h,loss,← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    rw [keep]
    split <;> simp [sq_sqrt (part_nn w d x)]
  have h1 : 0 ≤ ∑ w ∈ words n, keep b n d w x :=
    sum_nonneg fun w _ => keep_nn _ _ _ w x
  have h2 : (∑ w ∈ words n, keep b n d w x ^ 2) ≤
      (∑ w ∈ words n, keep b n d w x)^2 := by
    rw [sq, sum_mul]
    apply sum_le_sum
    intro w hw
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun u _ => keep_nn b n d u x) hw)
      (keep_nn _ _ _ _ _)
  rw [sub_le_iff_le_add,Real.sqrt_le_iff]
  constructor
  · positivity
  nlinarith only [he,h2,sq_sqrt (loss_nn b n d x),
    mul_nonneg h1 (sqrt_nonneg (loss b n d x))]

lemma loss_sum (b : ℝ) (n : ℕ) :
    ∑ x ∈ range (3^n), loss b n n x = bad b n := by
  unfold loss bad
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  by_cases h : Good b n w
  · simp [h]
  simp only [ite_eq_right h,part_total (words_length hw).le]

lemma loss_odd (b : ℝ) (n : ℕ) :
    ∑ x ∈ range (3^n), loss b n (n+1) (3*x+1) ≤ bad b n := by
  unfold loss bad
  rw [sum_comm]
  apply sum_le_sum
  intro w hw
  by_cases h : Good b n w
  · simp [h]
  simp only [ite_eq_right h]
  exact part_odd n ((words_length hw).le.trans n.le_succ)

lemma atom_odd (n : ℕ) :
    ∑ x ∈ range (3^n), atom (n+1) (3*x+1) ≤ 1 :=
  part_odd n (w:=[]) (Nat.zero_le _)

end
end Energy.Binary

/-! Bounds for all compatible pairs in the typical ranges. -/

namespace Energy.Binary
noncomputable section
open Finset Real
open scoped Classical

def link (b : ℝ) (n : ℕ) (w v : Word) : ℝ :=
  ∑ x ∈ range (3^n), keep b n n w x * keep b n (n+1) v (3*x+1)

def goodSum (b : ℝ) (n : ℕ) :=
  ∑ w ∈ words n, ∑ v ∈ words n, link b n w v

lemma link_score (b : ℝ) (n : ℕ) (w : Word) (hw : w ∈ words n)
    (v : Word) (hv : v ∈ words n) : link b n w v ≤ score 1 w v := by
  have h1 := words_length hw
  have h2 := words_length hv
  have hs := score_nn zero_le_one w v
  by_cases h : Good b n w
  · by_cases k : Good b n v
    · simp only [link,keep,ite_eq_left h,ite_eq_left k]
      apply (Real.sum_sqrt_mul_sqrt_le (range (3^n)) (part_nn w n)
        (fun x => part_nn v (n+1) (3*x+1))).trans
      rw [part_total h1.le]
      apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (part_odd n (h2.le.trans n.le_succ))) (sqrt_nonneg _)).trans
      rw [← Real.sqrt_mul (wt_nn w),Real.sqrt_le_iff]
      exact ⟨hs,score_sq (h1.trans h2.symm)⟩
    simp [link,keep,k,hs]
  simp [link,keep,h,hs]

lemma link_box {b : ℝ} (hb : 1 < b) (n : ℕ) (w : Word) (hw : w ∈ words n)
    (v : Word) (hv : v ∈ words n) (hp : 0 < link b n w v) :
    ∃ r ∈ box b n, Track start w v r := by
  have hh : Good b n w := by by_contra h; simp [link,keep,h] at hp
  have hk : Good b n v := by by_contra h; simp [link,keep,h] at hp
  have hx : ∃ x, 0 < part w n x ∧ 0 < part v (n+1) (3*x+1) := by
    by_contra! h
    apply hp.not_ge
    apply sum_nonpos
    intro x _
    by_cases he : 0 < part w n x
    · simp [keep,hk,le_antisymm (h x he) (part_nn v (n+1) (3*x+1))]
    simp [keep,hh,le_antisymm (le_of_not_gt he) (part_nn w n x)]
  obtain ⟨x,h1,h2⟩ := hx
  obtain ⟨r,hr⟩ := support_path (start_holds x)
    ((words_length hw).trans (words_length hv).symm) h1 h2
  exact ⟨r,box_mem hb hh hk (words_length hw) (words_length hv) hr,hr⟩

theorem goodSum_fast {b : ℝ} (hb : 1 < b) (hu : (b^4)^100 * decay < 1) :
    Fast (goodSum b) := by
  have hp := zero_lt_one.trans hb
  have hd : 0 < decay := by norm_num [decay]
  have h1 := (Fast.geom (by positivity : 0 < (b^4)^100 * decay) hu).const_mul
    (show 0 ≤ pot start by linarith [pot_ge start_safe])
  have h2 := (Fast.geom (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hb)).const_mul
    (by norm_num : (0:ℝ) ≤ 11)
  apply (h1.add ((h2.affine (by norm_num : (0:ℝ) ≤ 2)).affine
    (by norm_num : (0:ℝ) ≤ 2))).of_le
  intro n
  apply (paired_sum start start_safe n (box b n) (link b n)
    (by positivity : 0 < (b^4)^n) (link_score b n) (link_box hb n)).trans
  apply add_le_add
  · rw [mul_pow,pow_right_comm (b^4) n 100]
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left (box_card hb n) (by positivity : 0 ≤ ((b^4)^n)⁻¹)).trans
  have he : ((b^4)^n)⁻¹ * (b^3)^n = (b⁻¹)^n := by
    rw [← inv_pow,← mul_pow]
    congr 1
    field_simp
  exact le_of_eq (by rw [← he]; ring)

end
end Energy.Binary

/-! Exponential decay of the Hellinger affinity for the tilted law
on the two arms x and 3x+1. No mixing or moment estimate is used. -/

namespace Energy.Binary
noncomputable section
open Finset Real

def joint (n : ℕ) : ℝ :=
  ∑ x ∈ range (3^n), √(atom n x) * √(atom (n+1) (3*x+1))

lemma joint_nn (n : ℕ) : 0 ≤ joint n := sum_nonneg fun _ _ => by positivity

lemma two_losses (b : ℝ) (n x : ℕ) :
    √(atom n x) * √(atom (n+1) (3*x+1)) ≤
      (√(loss b n n x) * √(atom (n+1) (3*x+1)) +
        √(atom n x) * √(loss b n (n+1) (3*x+1))) +
      ∑ w ∈ words n, ∑ v ∈ words n, keep b n n w x * keep b n (n+1) v (3*x+1) := by
  have he := mul_le_mul (prune b (le_refl n) x) (prune b n.le_succ (3*x+1))
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (loss_le b n.le_succ (3*x+1))))
    (sum_nonneg fun w _ => keep_nn _ _ _ w _)
  have hx := mul_nonneg (sqrt_nonneg (loss b n n x))
    (sqrt_nonneg (loss b n (n+1) (3*x+1)))
  simp only [← mul_sum,← sum_mul]
  linarith

lemma joint_upper (b : ℝ) (n : ℕ) : joint n ≤ (√(bad b n)+√(bad b n)) + goodSum b n := by
  apply (sum_le_sum (s:=range (3^n)) (fun x _ => two_losses b n x)).trans
  rw [sum_add_distrib,sum_add_distrib]
  apply add_le_add
  · apply add_le_add
    · apply (Real.sum_sqrt_mul_sqrt_le _ (loss_nn b n n)
        (fun x => atom_pos (n+1) (3*x+1))).trans
      rw [loss_sum]
      apply mul_le_of_le_one_right (sqrt_nonneg _)
      simpa using Real.sqrt_le_sqrt (atom_odd n)
    apply (Real.sum_sqrt_mul_sqrt_le _ (atom_pos n)
      (fun x => loss_nn b n (n+1) (3*x+1))).trans
    rw [atom_total,Real.sqrt_one,one_mul]
    exact Real.sqrt_le_sqrt (loss_odd b n)
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  rw [sum_comm]
  exact le_rfl

/-- This geometric estimate holds already on the finite tilted arrays. -/
theorem joint_fast : Fast joint := by
  obtain ⟨b,hb,hu⟩ := threshold
  have h := (bad_fast hb).root
  exact ((h.add h).add (goodSum_fast hb hu)).of_le (joint_upper b)

end
end Energy.Binary
