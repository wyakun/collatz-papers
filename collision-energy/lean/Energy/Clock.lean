module

public import Energy.Rows.Table
public import Energy.Transfer
public import Mathlib.Algebra.Order.Chebyshev
public import Energy.Inputs

@[expose] public section

/-! A binary prefix acts by x ↦ (3^u x + N)/2^t. We read from
the outside in. Its action at the prime 2 recovers all its bits. -/

namespace Energy.Binary

abbrev Word := List Bool

def count : Word → ℕ
  | [] => 0
  | false :: w => count w
  | true :: w => count w + 1

def num : Word → ℕ
  | [] => 0
  | false :: w => num w
  | true :: w => 2^w.length + 3*num w

lemma count_le (w : Word) : count w ≤ w.length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons b w ih => cases b <;> simp only [count,List.length_cons] <;> omega

lemma count_tail (w : Word) (b : Bool) : count (w ++ [b]) = count w + b.toNat := by
  induction w with
  | nil => cases b <;> rfl
  | cons a w ih => cases a <;> simp only [List.cons_append, count, ih]; omega

lemma num_tail (w : Word) (b : Bool) :
    num (w ++ [b]) = 2*num w + b.toNat*3^count w := by
  induction w with
  | nil => cases b <;> rfl
  | cons a w ih =>
    cases a <;> simp only [List.cons_append, count, num, ih, List.length_append,
      List.length_singleton, pow_succ]; ring

lemma num_bit (w : Word) (b : Bool) :
    num (w ++ [b]) ≡ b.toNat [MOD 2] := by
  rw [num_tail]
  have h : 3^count w ≡ 1 [MOD 2] := by
    simpa only [one_pow] using (show 3 ≡ 1 [MOD 2] by decide).pow (count w)
  cases b
  · simp [Nat.ModEq]
  simpa [Nat.ModEq] using h

theorem recover {v w : Word} (ht : v.length = w.length)
    (hu : count v = count w) (hn : num v ≡ num w [MOD 2^v.length]) : v = w := by
  induction v using List.reverseRecOn generalizing w with
  | nil => exact (List.eq_nil_of_length_eq_zero ht.symm).symm
  | append_singleton v b ih =>
    induction w using List.reverseRecOn with
    | nil => simp at ht
    | append_singleton w c _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at ht hn
      have he := ((num_bit v b).symm.trans (hn.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _)))).trans
        (num_bit w c)
      have hbc : b = c := by cases b <;> cases c <;> first | rfl | contradiction
      subst c
      rw [count_tail, count_tail, Nat.add_right_cancel_iff] at hu
      rw [num_tail, num_tail, hu, pow_succ'] at hn
      have hs := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (hn.add_right_cancel' _)
      exact congrArg (fun u => u ++ [b]) (ih ht hu hs)

def put (b : Bool) : Word ↪ Word :=
  ⟨List.cons b, List.cons_injective⟩

open Finset

lemma separate (s t : Finset Word) :
    Disjoint (s.map (put false)) (t.map (put true)) := by
  apply disjoint_left.mpr
  intro w hw he
  obtain ⟨u,_,rfl⟩ := mem_map.mp hw
  obtain ⟨v,_,hv⟩ := mem_map.mp he
  change true :: v = false :: u at hv
  simp at hv

end Energy.Binary

/-! Fixed clock fibres. Each path stops at its nth one. -/

namespace Energy.Binary
open Finset

def fibre : ℕ → ℕ → ℕ → Finset Word
  | 0,   0,   _ => {[]}
  | 0,   _+1, _ => ∅
  | _+1, 0,   _ => ∅
  | n+1, t+1, v =>
    (fibre (n+1) t (2*v)).map (put false) ∪
      (if v%3 = 2 then fibre n t (pre v) else ∅).map (put true)
termination_by _ t _ => t

lemma fibre_spec {n t v : ℕ} {w : Word} (hw : w ∈ fibre n t v) :
    w.length = t ∧ count w = n ∧ num w ≡ 2^t*v [MOD 3^n] ∧
    (n ≠ 0 → 3^n ≤ 3*num w) := by
  induction t generalizing n v w with
  | zero =>
    cases n with
    | zero => simp only [fibre, mem_singleton] at hw; subst w; simp [count, Nat.ModEq, Nat.mod_one]
    | succ n => simp [fibre] at hw
  | succ t ih =>
    cases n with
    | zero => simp [fibre] at hw
    | succ n =>
      rw [fibre] at hw
      rcases mem_union.mp hw with h|h
      · obtain ⟨u,hu,rfl⟩ := mem_map.mp h
        obtain ⟨ht,hc,hm,hb⟩ := ih hu
        simp only [put,Function.Embedding.coeFn_mk,List.length_cons,count,num,ht,hc,true_and]
        rw [pow_succ 2, Nat.mul_assoc]
        exact ⟨hm, hb⟩
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      split at hu
      · rename_i hx
        obtain ⟨ht,hc,hm,hb⟩ := ih hu
        simp only [put,Function.Embedding.coeFn_mk,List.length_cons,count,num,ht,hc,true_and]
        constructor
        · rw [pow_succ' 3, show 2^(t+1)*v = 2^t+3*(2^t*pre v) by
            rw [pow_succ 2, Nat.mul_assoc, ← pre_eq hx]; ring]
          exact (hm.mul_left' 3).add_left _
        intro _
        rw [pow_succ' 3]
        cases n with
        | zero => simp only [pow_zero]; have := Nat.two_pow_pos t; omega
        | succ n => exact Nat.mul_le_mul_left 3 ((hb (Nat.succ_ne_zero _)).trans (Nat.le_add_left _ _))
      simp at hu

lemma rank_bound {n t v : ℕ} {w : Word} (hw : w ∈ fibre n t v) (hn : n ≠ 0) :
    3^n * #{u ∈ fibre n t v | num u ≤ num w} ≤ 4*num w := by
  have h : #{u ∈ fibre n t v | num u ≤ num w} ≤ num w / 3^n + 1 := by
    rw [← card_range (num w / _ + 1)]
    apply card_le_card_of_injOn (fun u => num u / 3^n)
    · intro u hu
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_filter.mp hu).2))
    intro x hx y hy he
    obtain ⟨h1,h2,h3,_⟩ := fibre_spec (mem_filter.mp hx).1
    obtain ⟨h4,h5,h6,_⟩ := fibre_spec (mem_filter.mp hy).1
    have hm : num x % 3^n = num y % 3^n := h3.trans h6.symm
    have e : num x = num y := by
      calc
        num x = num x % 3^n + 3^n*(num x/3^n) := (Nat.mod_add_div _ _).symm
        _ = num y := by rw [hm,show num x / 3^n = num y / 3^n from he, Nat.mod_add_div]
    exact recover (h1.trans h4.symm) (h2.trans h5.symm) (e ▸ Nat.ModEq.refl _)
  apply (Nat.mul_le_mul_left (3^n) h).trans
  rw [Nat.mul_add, Nat.mul_one]
  have ha := (fibre_spec hw).2.2.2 hn
  have hb := Nat.mul_div_le (num w) (3^n)
  omega

lemma ranks (s : Finset Word) :
    s.card ^ 2 ≤ 2 * ∑ w ∈ s, #{u ∈ s | num u ≤ num w} := by
  have he : (∑ w ∈ s, ∑ u ∈ s, if num w ≤ num u then (1:ℕ) else 0) =
      ∑ w ∈ s, #{u ∈ s | num u ≤ num w} := by
    rw [sum_comm]; simp [sum_boole]
  have hh : (∑ w ∈ s, ∑ u ∈ s, if num u ≤ num w then (1:ℕ) else 0) =
      ∑ w ∈ s, #{u ∈ s | num u ≤ num w} := by simp [sum_boole]
  rw [two_mul]
  conv_rhs => lhs; rw [← he]
  rw [← hh]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _w ∈ s, ∑ _u ∈ s, 1 := by simp [sq]
    _ ≤ _ := by
      apply sum_le_sum
      intro w _
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro u _
      split <;> split <;> omega

lemma fibre_bound (n t v : ℕ) (hn : n ≠ 0) :
    3^n * (fibre n t v).card ^ 2 ≤ 8 * ∑ w ∈ fibre n t v, num w := by
  apply (Nat.mul_le_mul_left _ (ranks _)).trans
  rw [show (8:ℕ) = 2*4 by decide, mul_assoc, mul_left_comm (3^n) 2]
  apply Nat.mul_le_mul_left
  rw [mul_sum, mul_sum]
  exact sum_le_sum (fun _ hw => rank_bound hw hn)

end Energy.Binary

/-! Density and first real-offset moment at a fixed clock. -/

namespace Energy.Binary
noncomputable section
open Finset

def grain (n t v : ℕ) : ℝ := 3^n * (fibre n t v).card / 2^t

def cost (n t v : ℕ) : ℝ :=
  3^n * (∑ w ∈ fibre n t v, (num w : ℝ)) / (2^t)^2

lemma grain_nonneg (n t v : ℕ) : 0 ≤ grain n t v := by unfold grain; positivity

lemma cost_nonneg (n t v : ℕ) : 0 ≤ cost n t v := by unfold cost; positivity

lemma grain_sq (n t v : ℕ) (hn : n ≠ 0) : grain n t v ^ 2 ≤ 8 * cost n t v := by
  have h : (3:ℝ)^n * (fibre n t v).card ^ 2 ≤
      8 * ∑ w ∈ fibre n t v, (num w : ℝ) := by exact_mod_cast fibre_bound n t v hn
  rw [grain, cost, div_pow, ← mul_div_assoc, mul_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  convert mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 3^n) using 1 <;> ring

lemma grain_rec (n t v : ℕ) :
    grain (n+1) (t+1) v = (1/2) * grain (n+1) t (2*v) +
      (3/2) * branch (grain n t) v := by
  rw [grain,fibre]
  simp only [grain, card_union_of_disjoint (separate _ _),
    card_map, branch, pow_succ, Nat.cast_add]
  by_cases h : v%3 = 2 <;> simp only [h, ↓reduceIte,card_empty,Nat.cast_zero] <;> ring

lemma cost_rec (n t v : ℕ) :
    cost (n+1) (t+1) v = (1/4) * cost (n+1) t (2*v) +
      (9/4) * branch (cost n t) v + (3/4) * branch (grain n t) v := by
  have he : ∑ w ∈ fibre n t (pre v), (num ((put true) w) : ℝ) =
      (fibre n t (pre v)).card * 2^t + 3*∑ w ∈ fibre n t (pre v), (num w : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    change (↑(2 ^ w.length + 3*num w) : ℝ) = _
    rw [(fibre_spec hw).1]
    push_cast
    rfl
  rw [cost,fibre]
  simp only [cost, sum_union (separate _ _),sum_map,branch,
    pow_succ,grain]
  by_cases h : v%3 = 2 <;> simp only [h, ↓reduceIte, he, sum_empty] <;>
    simp only [put, Function.Embedding.coeFn_mk,num] <;> field_simp <;> ring

end
end Energy.Binary

/-! Truncation at a deterministic binary clock. -/

namespace Energy.Binary
noncomputable section
open Finset

def mass (n t v : ℕ) := ∑ s ∈ range t, grain n s v
def spent (n t v : ℕ) := ∑ s ∈ range t, cost n s v

lemma mass_step (n t v : ℕ) :
    mass (n+1) (t+1) v = 1/2 * mass (n+1) t (2*v) + 3/2 * branch (mass n t) v := by
  have h : grain (n+1) 0 v = 0 := by simp [grain,fibre]
  rw [mass,sum_range_succ',h,add_zero]
  simp only [grain_rec, sum_add_distrib, ← mul_sum, mass, branch]
  split <;> simp

lemma spent_step (n t v : ℕ) :
    spent (n+1) (t+1) v = 1/4*spent (n+1) t (2*v) +
      9/4 * branch (spent n t) v + 3/4 * branch (mass n t) v := by
  have h : cost (n+1) 0 v = 0 := by simp [cost,fibre]
  rw [spent,sum_range_succ',h,add_zero]
  simp only [cost_rec, sum_add_distrib, ← mul_sum, mass, spent, branch]
  split <;> simp

lemma mass_zero (t v : ℕ) : mass 0 (t+1) v = 1 := by
  rw [mass,sum_range_succ']
  simp [grain,fibre]

lemma mass_bounds (n t v : ℕ) :
    mass n t v ≤ rho n v ∧ rho n v ≤ mass n t v + 6^n * (3/4)^t := by
  induction t generalizing n v with
  | zero =>
    simp only [mass,range_zero,sum_empty,pow_zero,mul_one,zero_add]
    exact ⟨rho_nonneg _ _, (rho_le _ _).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)⟩
  | succ t ih =>
    cases n with
    | zero => rw [mass_zero,rho_zero]; exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
    | succ n =>
      rw [mass_step,rho_eq,pow_succ (6:ℝ),pow_succ (3/4:ℝ)]
      obtain ⟨hu,hl⟩ := ih (n+1) (2*v)
      obtain ⟨ha,hb⟩ := ih n (pre v)
      rw [pow_succ] at hl
      have h : 0 ≤ (6:ℝ)^n * (3/4)^t := by positivity
      unfold branch
      split <;> constructor <;> linarith

/-- The sum of all hybrids, with i tilted gaps followed by n-i ordinary ones. -/
def hybrids : ℕ → Row
  | 0 => rho 0
  | n+1 => fun v => rho (n+1) v + send (1/4) n (hybrids n) v

lemma hybrids_nn (n v : ℕ) : 0 ≤ hybrids n v := by
  induction n generalizing v with
  | zero => exact rho_nonneg 0 v
  | succ n ih =>
    exact add_nonneg (rho_nonneg _ _) (send_nonneg (by norm_num) (by norm_num) n ih v)

lemma hybrids_level (n : ℕ) : Level n (hybrids n) := by
  induction n with
  | zero => exact rho_periodic _
  | succ n ih =>
    intro x
    simp only [hybrids, rho_periodic (n+1) x, send_level (1/4) ih x]

theorem hybrids_mean (n : ℕ) : rowMean n (hybrids n) = scale n := by
  induction n with
  | zero => simp [hybrids,scale]
  | succ n ih =>
    rw [hybrids,mean_add,mean_rho,mean_send (by norm_num) (by norm_num) (hybrids_level _),ih]
    simp [scale,add_comm]

lemma hybrids_ge (n v : ℕ) : rho n v ≤ hybrids n v := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact le_add_of_nonneg_right (send_nonneg (by norm_num) (by norm_num) n (hybrids_nn n) v)

end
end Energy.Binary

/-! A pointwise quadratic majorant. The polynomial factor is harmless
because the final truncation is combined with all orders of mixing. -/

namespace Energy.Binary
noncomputable section
open Finset

lemma spent_bound (n t v : ℕ) :
    3 * spent n t v + rho n v ≤ hybrids n v := by
  induction t generalizing n v with
  | zero => simpa [spent] using hybrids_ge n v
  | succ t ih =>
    cases n with
    | zero =>
      rw [spent,sum_range_succ']
      simp [hybrids,cost,fibre,num]
    | succ n =>
      have he := ih (n+1) (2*v)
      rw [hybrids] at he
      have hs := send_step (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (hybrids_level n) v
      rw [spent_step,hybrids]
      have ho := ih n (pre v)
      have hm := (mass_bounds n t (pre v)).1
      unfold branch at *
      split at hs
      · rename_i hx
        rw [ite_eq_left hx, ite_eq_left hx]
        linarith
      rename_i hx
      rw [ite_eq_right hx,ite_eq_right hx]
      linarith

lemma clock_mass_sq (n t v : ℕ) (hn : n ≠ 0) :
    mass n t v ^ 2 ≤ (t:ℝ) * (8*spent n t v) := by
  unfold mass spent
  apply (sq_sum_le_card_mul_sum_sq ..).trans
  rw [card_range, mul_sum (range t) _ (8:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => grain_sq n s v hn) (by positivity)

lemma remainder (n v : ℕ) :
    (rho n v - mass n (8*n) v)^2 ≤ rho n v := by
  obtain ⟨hm,he⟩ := mass_bounds n (8*n) v
  rw [pow_mul, ← mul_pow] at he
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 6*(3/4)^8) (by norm_num) (n := n)
  have hx : 0 ≤ mass n (8*n) v := sum_nonneg fun s _ => grain_nonneg n s v
  nlinarith

theorem quadratic (n v : ℕ) :
    rho n v ^ 2 ≤ 64 * scale n * hybrids n v := by
  by_cases hn : n = 0
  · subst n; norm_num [hybrids,scale]
  have he := spent_bound n (8*n) v
  have hq := clock_mass_sq n (8*n) v hn
  push_cast at hq
  have h : mass n (8*n) v ^ 2 ≤ 32 * (n:ℝ) * hybrids n v := by
    have hp := mul_le_mul_of_nonneg_left (show 8*spent n (8*n) v ≤ 4*hybrids n v by
      linarith [rho_nonneg n v, hybrids_nn n v]) (by positivity : (0:ℝ) ≤ n)
    linarith
  have ha := remainder n v
  unfold scale
  nlinarith only [sq_nonneg (rho n v - 2*mass n (8*n) v), ha, h,
    hybrids_ge n v, hybrids_nn n v]

theorem collision_poly (n : ℕ) : collision n ≤ 64 * scale n ^ 2 := by
  have h := mean_le n (quadratic n)
  rw [mean_mul,hybrids_mean] at h
  exact h.trans (le_of_eq (by ring))

end
end Energy.Binary

/-! High points are controlled by a common tilted prefix. -/

namespace Energy.Binary
noncomputable section

lemma tilt_rho (n v : ℕ) : send (1/4) n (rho n) v ≤ 2 * rho (n+1) v := by
  refine doubling_compare (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (send_level _ (rho_periodic n)) (g := fun x => 2 * rho (n+1) x)
    (fun x => congrArg (fun r : ℝ => 2*r) (rho_periodic (n+1) x)) ?_ v
  intro x
  rw [send_step (by norm_num) (by norm_num) (rho_periodic n) x, rho_eq n x]
  have hb : 0 ≤ branch (rho n) x := by
    unfold branch
    split
    · exact rho_nonneg _ _
    exact le_rfl
  linarith [rho_nonneg (n+1) (2*x)]

def deep (d k : ℕ) := walk (1/4) d k (hybrids d)

lemma deep_nn (d k v : ℕ) : 0 ≤ deep d k v :=
  walk_nonneg (by norm_num) (by norm_num) d k (hybrids_nn d) v

lemma deep_level (d k : ℕ) : Level (d+k) (deep d k) :=
  walk_level _ _ (hybrids_level _)

lemma deep_coarse (d k : ℕ) :
    coarse (d+k) k (deep d k) = fun v => scale d * tilt k v := by
  rw [deep,walk_project k (hybrids_level d),hybrids_mean]

lemma shallow (d k v : ℕ) :
    hybrids (d+k) v - deep d k v ≤ (2^k-1) * rho (d+k) v := by
  induction k generalizing v with
  | zero => simp [deep,walk]
  | succ k ih =>
    have he := send_mono (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (d+k) ih v
    rw [send_sub, send_mul] at he
    have h := mul_le_mul_of_nonneg_left (tilt_rho (d+k) v)
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)))
    change rho (d+k+1) v + send (1/4) (d+k) (hybrids (d+k)) v -
      send (1/4) (d+k) (deep d k) v ≤ (2^(k+1)-1)*rho (d+k+1) v
    rw [pow_succ]
    linarith

lemma high_point (d k v : ℕ) (h : 128 * scale (d+k) * 2^k ≤ rho (d+k) v) :
    rho (d+k) v ^ 2 ≤ 128 * scale (d+k) * deep d k v := by
  have hp := rho_nonneg (d+k) v
  have h1 := mul_le_mul_of_nonneg_left (shallow d k v) (scale_pos (d+k)).le
  have h2 := mul_le_mul_of_nonneg_right h hp
  linarith [quadratic (d+k) v, mul_nonneg (scale_pos (d+k)).le hp]

end
end Energy.Binary
