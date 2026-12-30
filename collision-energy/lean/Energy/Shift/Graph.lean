module

public import Energy.Clock
public import Energy.Inputs
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Summing over one or both binary clocks, from either end. -/

namespace Energy.Binary
open Finset

def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (words n).map (put false) ∪ (words n).map (put true)

lemma words_length {w : Word} {n : ℕ} (hw : w ∈ words n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [words] at hw; simp [hw]
  | succ n ih =>
    rw [words] at hw
    rcases mem_union.mp hw with he|he <;>
      obtain ⟨u,hu,rfl⟩ := mem_map.mp he <;>
      exact congrArg Nat.succ (ih hu)

lemma words_head (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ words (n+1), f w =
      (∑ w ∈ words n, f (false::w)) + ∑ w ∈ words n, f (true::w) := by
  rw [words,sum_union (separate _ _),sum_map,sum_map]; rfl

lemma words_tail (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ words (n+1), f w =
      (∑ w ∈ words n, f (w ++ [false])) + ∑ w ∈ words n, f (w ++ [true]) := by
  induction n generalizing f with
  | zero => rw [words_head]; simp [words]
  | succ n ih =>
    conv_rhs => rw [words_head n, words_head n]
    rw [words_head (n+1), ih, ih]
    simp only [List.cons_append]
    ring

def first (b : Bool) (w : Word) := b :: w
def lastBit (b : Bool) (w : Word) := w ++ [b]

lemma paired (n : ℕ) (p : Bool → Word → Word)
    (h : ∀ f : Word → ℝ, ∑ w ∈ words (n+1), f w =
      (∑ w ∈ words n, f (p false w)) + ∑ w ∈ words n, f (p true w))
    (f : Word → Word → ℝ) :
    ∑ w ∈ words (n+1), ∑ v ∈ words (n+1), f w v =
    ((∑ w ∈ words n, ∑ v ∈ words n, f (p false w) (p false v)) +
      ∑ w ∈ words n, ∑ v ∈ words n, f (p true w) (p true v)) +
    ((∑ w ∈ words n, ∑ v ∈ words n, f (p false w) (p true v)) +
      ∑ w ∈ words n, ∑ v ∈ words n, f (p true w) (p false v)) := by
  rw [h]
  simp only [h,sum_add_distrib]
  ring

end Energy.Binary

/-! Tilted bit probabilities and a rational majorant of their geometric means. -/

namespace Energy.Binary
noncomputable section

def piBit : Bool → ℝ
  | false => 1/4
  | true => 3/4

def wt : Word → ℝ
  | [] => 1
  | i::w => piBit i * wt w

lemma wt_nn (w : Word) : 0 ≤ wt w := by
  induction w with
  | nil => exact zero_le_one
  | cons i w ih => rw [wt]; cases i <;> exact mul_nonneg (by norm_num [piBit]) ih

def rate (z : ℝ) (i j : Bool) : ℝ :=
  if i=j then piBit i else 4/9 * z

def score (z : ℝ) : Word → Word → ℝ
  | i::w, j::v => rate z i j * score z w v
  | _, _ => 1

def flips : Word → Word → ℕ
  | i::w, j::v => (if i=j then 0 else 1) + flips w v
  | _, _ => 0

variable {z : ℝ} {w v : Word}

lemma rate_nn (hz : 0 ≤ z) (i j : Bool) : 0 ≤ rate z i j := by
  cases i <;> cases j <;> norm_num [rate,piBit] <;> assumption

lemma score_nn (hz : 0 ≤ z) (w v : Word) : 0 ≤ score z w v := by
  induction w generalizing v with
  | nil => simp [score]
  | cons i w ih =>
    cases v with
    | nil => simp [score]
    | cons j v => exact mul_nonneg (rate_nn hz i j) (ih v)

lemma score_tail (z : ℝ) (i j : Bool) (h : w.length = v.length) :
    score z (w ++ [i]) (v ++ [j]) = rate z i j * score z w v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all [score]
  | cons a w ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.cons_append,score,ih (Nat.succ.inj h)]
      ring

lemma score_factor (z : ℝ) (w v : Word) :
    score z w v = z ^ flips w v * score 1 w v := by
  induction w generalizing v with
  | nil => simp [score,flips]
  | cons i w ih =>
    cases v with
    | nil => simp [score,flips]
    | cons j v =>
      rw [score,score,flips,ih,pow_add,rate,rate]
      split <;> ring

lemma score_sq (h : w.length = v.length) :
    wt w * wt v ≤ score 1 w v ^ 2 := by
  induction w generalizing v with
  | nil => cases v <;> simp_all [wt,score]
  | cons i w ih =>
    cases v with
    | nil => simp at h
    | cons j v =>
      rw [wt,wt,score, mul_pow,mul_mul_mul_comm]
      apply mul_le_mul _ (ih (Nat.succ.inj h)) (mul_nonneg (wt_nn w) (wt_nn v)) (sq_nonneg _)
      cases i <;> cases j <;> norm_num [rate,piBit]

end
end Energy.Binary

/-! An affine constraint, read simultaneously on two binary prefixes.
The offset is signed. Exponents are normalized by removing their common part. -/

namespace Energy.Binary

@[ext] structure State where
  a : ℕ
  b : ℕ
  c : ℤ
  prim : a = 0 ∨ b = 0

def start : State := ⟨1,0,1,by decide⟩

def Safe (s : State) : Prop := s.a = 0 → s.b = 0 → s.c ≠ 0

def Edge (s : State) (i j : Bool) (r : State) : Prop :=
  ∃ m : ℕ, s.a + i.toNat = r.a + m ∧ s.b + j.toNat = r.b + m ∧
    3^m * r.c = 2*s.c + 3^s.a * i.toNat - 3^s.b * j.toNat

variable {s r s' r' : State} {i j : Bool}

lemma Edge.unique (h : Edge s i j r) (g : Edge s i j r') : r = r' := by
  obtain ⟨m,h1,h2,h3⟩ := h
  obtain ⟨k,g1,g2,g3⟩ := g
  have := r.prim
  have := r'.prim
  have e : k = m := by omega
  subst k
  ext
  · omega
  · omega
  exact mul_left_cancel₀ (by positivity : (3:ℤ)^m ≠ 0) (h3.trans g3.symm)

lemma Edge.back (h : Edge s i j r) (g : Edge s' i j r) : s = s' := by
  obtain ⟨m,h1,h2,h3⟩ := h
  obtain ⟨k,g1,g2,g3⟩ := g
  have := s.prim
  have := s'.prim
  have e : k = m := by omega
  have ea : s.a = s'.a := by omega
  have eb : s.b = s'.b := by omega
  rw [e,← ea,← eb] at g3
  exact State.ext ea eb (by omega)

lemma three_odd (a : ℕ) : (3:ℤ)^a % 2 = 1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

lemma Edge.parity (h : Edge s i j r) : (r.c % 2 = 0 ↔ i = j) := by
  obtain ⟨m,_,_,e⟩ := h
  have k : 3^m * r.c % 2 = r.c % 2 := by
    rw [Int.mul_emod,three_odd,one_mul,Int.emod_emod]
  rw [e] at k
  have := three_odd s.a
  have := three_odd s.b
  cases i <;> cases j <;> simp at k ⊢ <;> omega

lemma Edge.matching {i : Bool} (h : Edge s i i r) :
    r.a = s.a ∧ r.b = s.b ∧
      (3:ℤ)^i.toNat * r.c = 2*s.c + 3^s.a * i.toNat - 3^s.b * i.toNat := by
  obtain ⟨m,h1,h2,h3⟩ := h
  have := s.prim
  have := r.prim
  have e : m = i.toNat := by omega
  exact ⟨by omega,by omega,by rwa [e] at h3⟩

theorem Edge.safe (h : Edge s i j r) (hs : Safe s) : Safe r := by
  intro ha hb hc
  have h' := h.parity.mp (by simp [hc])
  subst j
  obtain ⟨a,b,c⟩ := h.matching
  apply hs (a.symm.trans ha) (b.symm.trans hb)
  rw [← a,← b,ha,hb,hc] at c
  simp at c
  omega

lemma start_safe : Safe start := by simp [Safe,start]

end Energy.Binary

/-! Reading two prefixes without identifying different binary histories. -/

namespace Energy.Binary

inductive Track : State → Word → Word → State → Prop
  | nil (s : State) : Track s [] [] s
  | cons {s t r : State} {i j : Bool} {w v : Word} :
    Edge s i j t → Track t w v r → Track s (i::w) (j::v) r

variable {s r : State} {i j : Bool} {w v : Word}

lemma Track.head (h : Track s (i::w) (j::v) r) :
    ∃ t, Edge s i j t ∧ Track t w v r := by
  cases h with
  | cons he ht => exact ⟨_,he,ht⟩

lemma Track.last (h : Track s (w ++ [i]) (v ++ [j]) r) (he : w.length = v.length) :
    ∃ t, Edge t i j r ∧ Track s w v t := by
  induction w generalizing s v with
  | nil =>
    cases v with
    | nil =>
      obtain ⟨t,ht,hg⟩ := h.head
      cases hg
      exact ⟨_,ht,.nil s⟩
    | cons => simp at he
  | cons a w ih =>
    cases v with
    | nil => simp at he
    | cons b v =>
      obtain ⟨t,ht,hg⟩ := h.head
      obtain ⟨k,hk,hw⟩ := ih hg (Nat.succ.inj he)
      exact ⟨k,hk,.cons ht hw⟩

theorem Track.safe (h : Track s w v r) (hs : Safe s) : Safe r := by
  induction h with
  | nil => exact hs
  | cons he _ ih => exact ih (he.safe hs)

lemma count_head (i : Bool) (w : Word) : count (i::w) = i.toNat + count w := by
  cases i <;> simp [count, Nat.add_comm]

lemma num_head (i : Bool) (w : Word) :
    (num (i::w) : ℤ) = 2^w.length*i.toNat + 3^i.toNat*num w := by
  cases i <;> simp [num]

theorem Track.formula (h : Track s w v r) (hl : w.length = v.length) :
    ∃ m : ℕ, s.a + count w = r.a + m ∧ s.b + count v = r.b + m ∧
      3^m * r.c = 2^w.length*s.c + 3^s.a * num w - 3^s.b * num v := by
  induction h with
  | nil s => exact ⟨0, rfl, rfl, by simp [num]⟩
  | @cons s t r i j w v he _ ih =>
    obtain ⟨k,a,b,c⟩ := he
    have hlen := Nat.succ.inj hl
    obtain ⟨m,f,g,e⟩ := ih hlen
    rw [count_head, count_head]
    refine ⟨k+m,by omega,by omega,?_⟩
    rw [pow_add,mul_assoc,e,num_head,num_head,List.length_cons,pow_succ,← hlen]
    have ha : (3:ℤ)^s.a*3^i.toNat = 3^t.a*3^k := by rw [← pow_add, a, pow_add]
    have hb : (3:ℤ)^s.b*3^j.toNat = 3^t.b*3^k := by rw [← pow_add, b, pow_add]
    linear_combination (2:ℤ)^w.length * c - (num w : ℤ) * ha + (num v : ℤ) * hb

end Energy.Binary
