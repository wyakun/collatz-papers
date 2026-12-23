module

public import Collatz.Local.Averages
public import Collatz.FixedPrefix.Words

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open SquareProfile SquareProfile.Condition FixedPrefix

def word (x : R) (n : ℕ) : Bits n := bits (x.appr n) n

def weight (x : R) (n : ℕ) := count (word x n)

def Good (x : R) (n : ℕ) := Safe (word x n)

def Admissible (x : R) := ∀ n, Good x n

variable {x y : R} {t m n L : ℕ}

theorem word_iff : word x n = word y n ↔ Agree n x y := by
  rw [word, word, bits_iff, ← agree_nat]
  have hx := agree_appr x n
  have hy := agree_appr y n
  exact ⟨fun h => hx.trans (h.trans hy.symm), fun h => hx.symm.trans (h.trans hy)⟩

theorem word_nat (a n : ℕ) : word a n = bits a n := by
  rw [word, bits_iff, ← agree_nat]
  exact (agree_appr _ _).symm

lemma word_prefix (x : R) (n L : ℕ) :
    (fun i => word x (n+L) (Fin.castAdd L i)) = word x n := by
  have he : word (x.appr (n+L)) n = word x n :=
    word_iff.mpr ((agree_appr _ _).symm.mono (by omega))
  rw [word_nat] at he
  exact he

def tailWord (x : R) (n L : ℕ) : Bits L := fun i => word x (n+L) (Fin.natAdd n i)

theorem word_append (h : Agree n y x) (L : ℕ) :
    word y (n+L) = Fin.append (word x n) (tailWord y n L) := by
  rw [← word_iff.mpr h, ← word_prefix y n L]
  exact Fin.append_castAdd_natAdd.symm

lemma ones_word (x : R) (h : n ≤ t) : ones (word x t) n = weight x n := by
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [word_append (.refl ..),ones_append_left _ _ le_rfl]
  rfl

lemma weight_le (x : R) (n : ℕ) : weight x n ≤ n := count_le _

lemma weight_bounds (ha : Agree n y x) (ht : n ≤ t) :
    weight x n ≤ weight y t ∧ weight y t ≤ weight x n + (t-n) := by
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold weight
  rw [word_append ha,count_append,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (count_le _) _⟩

theorem good_iff : Good x n ↔ ∀ j, 0 < j → j ≤ n → (j:ℝ)*slope < weight x j := by
  unfold Good
  rw [safe_iff]
  exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => by rw [ones_word x hj]

theorem Good.mono (hg : Good x t) (ht : n ≤ t) : Good x n :=
  good_iff.mpr fun j hj hjn => good_iff.mp hg j hj (hjn.trans ht)

theorem Good.transfer (hg : Good x n) (h : Agree n y x) : Good y n := by
  rw [Good,word_iff.mpr h]
  exact hg

theorem admissible_iff : Admissible x ↔ ∀ j : ℕ, 0 < j → (j:ℝ)*slope < weight x j :=
  ⟨fun ha j hj => good_iff.mp (ha j) _ hj le_rfl,
    fun h _ => good_iff.mpr fun j hj _ => h j hj⟩

def tails (x : R) (n L : ℕ) (i : Fin (2^L)) : Bits L :=
  tailWord (x+2^n*(i.val:R)) n L

theorem tails_bijective (x : R) (n L : ℕ) : Function.Bijective (tails x n L) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨?_, by rw [Fintype.card_fin,bits_card]⟩
  intro i j h
  refine Fin.ext ((agree_nat_lt i.isLt j.isLt).mp ((agree_shift x _ _ n L).mp ?_))
  rw [← word_iff, word_append (agree_add x i.val n), word_append (agree_add x j.val n)]
  exact congrArg (Fin.append (word x n)) h

theorem suffix_sum (F : Bits (n+L) → ℝ) (x : R) :
    2^n * avg (fun y => F (word y (n+L))) (n+L) n x =
      (∑ w : Bits L, F (Fin.append (word x n) w)) / 2^L := by
  have hF : Reads (n+L) (fun y => F (word y (n+L))) :=
    fun _ _ h => congrArg F (word_iff.mpr h)
  unfold avg
  rw [grid_stable hF (le_refl (n+L)) (by omega : L ≤ n+L),grid,Finset.sum_range]
  have he := Fintype.sum_equiv (Equiv.ofBijective _ (tails_bijective x n L))
    (fun i => F (word (x+2^n*(i.val:R)) (n+L))) (fun w => F (Fin.append (word x n) w))
    (fun i => congrArg F (word_append (agree_add x i.val n) L))
  rw [he,pow_add]
  field_simp

def obs (c : Condition) (t : ℕ) (x : R) : ℝ :=
  if event c (word x t) then 1 else 0

def massAt (f : R[X]) (c : Condition) (n : ℕ) (x : R) (t : ℕ) :=
  avg (obs c t ∘ fun y => f.eval y) t n x

lemma reads_obs (c : Condition) (t : ℕ) : Reads t (obs c t) := by
  intro x y h
  rw [obs, obs, word_iff.mpr h]

lemma reads_poly (f : R[X]) (c : Condition) (t : ℕ) :
    Reads t (obs c t ∘ fun y => f.eval y) := fun _ _ h => reads_obs c t (h.eval f)

lemma obs_nonneg (c : Condition) (t : ℕ) (x : R) : 0 ≤ obs c t x := by
  unfold obs
  split <;> norm_num

lemma massAt_nonneg (f : R[X]) (c : Condition) (n : ℕ) (x : R) (t : ℕ) :
    0 ≤ massAt f c n x t := avg_nonneg (fun y => obs_nonneg c t (f.eval y)) t n x

lemma massAt_le (f : R[X]) (c : Condition) (n : ℕ) (x : R) (t : ℕ) :
    massAt f c n x t ≤ 1/2^n :=
  avg_le (fun y => show obs c t (f.eval y) ≤ 1 by unfold obs; split <;> norm_num) t n x

lemma massAt_root (f : R[X]) (c : Condition) (n : ℕ) (x : R) (t : ℕ) :
    massAt f c n x t ≤ massAt f c 0 0 t :=
  avg_root (reads_poly _ _ _) (fun y => obs_nonneg c t (f.eval y)) n x

lemma good_append (u : Bits n) (v : Bits L) (h : Safe (Fin.append u v)) : Safe u := by
  rw [safe_iff] at *
  intro j hj hjn
  simpa only [ones_append_left u v hjn] using h j hj (by omega)

def Usable (c : Condition) (x : R) (n : ℕ) := c = safe → Good x n

theorem prefix_test (hn : 0 < n) (c : Condition) (x : R) (L : ℕ) :
    2^n * avg (obs c (n+L)) (n+L) n x =
      if Usable c x n then chance c n (weight x n) (n+L) else 0 := by
  unfold obs
  rw [suffix_sum (fun w => if event c w then 1 else 0),sum_div]
  by_cases hu : Usable c x n
  · rw [ite_eq_left hu,chance,Nat.add_sub_cancel_left,fair]
    apply sum_congr rfl
    intro w _
    have he : event c (Fin.append (word x n) w) ↔ keep c n (weight x n) (n+L) w := by
      cases c with
      | high => simp only [event,high_iff,count_append,keep,holds,and_true,weight]
      | safe => exact viable hn _ _ (hu rfl) _
    simp only [he,ite_div,zero_div]
  rw [ite_eq_right hu]
  apply sum_eq_zero
  intro w _
  have hneg : ¬event c (Fin.append (word x n) w) := fun h =>
    hu (fun he => good_append _ _ (by subst c; exact h))
  simp only [ite_eq_right hneg,zero_div]

variable {f : R[X]}

theorem Zoom.mass_eq (hz : Zoom f.eval x n m) (hm : 0 < m) (c : Condition) (ht : m ≤ t) :
    massAt f c n x t = (if Usable c (f.eval x) m then
      chance c m (weight (f.eval x) m) t else 0) / 2^n := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [massAt, hz.avg_eq (reads_obs c _), prefix_test hm]

theorem Zoom.mass_const (hz : Zoom f.eval x n m) (c : Condition) (ht : t ≤ m) :
    massAt f c n x t = obs c t (f.eval x) / 2^n :=
  avg_const (fun _ ha => reads_obs c t ((hz.maps ha).mono ht)) _

theorem zero_of_failed (ht : n ≤ t) (h : ¬Good (f.eval x) n) :
    massAt f safe n x t = 0 := by
  unfold massAt
  have he : ∀ y, Agree n y x → (obs safe t ∘ fun z => f.eval z) y = 0 := by
    intro y hy
    exact ite_eq_right (fun hg : Good (f.eval y) t => h ((hg.mono ht).transfer (hy.eval f).symm))
  rw [avg_const he, zero_div]

lemma good_append_odd (u : Bits m) (h : Safe u) (L : ℕ) : Safe (Fin.append u (allOdd L)) := by
  rw [safe_iff] at *
  intro i hi hiL
  by_cases hm : i ≤ m
  · rw [ones_append_left _ _ hm]
    exact h _ hi hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ i)
  rw [ones_append_right _ _ (by omega : j ≤ L), ones_allOdd (by omega : j ≤ L)]
  have hzero : (m:ℝ)*slope ≤ (ones u m:ℝ) := by
    cases m with
    | zero => simp
    | succ m => exact (h _ (by omega) le_rfl).le
  push_cast
  have hj := mul_lt_of_lt_one_right (show (0:ℝ) < j by
    exact_mod_cast (by omega : 0 < j)) slope_bias.2
  unfold count
  linarith

theorem Zoom.word_lift (hz : Zoom f.eval x n m) (w : Bits L) :
    ∃ y, Agree n y x ∧ word (f.eval y) (m+L) = Fin.append (word (f.eval x) m) w := by
  obtain ⟨i,hi⟩ := (tails_bijective (f.eval x) m L).surjective w
  obtain ⟨u, hu, h⟩ := hz
  obtain ⟨e, he⟩ := hu.perm L
  obtain ⟨j,rfl⟩ := e.surjective i
  refine ⟨x+2^n*(j.val:R),agree_add _ _ _,?_⟩
  dsimp only at h
  rw [h,word_iff.mpr ((agree_shift (f.eval x) _ _ m L).mpr (he j)),
    word_append (agree_add (f.eval x) (e j).val m)]
  exact congrArg (Fin.append _) hi

lemma good_poly_closed (f : R[X]) (t : ℕ) : IsClosed {x | Good (f.eval x) t} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  exact mem_of_superset ((agree_open t x).mem_nhds (Agree.refl _ _))
    fun y hy h => hx (Good.transfer h (Agree.eval hy f).symm)

/-- An all-odd continuation in the image has a preimage in the original ball. -/
theorem Zoom.extend (hz : Zoom f.eval x n m) (hg : Good (f.eval x) m) :
    ∃ y, Agree n y x ∧ Admissible (f.eval y) := by
  let S : ℕ → Set R := fun t => {y | Agree n y x} ∩ {y | Good (f.eval y) t}
  have hc (t) : IsClosed (S t) := (agree_closed _ _).inter (good_poly_closed _ _)
  have hne (t) : (S t).Nonempty := by
    obtain ⟨y,hy,he⟩ := hz.word_lift (allOdd t)
    refine ⟨y,hy,Good.mono (t := m+t) ?_ (by omega)⟩
    rw [Good,he]
    exact good_append_odd _ hg _
  have hd (i) : S (i+1) ⊆ S i :=
    fun _ h => ⟨h.1, Good.mono h.2 (Nat.le_succ _)⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hne (hc 0).isCompact hc
  exact ⟨y,(Set.mem_iInter.mp hy 0).1,fun t => (Set.mem_iInter.mp hy t).2⟩

end

end Collatz.Local
