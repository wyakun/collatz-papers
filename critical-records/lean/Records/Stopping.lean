module

public import Records.First

/-! Cylinders at the first passage are disjoint. Killing by a prescribed string of zeros works for every horizon, including short ones. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

variable {n m j k r : ℕ} {R a h : ℝ}

def front (j : ℕ) (x : Bits n) : Bits j :=
  fun i => if hi : i.val < n then x ⟨i,hi⟩ else false

@[simp] lemma front_append (x : Bits m) (y : Bits n) : front m (Fin.append x y) = x := by
  funext i
  have hi := i.isLt
  rw [front,dite_eq_left (by omega),show (⟨i.val,_⟩ : Fin (m+n)) = Fin.castAdd n i from rfl,
    Fin.append_left]

lemma front_prob (hj : j ≤ n) (P : Bits j → Prop) :
    prob slope (fun x : Bits n => P (front j x)) = prob slope P := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [prob,E_append j d,front_append,E_const]

lemma front_pair (hj : j ≤ n) (hk : k ≤ j) (x : Bits n) :
    level (front j x) k = level x k ∧ flow h (front j x) k = flow h x k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨⟨u,v⟩,he⟩ := (Fin.appendEquiv j d).surjective x
  change Fin.append u v = x at he
  subst x
  rw [front_append,level_left u v hk,flow_left u v hk]
  exact ⟨rfl,rfl⟩

lemma drop_unique (x : Bits n) (hj : j ≤ n) (hk : k ≤ n)
    (ha : dropAt R (front j x)) (hb : dropAt R (front k x)) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · have e := hb.2 j h
    rw [(front_pair (h := 0) hk h.le x).1,← (front_pair (h := 0) hj le_rfl x).1] at e
    exact False.elim (not_lt.mpr e ha.1)
  · exact h
  have e := ha.2 k h
  rw [(front_pair (h := 0) hj h.le x).1,← (front_pair (h := 0) hk le_rfl x).1] at e
  exact False.elim (not_lt.mpr e hb.1)

def crossing (R a h : ℝ) (w : Bits n) := dropAt R w ∧ live a h w

lemma stop_sum (P : ∀ j, Bits j → Prop) (N : ℕ) (hn : N ≤ n)
    (Q : Bits n → Prop) (hd : ∀ j, ∀ w, P j w → dropAt R w)
    (he : ∀ j ≤ N, ∀ x : Bits n, P j (front j x) → ¬Q x) :
    ∑ j ∈ range (N+1), prob slope (P j) + prob slope Q ≤ 1 := by
  let f (j : ℕ) (w : Bits n) : ℝ := if P j (front j w) then 1 else 0
  have hp : ∑ j ∈ range (N+1), prob slope (P j) =
      E slope (fun w => ∑ j ∈ range (N+1), f j w) := by
    rw [E_sum]
    exact sum_congr rfl (fun j hj =>
      (front_prob (n := n) (by have := mem_range.mp hj; omega : j ≤ n) (P j)).symm)
  rw [hp,prob,← E_add,← E_const (n := n) slope 1]
  apply E_mono slope_bias
  intro x
  by_cases hx : ∃ j ≤ N, P j (front j x)
  · obtain ⟨j,hj,hx⟩ := hx
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [f,hx,he j hj x hx]
    intro k hk hne
    have := mem_range.mp hk
    exact ite_eq_right fun h => hne (drop_unique x (by omega : k ≤ n) (hj.trans hn)
      (hd k _ h) (hd j _ hx))
  push Not at hx
  rw [sum_eq_zero (fun j hj => ite_eq_right (hx j (by have := mem_range.mp hj; omega)))]
  split <;> norm_num

lemma total_stops (R : ℝ) (N : ℕ) :
    ∑ j ∈ range (N+1), prob slope (dropAt R (n := j)) ≤ 1 := by
  simpa using stop_sum (fun _ => dropAt R) N le_rfl (fun _ => False)
    (R := R) (fun _ _ h => h) (fun _ _ _ _ => id)

def blank (r : ℕ) : Bits r := fun _ => false

lemma blank_level (hj : j ≤ n) : level (blank n) j = -(j:ℝ)*slope := by
  have he : ones (blank n) j = 0 := by
    induction j with
    | zero => simp
    | succ j ih => simp [ones_succ _ hj,ih (by omega),blank]
  simp [level,height,he]

lemma blank_flow (hj : j ≤ n) : flow h (blank n) j = h/2^j := by
  induction j with
  | zero => simp [flow]
  | succ j ih =>
    rw [flow,ih (by omega),input,dite_eq_left (show j<n from hj)]
    simp [blank,pow_succ]
    ring

def kill (r : ℕ) := (1-slope)^(r+1)

lemma kill_bias (r : ℕ) : Bias (kill r) :=
  ⟨pow_pos slope_bias.compl.1 _,pow_lt_one₀ slope_bias.compl.1.le slope_bias.compl.2 (by omega)⟩

lemma blank_prob (r : ℕ) : prob slope (fun w => w = blank (r+1)) = kill r := by
  have hc : count (blank (r+1)) = 0 := by
    have hh := blank_level (le_refl (r+1))
    rw [level_last] at hh
    exact_mod_cast (by linarith : (count (blank (r+1)):ℝ) = 0)
  rw [prob_sum]
  rw [sum_eq_single (blank (r+1))]
  · simp [wt,hc,kill]
  · exact fun _ _ h => ite_eq_right h
  · simp

theorem killed (hf : h/2^(r+1) < a) (N : ℕ) :
    ∑ j ∈ range (N+1), prob slope (crossing (r*slope) a h (n := j)) + kill r ≤ 1 := by
  let Q := fun w : Bits (r+1) => w = blank (r+1)
  have hn : r+1 ≤ N+(r+1) := by omega
  rw [← blank_prob,← front_prob hn Q]
  apply stop_sum _ N (by omega) _ (R := r*slope) (fun _ _ h => h.1)
  rintro j hj w ⟨hd,hl⟩ hw
  change front (r+1) w = blank (r+1) at hw
  have hj' : j ≤ N+(r+1) := by omega
  rcases le_or_gt j r with ht|ht
  · have he := hd.1
    rw [(front_pair (h := h) hj' le_rfl w).1,← (front_pair (h := h) hn (by omega : j ≤ r+1) w).1,
      hw,blank_level (by omega)] at he
    have hm := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ r by exact_mod_cast ht) slope_bias.1.le
    linarith
  have he := hl (r+1) (by omega) ht
  rw [(front_pair (h := h) hj' ht w).2,← (front_pair (h := h) hn le_rfl w).2,
    hw,blank_flow le_rfl] at he
  exact not_lt.mpr he hf

end
end Collatz.B2
