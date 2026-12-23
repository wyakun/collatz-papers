module

public import Collatz.Oscillation.Peak
public import Collatz.Bridge.Levels
public import Collatz.SquareProfile.Weighted

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {q u v : ℝ} {n : ℕ} {w : Word}

lemma phase_form (n : ℕ) : phase n = (bar n:ℝ) - n * Rates.slope := by
  simp [phase,finish]

lemma phase_pos (n : ℕ) : 0 < phase n := finish_pos _ _

lemma phase_zero : phase 0 = 1 := by simp [phase_form,bar]

lemma phase_lt_one (hn : 0 < n) : phase n < 1 := by
  refine lt_of_le_of_ne (phase_lt n) ?_
  rw [phase_form,bar,Nat.cast_add,Nat.cast_one]
  intro h
  exact slope_free _ n hn (show (⌊(n:ℝ)*Rates.slope⌋₊:ℝ) = n * Rates.slope by linarith)

lemma phase_distinct : Function.Injective phase := by
  suffices h : ∀ a b : ℕ, a < b → phase a ≠ phase b by
    intro a b he
    exact le_antisymm (le_of_not_gt (fun k => h _ _ k he.symm)) (le_of_not_gt (fun k => h _ _ k he))
  intro a b hab he
  rw [phase_form,phase_form] at he
  have h : (bar a:ℝ) < bar b := by
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr hab) slope_bias.1]
  apply slope_free (bar b - bar a) (b-a) (by omega)
  rw [Nat.cast_sub (Nat.cast_le.mp h.le),Nat.cast_sub hab.le]
  linarith

def massAt (q : ℝ) (n : ℕ) := positiveMass (1/2) n / scale q n

lemma massAt_nonneg (hq : Tilt q) (n : ℕ) : 0 ≤ massAt q n :=
  div_nonneg (positiveMass_nonneg (by constructor <;> norm_num) _) (scale_pos hq _).le

lemma fair (w : Word) : weight (1/2) w = 1 / 2^w.length := by
  have h : w.count true ≤ w.length := List.count_le_length
  rw [weight,show (1:ℝ)-1/2=1/2 by norm_num,← pow_add,Nat.add_sub_of_le h,div_pow,one_pow]

lemma massAt_eq (hq : Tilt q) (n : ℕ) :
    massAt q n = exp ((n:ℝ)*J q) * Z q ^ (-phase n) * positiveMass (1/2) n := by
  have he : exp ((n:ℝ)*J q) * scale q n = Z q ^ phase n := by
    rw [scale,rpow_def_of_pos hq.odds.1,phase_form,J,
      show B q^n = exp ((n:ℝ)*log (B q)) by rw [exp_nat_mul,exp_log hq.bpos],
      show Z q^bar n = exp ((bar n:ℝ)*log (Z q)) by rw [exp_nat_mul,exp_log hq.odds.1],
      ← exp_add,← exp_add]
    congr 1
    ring
  rw [massAt,rpow_neg hq.odds.1.le,← he]
  have h := scale_pos hq n
  field_simp

lemma rise_eq (hw : w ∈ bag n) (h : standard.Up w) (hn : 0 < n) :
    standard.rise w = ((w.count true-bar n:ℕ):ℝ) + phase n := by
  have he : w.length = n := mem_bag.mp hw
  have hc := h.pos (List.length_pos_iff.mp (by omega))
  simp only [standard,rise,he,one_mul] at hc ⊢
  rw [Nat.cast_sub ((bar_iff n _).mpr (sub_pos.mp hc)),phase_form]
  ring

lemma massAt_word (hq : Tilt q) (hw : w ∈ bag n) (h : standard.Up w) (hn : 0 < n) :
    weight (1/2) w / scale q n = Z q ^ (w.count true-bar n) * weight q w := by
  have he : w.length = n := mem_bag.mp hw
  have hc := h.pos (List.length_pos_iff.mp (by omega))
  simp only [standard,rise,he,one_mul] at hc
  rw [fair,he,div_eq_iff (scale_pos hq _).ne',scale]
  have hh := fair_word hq w.get
  rw [← weight_ofFn,← count_ofFn,List.ofFn_get,he] at hh
  rw [← hh,← Nat.add_sub_of_le ((bar_iff n _).mpr (sub_pos.mp hc)),pow_add,Nat.add_sub_cancel_left]
  ring

lemma fair_pos (n : ℕ) : 0 < positiveMass (1/2) n := by
  have hw : standard.Up (List.replicate n true) := by
    intro a b he ha
    have hl : a.length ≤ n := by
      have : n = a.length + b.length := by rw [← List.length_append,← he,List.length_replicate]
      omega
    have hc : a.count true = a.length := by
      have ht : List.replicate a.length true = a := by
        rw [← min_eq_left hl,List.take_replicate.symm,he,List.take_left]
      simpa using congrArg (List.count true) ht.symm
    have hp : (0:ℝ) < a.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr ha)
    simp only [standard,rise,one_mul,hc]
    exact sub_pos.mpr (mul_lt_of_lt_one_right hp slope_bias.2)
  apply sum_pos' (fun _ _ => weight_nonneg (by constructor <;> norm_num) _)
  exact ⟨List.replicate n true,mem_filter.mpr ⟨mem_bag.mpr List.length_replicate,hw⟩,
    by rw [fair]; positivity⟩

lemma massAt_pos (hq : Tilt q) (n : ℕ) : 0 < massAt q n :=
  div_pos (fair_pos _) (scale_pos hq _)

lemma upto_standard (u : ℝ) (n : ℕ) : upto slope u n = standard.part u n := by
  have hm : ∀ w ∈ (bag n).filter (fun w => standard.Up w ∧ standard.rise w < u),
      standard.rise w ∈ standard.strip n u := by
    intro w hw
    obtain ⟨hw,h,h'⟩ := mem_filter.mp hw
    exact mem_strip.mpr ⟨mem_image.mpr ⟨w,hw,rfl⟩,h.nonneg,h'⟩
  rw [upto,law,Line.part]
  refine Eq.trans ?_ ((sum_fiberwise_of_maps_to hm (weight Rates.slope)).symm.trans ?_)
  · congr 1; ext; simp only [mem_filter]
  apply sum_congr rfl
  intro x hx
  rw [Q,law,filter_filter]
  have hx' := (mem_strip.mp hx).2.2
  congr 1
  ext w
  simp only [mem_filter,and_congr_right_iff]
  exact fun _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt hx'⟩,h.2⟩⟩

lemma upto_zero (q : ℝ) (hu : 0 < u) : upto q u 0 = 1 := by
  have hs : bag 0 = {[]} := by ext; simp
  have h : standard.Up [] := by intro a b he ha; simp [ha] at he
  simp [upto,law,sum_filter,hs,h,hu,weight]

lemma massAt_zero (q : ℝ) : massAt q 0 = 1 / Z q := by
  have hs : bag 0 = {[]} := by ext; simp
  have h : standard.Up [] := by intro a b he ha; simp [ha] at he
  simp [massAt,positiveMass,law,sum_filter,hs,h,scale,bar,weight]

def paths (n : ℕ) := (bag n).filter standard.Up

lemma paths_mem (hw : w ∈ paths n) : w ∈ bag n ∧ standard.Up w := mem_filter.mp hw

lemma massAt_paths (hq : Tilt q) (hn : 0 < n) :
    massAt q n = ∑ w ∈ paths n, Z q ^ (w.count true-bar n) * weight q w := by
  rw [massAt,positiveMass,law,sum_div]
  exact sum_congr rfl fun _ hw => massAt_word hq (paths_mem hw).1 (paths_mem hw).2 hn

lemma upto_paths (q u : ℝ) (n : ℕ) :
    upto q u n = ∑ w ∈ paths n, if standard.rise w < u then weight q w else 0 := by
  rw [upto,law,← sum_filter,paths,filter_filter]
  congr 1
  ext
  simp only [mem_filter]

lemma Q_paths (q u : ℝ) (n : ℕ) :
    standard.Q q n u = ∑ w ∈ paths n, if standard.rise w = u then weight q w else 0 := by
  rw [Q,law,← sum_filter,paths,filter_filter]
  congr 1
  ext
  simp only [mem_filter]

lemma atom_path {h : ℕ} (hw : w ∈ paths n) (hn : 0 < n) :
    standard.rise w = (h:ℝ)+phase n ↔ h = w.count true - bar n := by
  rw [rise_eq (paths_mem hw).1 (paths_mem hw).2 hn,add_left_inj,Nat.cast_inj,eq_comm]

lemma geom_ite (hq : Tilt q) (S : ℕ → Prop) [DecidablePred S] (x : ℝ) :
    Summable (fun i => Z q ^ i * if S i then x else 0) := by
  have h := hq.odds
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one h.1.le h.2).mul_right |x|)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos h.1 i)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos h.1 _).le
  split <;> simp

theorem massAt_Q (hq : Tilt q) (hn : 0 < n) :
    massAt q n = ∑' h : ℕ, Z q ^ h * standard.Q q n (h+phase n) := by
  simp_rw [Q_paths,mul_sum]
  rw [Summable.tsum_finsetSum (fun w _ => geom_ite hq _ _),massAt_paths hq hn]
  apply sum_congr rfl
  intro w hw
  simp only [mul_ite,mul_zero,atom_path hw hn,tsum_ite_eq]

def switch (q u v : ℝ) := Z q / (1-Z q) + if u < v then (1:ℝ) else 0

lemma sum_switch (hq : Tilt q) (hu : 0 < u) (hu' : u ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) (k : ℕ) (x : ℝ) :
    ∑' i : ℕ, Z q ^ i * (if (k:ℝ)+u < i+v then x else 0) =
      Z q ^ k * x * switch q u v := by
  let f := fun i : ℕ => Z q ^ i * (if (k:ℝ)+u < i+v then x else 0)
  have hs : Summable f := geom_ite hq _ _
  have he : ∑ i ∈ range k, f i = 0 := by
    apply sum_eq_zero
    intro i hi
    have hl : (i:ℝ)+1 ≤ k := by exact_mod_cast mem_range.mp hi
    simp [f,show ¬((k:ℝ)+u < i+v) by linarith]
  change ∑' i, f i = _
  rw [← hs.sum_add_tsum_nat_add k,he,zero_add,((summable_nat_add_iff k).mpr hs).tsum_eq_zero_add]
  have hh (i : ℕ) : f (i+1+k) = Z q^i * (Z q * Z q^k * x) := by
    have h : (k:ℝ)+u < ((i+1+k:ℕ):ℝ)+v := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    simp only [f,h,ite_true,pow_add,pow_one]
    ring
  simp only [zero_add,hh,tsum_mul_right,tsum_geometric_of_lt_one hq.odds.1.le hq.odds.2]
  simp only [f,switch,add_lt_add_iff_left]
  split <;> ring

theorem upto_series (hq : Tilt q) (hv : 0 < v) (hv' : v ≤ 1) (n : ℕ) :
    ∑' h : ℕ, Z q^h * upto q (h+v) n = massAt q n * switch q (phase n) v := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have h0 (h : ℕ) : upto q (h+v) 0 = 1 := upto_zero q (by positivity)
    simp only [h0,
      mul_one,tsum_geometric_of_lt_one hq.odds.1.le hq.odds.2,massAt_zero,
      phase_zero,switch,ite_eq_right (not_lt.mpr hv'),add_zero]
    have hh := hq.odds.1
    field_simp
  simp_rw [upto_paths,mul_sum]
  rw [Summable.tsum_finsetSum (fun w _ => geom_ite hq _ _),massAt_paths hq hn,sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [rise_eq (paths_mem hw).1 (paths_mem hw).2 hn]
  exact sum_switch hq (phase_pos n) (phase_lt n) hv hv' _ _

end

end Collatz.Oscillation
