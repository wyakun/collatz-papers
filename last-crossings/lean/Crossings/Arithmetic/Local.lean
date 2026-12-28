module
public import Crossings.Arithmetic.Fields
public import Crossings.External

/-! The rational product formula and local description of logarithmic height. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External


@[simp] theorem la_zero (v : Place) : localAbs v 0 = 0 := by
  cases v <;> simp [localAbs,padicNorm.zero]

@[simp] theorem la_one (v : Place) : localAbs v 1 = 1 := by
  cases v <;> simp [localAbs]

theorem la_pos (v : Place) {x : ℚ} (e : x ≠ 0) : 0 < localAbs v x := by
  cases v with
  | none => exact abs_pos.mpr (by exact_mod_cast e)
  | some p =>
    let _ := Fact.mk p.property
    simp only [localAbs]
    exact_mod_cast show 0 < padicNorm p.val x from
      (padicNorm.nonneg _).lt_of_ne (padicNorm.ne_zero e).symm

theorem la_nonneg (v : Place) (x : ℚ) : 0 ≤ localAbs v x := by
  by_cases h : x = 0
  · simp [h]
  exact (la_pos v h).le

@[simp] theorem la_neg (v : Place) (x : ℚ) : localAbs v (-x) = localAbs v x := by
  cases v <;> simp [localAbs,padicNorm.neg]

theorem la_mul (v : Place) (x y : ℚ) :
    localAbs v (x*y) = localAbs v x * localAbs v y := by
  cases v with
  | none => simp [localAbs,abs_mul]
  | some p =>
    let _ := Fact.mk p.property
    simp [localAbs,padicNorm.mul]

theorem la_div (v : Place) (x y : ℚ) :
    localAbs v (x/y) = localAbs v x / localAbs v y := by
  cases v with
  | none => simp [localAbs,abs_div]
  | some p =>
    let _ := Fact.mk p.property
    simp [localAbs,padicNorm.div]

theorem la_pow (v : Place) (x : ℚ) (n : ℕ) :
    localAbs v (x^n) = localAbs v x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,la_mul,ih,pow_succ]

theorem la_add (p : Nat.Primes) (x y : ℚ) :
    localAbs (some p) (x+y) ≤ max (localAbs (some p) x) (localAbs (some p) y) := by
  let _ := Fact.mk p.property
  simp only [localAbs]
  exact_mod_cast padicNorm.nonarchimedean (p := p.val) (q := x) (r := y)

theorem la_triangle (v : Place) (x y : ℚ) :
    localAbs v (x+y) ≤ localAbs v x + localAbs v y := by
  cases v with
  | none => simpa only [localAbs,Rat.cast_add] using abs_add_le (x:ℝ) (y:ℝ)
  | some p =>
    exact (la_add p x y).trans (max_le (le_add_of_nonneg_right (la_nonneg _ _))
      (le_add_of_nonneg_left (la_nonneg _ _)))

def lv (v : Place) (x : ℚ) : ℝ := log (localAbs v x)
def lp (v : Place) (x : ℚ) : ℝ := max (lv v x) 0

@[simp] theorem lv_zero (v : Place) : lv v 0 = 0 := by simp [lv]
@[simp] theorem lv_one (v : Place) : lv v 1 = 0 := by simp [lv]
@[simp] theorem lv_neg (v : Place) (x : ℚ) : lv v (-x) = lv v x := by simp [lv]
theorem lv_mul (v : Place) {x y : ℚ} (a : x ≠ 0) (b : y ≠ 0) :
    lv v (x*y) = lv v x + lv v y := by
  unfold lv
  rw [la_mul,log_mul (la_pos _ a).ne' (la_pos _ b).ne']

theorem lv_div (v : Place) {x y : ℚ} (a : x ≠ 0) (b : y ≠ 0) :
    lv v (x/y) = lv v x - lv v y := by
  unfold lv
  rw [la_div,log_div (la_pos _ a).ne' (la_pos _ b).ne']

@[simp] theorem lv_inv (v : Place) (x : ℚ) : lv v x⁻¹ = - lv v x := by
  unfold lv
  rw [← one_div,la_div,la_one,one_div,log_inv]

theorem lv_pow (v : Place) (x : ℚ) (n : ℕ) : lv v (x^n) = n * lv v x := by
  unfold lv
  rw [la_pow,log_pow]

theorem lp_nonneg (v : Place) (x : ℚ) : 0 ≤ lp v x := le_max_right _ _

theorem lp_mul (v : Place) (x y : ℚ) :
    lp v (x*y) ≤ lp v x + lp v y := by
  by_cases e : x = 0 ∨ y = 0
  · rcases e with e|e <;> simp [lp,e]
  rw [lp,lv_mul v (not_or.mp e).1 (not_or.mp e).2]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (lp_nonneg _ _) (lp_nonneg _ _))


theorem lv_nat_inf (n : ℕ) : lv none n = log (n:ℝ) := by
  simp [lv,localAbs]

theorem lv_p_self (p : Nat.Primes) :
    lv (some p) p.val = - log (p.val:ℝ) := by
  let _ := Fact.mk p.property
  simp [lv,localAbs,padicNorm.padicNorm_p_of_prime]

theorem lv_p_other (p q : Nat.Primes) (e : p ≠ q) :
    lv (some p) q.val = 0 := by
  let _ := Fact.mk p.property
  let _ := Fact.mk q.property
  have ne : p.val ≠ q.val := fun w => e (Subtype.ext w)
  simp [lv,localAbs,padicNorm.padicNorm_of_prime_of_ne ne]

theorem ev_mem {α : Type*} (v : α) :
    ∀ᶠ S : Finset α in atTop, v ∈ S :=
  (eventually_ge_atTop ({v} : Finset α)).mono fun _ h => h (Finset.mem_singleton_self _)

theorem product_nat (n : ℕ) :
    ∀ᶠ S : Finset Place in atTop, ∑ v ∈ S, lv v n = 0 := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    let q : Nat.Primes := ⟨p,hp⟩
    filter_upwards [ev_mem (none : Place), ev_mem (some q)] with S hi hq
    have e : ({none, some q} : Finset Place) ⊆ S := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hq)
    rw [← Finset.sum_subset e (f := fun v => lv v p)]
    · change ∑ v ∈ ({none, some q} : Finset Place), lv v q.val = 0
      simp [lv_nat_inf,lv_p_self]
    · rintro (_|v) _ hn
      · simp at hn
      · exact lv_p_other v q (by simpa using hn)
  | mul a b ha hb =>
    by_cases h : a = 0 ∨ b = 0
    · rcases h with h|h <;> simp [h]
    obtain ⟨pa,pb⟩ := not_or.mp h
    filter_upwards [ha,hb] with S hA hB
    have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast pa
    have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast pb
    simp only [Nat.cast_mul,lv_mul _ ha' hb',Finset.sum_add_distrib,hA,hB,add_zero]

theorem product_int (z : ℤ) :
    ∀ᶠ S : Finset Place in atTop, ∑ v ∈ S, lv v z = 0 := by
  cases z with
  | ofNat n => simpa using product_nat n
  | negSucc n => simpa only [Int.negSucc_eq,Int.cast_neg,Int.cast_natCast,Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one,lv_neg] using product_nat (n+1)

theorem product_formula (x : ℚ) :
    ∀ᶠ S : Finset Place in atTop, ∑ v ∈ S, lv v x = 0 := by
  by_cases e : x = 0
  · simp [e]
  have hn : (x.num:ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr e
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  filter_upwards [product_int x.num,product_nat x.den] with S a b
  rw [← x.num_div_den]
  simp only [lv_div _ hn hd,Finset.sum_sub_distrib,a,b,sub_zero]

theorem lv_finite (x : ℚ) :
    ∀ᶠ S : Finset Place in atTop, ∀ v ∉ S, lv v x = 0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (product_formula x)
  filter_upwards [eventually_ge_atTop T] with S hS v hv
  have h := hT (insert v S) (le_trans hS (Finset.subset_insert _ _))
  rwa [Finset.sum_insert hv,hT S hS,add_zero] at h

theorem lv_int (p : Nat.Primes) (z : ℤ) : lv (some p) z ≤ 0 := by
  by_cases e : z = 0
  · simp [e]
  let _ := Fact.mk p.property
  apply log_nonpos (la_nonneg _ _)
  simp only [localAbs]
  exact_mod_cast padicNorm.of_int (p := p.val) z

theorem lv_nat (p : Nat.Primes) (z : ℕ) : lv (some p) z ≤ 0 := by
  simpa only [Int.cast_natCast] using lv_int p (z:ℤ)

theorem lp_fin (p : Nat.Primes) (x : ℚ) : lp (some p) x = -lv (some p) x.den := by
  by_cases e : x = 0
  · simp [lp,e]
  let _ := Fact.mk p.property
  have hn : (x.num:ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr e
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have h : lv (some p) x = lv (some p) x.num - lv (some p) x.den := by
    rw [←lv_div _ hn hd,x.num_div_den]
  rw [lp,h]
  by_cases d : p.val ∣ x.den
  · have a : ¬ (p.val:ℤ) ∣ x.num := fun g =>
      Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p.val,p.property,Int.natCast_dvd.mp g,d⟩ x.reduced
    have b : lv (some p) x.num = 0 := by
      simp [lv,localAbs,(padicNorm.int_eq_one_iff _).mpr a]
    rw [b,zero_sub,max_eq_left (neg_nonneg.mpr (lv_nat _ _))]
  · have b : lv (some p) x.den = 0 := by
      rw [lv,localAbs,(padicNorm.nat_eq_one_iff _).mpr d,Rat.cast_one,log_one]
    rw [b,sub_zero,max_eq_right (lv_int _ _),neg_zero]

theorem lp_inf (x : ℚ) : lp none x + lv none x.den = ratHeight x := by
  by_cases e : x = 0
  · simp [lp,e]
  have hn : (x.num:ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr e
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have h : lv none x = lv none x.num - lv none x.den := by
    rw [←lv_div _ hn hd,x.num_div_den]
  rw [lp,h,← max_add_add_right,sub_add_cancel,zero_add,lv_nat_inf]
  have a : lv none (x.num:ℚ) = log (x.num.natAbs:ℝ) := by simp [lv,localAbs]
  rw [a,ratHeight,ratSize,Nat.cast_max]
  have pn : (0:ℝ) < x.num.natAbs := by exact_mod_cast Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr e)
  have pd : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  rcases le_total (x.num.natAbs:ℝ) (x.den:ℝ) with l|l
  · rw [max_eq_right l,max_eq_right (log_le_log pn l)]
  · rw [max_eq_left l,max_eq_left (log_le_log pd l)]

theorem height_formula (x : ℚ) :
    ∀ᶠ S : Finset Place in atTop, ∑ v ∈ S, lp v x = ratHeight x := by
  filter_upwards [product_nat x.den, ev_mem (none : Place)] with S hs hn
  rw [← add_zero (∑ v ∈ S, lp v x),← hs,← Finset.sum_add_distrib,
    Finset.sum_eq_single_of_mem none hn,lp_inf]
  rintro (_|p) _ ne
  · contradiction
  · rw [lp_fin,neg_add_cancel]

theorem part_height_le (x : ℚ) (S : Finset Place) :
    ∑ v ∈ S, lp v x ≤ ratHeight x := by
  obtain ⟨T,hT,a⟩ := ((eventually_ge_atTop S).and (height_formula x)).exists
  rw [← a]
  exact Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => lp_nonneg _ _

theorem lv_le (v : Place) (x : ℚ) : lv v x ≤ ratHeight x := by
  exact (le_max_left _ 0).trans (show lp v x ≤ _ by
    simpa only [Finset.sum_singleton] using part_height_le x {v})

theorem abs_lv_le (v : Place) (x : ℚ) : |lv v x| ≤ ratHeight x := by
  rw [abs_le]
  exact ⟨neg_le.mp (by simpa only [lv_inv,ht_inv] using lv_le v x⁻¹),lv_le v x⟩

theorem la_lp (v : Place) (x : ℚ) : localAbs v x ≤ exp (lp v x) := by
  by_cases h : x = 0
  · rw [h,la_zero]
    exact (exp_pos _).le
  exact (log_le_iff_le_exp (la_pos _ h)).mp (le_max_left _ _)

theorem lp_le_of_la (v : Place) (x : ℚ) {b : ℝ} (hb : 0 ≤ b)
    (ha : localAbs v x ≤ exp b) : lp v x ≤ b := by
  by_cases h : x = 0
  · simpa [lp,h]
  exact max_le ((log_le_iff_le_exp (la_pos _ h)).mpr ha) hb

theorem lp_add (p : Nat.Primes) (x y : ℚ) :
    lp (some p) (x+y) ≤ lp (some p) x + lp (some p) y := by
  apply lp_le_of_la _ _ (add_nonneg (lp_nonneg _ _) (lp_nonneg _ _))
  apply (la_add p x y).trans
  exact max_le ((la_lp _ _).trans (exp_le_exp.mpr (le_add_of_nonneg_right (lp_nonneg _ _))))
    ((la_lp _ _).trans (exp_le_exp.mpr (le_add_of_nonneg_left (lp_nonneg _ _))))

theorem lv_add (v : Place) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x+y ≠ 0) :
    lv v (x+y) ≤ log 2 + max (lv v x) (lv v y) := by
  apply (log_le_iff_le_exp (la_pos _ h)).mpr
  rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2),two_mul]
  apply (la_triangle _ _ _).trans
  exact add_le_add ((log_le_iff_le_exp (la_pos _ hx)).mp (le_max_left _ _))
    ((log_le_iff_le_exp (la_pos _ hy)).mp (le_max_right _ _))

/-- Contribution of the places outside S before taking a limit. -/
def tail (S : Finset Place) (x : ℚ) := ratHeight x - ∑ v ∈ S, lp v x

theorem tail_nonneg (S : Finset Place) (x : ℚ) : 0 ≤ tail S x :=
  sub_nonneg.mpr (part_height_le x S)

theorem tail_le (S : Finset Place) (x : ℚ) : tail S x ≤ ratHeight x :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => lp_nonneg _ _)

theorem tail_eq (S : Finset Place) (x : ℚ) :
    ∀ᶠ T : Finset Place in atTop, ∑ v ∈ T \ S, lp v x = tail S x := by
  filter_upwards [height_formula x,eventually_ge_atTop S] with T hT ht
  rw [tail,eq_sub_iff_add_eq,Finset.sum_sdiff ht,hT]

theorem tail_mul (S : Finset Place) (x y : ℚ) :
    tail S (x*y) ≤ tail S x + tail S y := by
  obtain ⟨T,a,b,c⟩ := ((tail_eq S (x*y)).and ((tail_eq S x).and (tail_eq S y))).exists
  rw [← a,← b,← c,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => lp_mul v x y

theorem tail_add (S : Finset Place) (hi : none ∈ S) (x y : ℚ) :
    tail S (x+y) ≤ tail S x + tail S y := by
  obtain ⟨T,a,b,c⟩ := ((tail_eq S (x+y)).and ((tail_eq S x).and (tail_eq S y))).exists
  rw [← a,← b,← c,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  rintro (_|p) hv
  · exact ((Finset.mem_sdiff.mp hv).2 hi).elim
  · exact lp_add p x y

end Crossings.Arithmetic
