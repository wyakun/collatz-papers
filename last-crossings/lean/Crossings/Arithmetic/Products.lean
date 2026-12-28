module
public import Crossings.Arithmetic.Units
public import Crossings.Gap.Data

/-! Products with a fixed finite list of primes, before imposing any growth condition. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External


abbrev Pr := Nat.Primes
abbrev Exp := Pr → ℕ → ℤ

def powRat (p : Pr) (z : ℤ) := (p.val:ℚ)^z

def pwr (U : Ultrafilter ℕ) (p : Pr) (a : ℕ → ℤ) : Q U :=
  seq U fun n => powRat p (a n)

def prodRat (P : Finset Pr) (a : Exp) (n : ℕ) := ∏ p ∈ P, powRat p (a p n)

def places (P : Finset Pr) : Finset Place := insert none (P.image some)

@[simp] theorem inf_mem (P : Finset Pr) : none ∈ places P := Finset.mem_insert_self _ _

@[simp] theorem fin_mem {P : Finset Pr} {p : Pr} : some p ∈ places P ↔ p ∈ P := by
  simp [places]

variable {U : Ultrafilter ℕ} {P R : Finset Pr} {x y : Q U}

/-- No size restriction on the (integer) exponents. -/
def Pure (P : Finset Pr) (x : Q U) : Prop := ∃ a : Exp, seq U (prodRat P a) = x

theorem powRat_nz (p : Pr) (z : ℤ) : powRat p z ≠ 0 := by
  exact zpow_ne_zero _ (by exact_mod_cast p.property.ne_zero : (p.val:ℚ) ≠ 0)

theorem prodRat_nz (P : Finset Pr) (a : Exp) (n : ℕ) : prodRat P a n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => powRat_nz _ _

theorem Pure.nz (h : Pure P x) : x ≠ 0 := by
  obtain ⟨a,rfl⟩ := h
  exact seq_nz.mpr (Eventually.of_forall (prodRat_nz _ _))

theorem seq_prodRat (P : Finset Pr) (a : Exp) :
    seq U (prodRat P a) = ∏ p ∈ P, pwr U p (a p) :=
  seq_prod P (fun p n => powRat p (a p n))

theorem pure_one (U : Ultrafilter ℕ) (P : Finset Pr) : Pure P (1 : Q U) := by
  exact ⟨fun _ _ => 0,(seq_eq (g := fun _ => (1:ℚ))).mpr (by simp [prodRat,powRat])⟩

theorem Pure.mul (hx : Pure P x) (hy : Pure P y) : Pure P (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine ⟨a+b,(seq_eq (g := fun n => prodRat P a n * prodRat P b n)).mpr ?_⟩
  filter_upwards with n
  simp only [prodRat,powRat,Pi.add_apply,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  exact zpow_add₀ (by exact_mod_cast p.property.ne_zero) _ _

theorem Pure.inv (hx : Pure P x) : Pure P x⁻¹ := by
  obtain ⟨a,rfl⟩ := hx
  refine ⟨-a,(seq_eq (g := fun n => (prodRat P a n)⁻¹)).mpr ?_⟩
  filter_upwards with n
  simp only [prodRat,powRat,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

theorem Pure.div (hx : Pure P x) (hy : Pure P y) : Pure P (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem Pure.mono (hx : Pure P x) (h : P ⊆ R) : Pure R x := by
  classical
  obtain ⟨a,rfl⟩ := hx
  refine ⟨fun p => if p ∈ P then a p else 0,seq_eq.mpr ?_⟩
  filter_upwards with n
  unfold prodRat
  rw [← Finset.prod_subset h]
  · exact Finset.prod_congr rfl fun p hp => by simp [hp]
  · intro p _ hp
    simp [hp,powRat]

theorem pure_pwr (U : Ultrafilter ℕ) {p : Pr} (hp : p ∈ P) (a : ℕ → ℤ) :
    Pure P (pwr U p a) := by
  apply Pure.mono _ (Finset.singleton_subset_iff.mpr hp)
  exact ⟨fun _ => a,seq_eq.mpr (by simp [prodRat])⟩

theorem lv_zpow (v : Place) (x : ℚ) (z : ℤ) : lv v (x^z) = z * lv v x := by
  rcases z with n|n
  · simpa using lv_pow v x n
  · simp only [zpow_negSucc,lv_inv,lv_pow,Int.cast_negSucc,Nat.cast_succ,neg_mul]

theorem lv_prod {ι : Type*} (t : Finset ι) (f : ι → ℚ) (v : Place)
    (h : ∀ i ∈ t, f i ≠ 0) :
    lv v (∏ i ∈ t, f i) = ∑ i ∈ t, lv v (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have g := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      lv_mul _ (h i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr g),ih g]

theorem lv_prodRat (P : Finset Pr) (a : Exp) (n : ℕ) (p : Pr) :
    lv (some p) (prodRat P a n) =
      if p ∈ P then -(a p n : ℝ) * log p.val else 0 := by
  unfold prodRat
  rw [lv_prod _ _ _ (fun _ _ => powRat_nz _ _),
    ← Finset.sum_ite_eq' P p (fun q => -(a q n:ℝ) * log q.val)]
  apply Finset.sum_congr rfl
  intro q _
  by_cases ne : q = p
  · subst q
    simp [powRat,lv_zpow,lv_p_self]
  · rw [powRat,lv_zpow,lv_p_other p q (Ne.symm ne),mul_zero,ite_eq_right ne]

theorem ht_pwr (p : Pr) (z : ℤ) :
    ratHeight (powRat p z) = |(z:ℝ)| * log p.val := by
  rw [powRat,ht_zpow,ht_nat]
  simp

theorem ht_factor (P : Finset Pr) (a : Exp) (n : ℕ) {p : Pr} (hp : p ∈ P) :
    ratHeight (powRat p (a p n)) ≤ ratHeight (prodRat P a n) := by
  have h := abs_lv_le (some p) (prodRat P a n)
  have pos : 0 < log (p.val:ℝ) := log_pos (by exact_mod_cast p.property.one_lt)
  rw [lv_prodRat,ite_eq_left hp,abs_mul,abs_neg,abs_of_pos pos] at h
  rwa [ht_pwr]

theorem tail_prodRat (P : Finset Pr) (a : Exp) (n : ℕ) : tail (places P) (prodRat P a n) = 0 := by
  obtain ⟨T,hT⟩ := (tail_eq (places P) (prodRat P a n)).exists
  rw [← hT]
  apply Finset.sum_eq_zero
  rintro (_|p) hv
  · exact ((Finset.mem_sdiff.mp hv).2 (inf_mem _)).elim
  have hp := mt fin_mem.mpr (Finset.mem_sdiff.mp hv).2
  simp only [lp,lv_prodRat,ite_eq_right hp,max_self]

namespace Scale
variable (s : Scale U)

theorem pwr_iff (p : Pr) (a : ℕ → ℤ) :
    pwr U p a ∈ s.L ↔ s.Bdd (fun n => |(a n:ℝ)|) := by
  have hp : 0 < log (p.val:ℝ) := log_pos (by exact_mod_cast p.property.one_lt)
  rw [pwr,s.mem_L]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c / log p.val,?_⟩
    filter_upwards [hc] with n hn
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,← ht_pwr]
    exact hn
  · rintro ⟨c,hc⟩
    refine ⟨c * log p.val,?_⟩
    filter_upwards [hc] with n hn
    rw [heightSeq,ht_pwr,mul_right_comm c]
    exact mul_le_mul_of_nonneg_right hn hp.le

theorem pure_factor (a : Exp) (h : seq U (prodRat P a) ∈ s.L) {p : Pr} (hp : p ∈ P) :
    pwr U p (a p) ∈ s.L :=
  (s.mem_L _).mpr (((s.mem_L _).mp h).mono (Eventually.of_forall fun n =>
    ht_factor P a n hp))

theorem pure_E {z : s.L} (h : Pure P z.val) : s.E (places P) z = 0 := by
  obtain ⟨a,ha⟩ := h
  exact (s.E_spec' (places P) (x := z) ha).unique ((s.rate_const 0).congr
    (Eventually.of_forall fun _ => (tail_prodRat _ _ _).symm))

theorem pure_su {z : s.L} (h : Pure P z.val) : s.SU (places P) z :=
  ⟨s.pure_E h,s.pure_E (z := z⁻¹) h.inv⟩
end Scale


namespace Growth
variable (p : Growth U)

theorem finite_sum {ι : Type*} (t : Finset ι) {f : ι → ℕ → ℝ}
    (h : ∀ i, p.ok (f i)) : p.ok (fun n => ∑ i ∈ t, f i n) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact p.const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact p.add (h i) ih

theorem closed {z : Q U} (h : IsAlgebraic p.field z) : z ∈ p.field := by
  obtain ⟨d,hd,a,e⟩ := integral_eq (isAlgebraic_iff_isIntegral.mp h)
  let f := fun i => rep (a i).val
  have hv : ∀ᶠ n in (U : Filter ℕ), rep z n ^ d =
      ∑ i ∈ Finset.range d, f i n * rep z n ^ i := by
    apply seq_eq.mp
    rw [seq_sum (Finset.range d) (fun i n => f i n * rep z n ^ i)]
    change seq U (rep z) ^ d = ∑ i ∈ Finset.range d, seq U (f i) * seq U (rep z) ^ i
    simp only [f,seq_rep]
    exact e
  show p.ok (heightSeq (rep z))
  have ok : ∀ i, p.ok (heightSeq (f i)) := fun i => (a i).property
  apply p.lower (p.add (p.const (log d)) (p.finite_sum (Finset.range d) ok))
  filter_upwards [hv] with n hn
  exact ⟨ht_nonneg _,root_height _ (fun i => f i n) hd hn⟩
end Growth

theorem split_pow (P : Finset Pr) (a : Exp) (d : ℕ) :
    let q := fun p n => a p n / (d:ℤ)
    let r := fun p n => a p n % (d:ℤ)
    seq U (prodRat P r) * (seq U (prodRat P q)) ^ d = seq U (prodRat P a) := by
  dsimp only
  apply (seq_eq (f := fun n => prodRat P (fun p m => a p m % (d:ℤ)) n *
    prodRat P (fun p m => a p m / (d:ℤ)) n ^ d)).mpr
  filter_upwards with n
  rw [prodRat,prodRat,prodRat,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  unfold powRat
  have nz : (p.val:ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [← zpow_natCast,← zpow_mul,← zpow_add₀ nz,Int.emod_add_ediv_mul]

theorem small_residue (s : Scale U) (P : Finset Pr) (a : Exp) {d : ℕ} (hd : d ≠ 0) :
    seq U (prodRat P (fun p n => a p n % (d:ℤ))) ∈ s.small := by
  rw [seq_prodRat]
  apply s.small.prod_mem
  intro p _
  rw [pwr,s.mem_small]
  have hn : (0:ℤ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hp : 0 < log (p.val:ℝ) := log_pos (by exact_mod_cast p.property.one_lt)
  apply (s.rate_const 0).squeeze (s.rate_const (d * log p.val))
  filter_upwards with n
  refine ⟨ht_nonneg _,?_⟩
  rw [heightSeq,ht_pwr,abs_of_nonneg (by exact_mod_cast Int.emod_nonneg (a p n) hn.ne')]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Int.emod_lt_of_pos (a p n) hn).le) hp.le

namespace Scale
variable (s : Scale U)

theorem closed_small {z : Q U} (h : IsAlgebraic s.small z) : z ∈ s.small :=
  s.little.closed h

theorem closed_L {z : Q U} (h : IsAlgebraic s.L z) : z ∈ s.L :=
  s.big.closed h

theorem mem_pow {d : ℕ} (hd : d ≠ 0) {z : Q U} (h : z ^ d ∈ s.L) : z ∈ s.L := by
  induction z using Germ.inductionOn with
  | _ f =>
    apply (s.mem_L f).mpr
    apply ((s.mem_L (fun n => f n ^ d)).mp h).mono
    filter_upwards with n
    rw [heightSeq,heightSeq,ht_pow]
    exact le_mul_of_one_le_left (ht_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hd)

theorem w_pow (v : Place) (x : s.L) (d : ℕ) :
    s.w v (x^d) = d * s.w v x := by
  have e := s.w_spec' v (x := x^d) (f := fun n => s.realiz x n ^ d)
    (show (seq U (s.realiz x)) ^ d = _ by simp)
  simp only [lv_pow] at e
  exact neg_injective ((e.unique ((s.w_spec v x).mul d)).trans (mul_neg _ _))

theorem divide_pure (g : s.L) (hg : Pure P g.val) (d : ℕ) (hd : d ≠ 0) :
    ∃ y : s.L, Pure P y.val ∧ ∀ v, d * s.w v y = s.w v g := by
  obtain ⟨a,ha⟩ := hg
  let q := fun p n => a p n / (d:ℤ)
  let r := fun p n => a p n % (d:ℤ)
  have eq : seq U (prodRat P r) * seq U (prodRat P q) ^ d = g.val :=
    (split_pow P a d).trans ha
  let k : s.L := ⟨seq U (prodRat P r),s.small_le (small_residue s P a hd)⟩
  have kk : k ∈ s.K := small_residue s P a hd
  have kn : k.val ≠ 0 := Pure.nz (P := P) ⟨r,rfl⟩
  have ly : seq U (prodRat P q) ∈ s.L := by
    apply s.mem_pow hd
    rw [mul_comm,← eq_div_iff kn] at eq
    rw [eq]
    exact s.L.div_mem g.property k.property
  let y : s.L := ⟨seq U (prodRat P q),ly⟩
  have yn : y ≠ 0 := fun e => Pure.nz (x := y.val) (P := P) ⟨q,rfl⟩ (congrArg Subtype.val e)
  have e : k * y^d = g := Subtype.ext eq
  refine ⟨y,⟨q,rfl⟩,fun v => ?_⟩
  rw [← e,s.w_mul v (show k ≠ 0 from fun h => kn (congrArg Subtype.val h))
    (pow_ne_zero _ yn),s.w_pow,s.w_small v kk,zero_add]
end Scale

end Crossings.Arithmetic
