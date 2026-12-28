module
public import Crossings.Orbit.States
public import Crossings.Finite.PointLaw

/-! A two-term consequence of the Subspace Theorem for cycles. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External

open scoped Topology
variable {U : Ultrafilter ℕ}


theorem Scale.binomial (s : Scale U) (input : Schlickewei) {S : Finset Place}
    (hi : none ∈ S) {z : s.L} (h : s.SU S z) (nz : z ≠ 0)
    (v : Place) (sep : s.w v z ≠ 0) :
    z - 1 ≠ 0 ∧ s.w none (z - 1) ≤ 0 := by
  let x : Bool → s.L := fun i => if i then z else 1
  let a : Bool → s.K := fun i => if i then 1 else -1
  have hx : ∀ i, s.SU S (x i) := by
    rintro (_ | _)
    · exact s.SU_small S s.K.one_mem
    · exact h
  have n : ∀ i, x i ≠ 0 := by rintro (_ | _) <;> simp [x,nz]
  have inj : Function.Injective (fun i w => s.w w (x i)) := by
    intro i j e
    have f := congrFun e v
    cases i <;> cases j <;> try rfl
    · exact (sep (by simpa [x] using f.symm)).elim
    · exact (sep (by simpa [x] using f)).elim
  obtain ⟨i,_,m⟩ := Finset.univ.exists_min_image (fun i => s.w none (x i)) Finset.univ_nonempty
  have k := s.units_min input hi hx n inj a (by rintro (_ | _) <;> simp [a])
    none i (fun j => m j (Finset.mem_univ j))
  have e : (∑ i, a i • x i) = z - 1 := by simp [a,x,sub_eq_add_neg]
  rw [e] at k
  exact ⟨k.1,k.2.le.trans (by simpa [x] using m false (Finset.mem_univ false))⟩

theorem cycle_gap (input : Schlickewei) : Finite.ProductGap := by
  intro U N Q _ grow bd c hc small
  let s : Scale U := ⟨Finite.size N,tendsto_natCast_atTop_atTop.comp grow⟩
  let f := fun n => (2:ℚ)^N n / 3^Q n
  have mem : seq U f ∈ s.L := by
    apply (s.mem_L _).mpr
    refine ⟨ratHeight 2 + ratHeight 3,?_⟩
    filter_upwards [bd] with n hn
    apply (ht_div _ _).trans
    rw [ht_pow,ht_pow,add_mul,mul_comm (ratHeight 2),mul_comm (ratHeight 3)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (ht_nonneg _))
  let z : s.L := ⟨_,mem⟩
  have pure : Pure corePrimes z.val := by
    have a := pure_pwr U (p := two) (P := corePrimes) (by simp [corePrimes])
      (fun n => (N n:ℤ))
    have b := pure_pwr U (p := three) (P := corePrimes) (by simp [corePrimes])
      (fun n => (Q n:ℤ))
    have eq : z.val = pwr U two (fun n => (N n:ℤ)) / pwr U three (fun n => (Q n:ℤ)) := by
      apply (seq_eq (f := f) (g := fun n => powRat two (N n) / powRat three (Q n))).mpr
      filter_upwards with n
      simp [f,powRat,two,three]
    rw [eq]
    exact a.div b
  have w : s.w v2 z = log 2 := by
    have self : lv v2 2 = -log 2 := by simpa [v2,two] using lv_p_self two
    have other : lv v2 3 = 0 := by simpa [v2,two,three] using lv_p_other two three primes_ne
    apply neg_injective
    apply (s.w_spec' v2 (x := z) (f := f) rfl).unique
    have e := s.rate_self.mul (-log 2)
    rw [mul_one] at e
    apply e.congr
    filter_upwards with n
    dsimp only [f]
    rw [lv_div _ (by positivity) (by positivity),lv_pow,lv_pow,self,other,mul_zero,sub_zero,
      mul_comm]
  have k := s.binomial input (inf_mem _) (z := z) (s.pure_su pure)
    (fun e => pure.nz (congrArg Subtype.val e)) v2 (w.trans_ne (Real.log_pos (by norm_num : (1:ℝ)<2)).ne')
  let g := fun n => f n - 1
  have eq : seq U g = (z-1).val := rfl
  have bad : ∀ᶠ n in (U : Filter ℕ), lv none (g n) ≤ -c * s.H n := by
    have ne : seq U g ≠ 0 := fun e => k.1 (Subtype.ext (eq.symm.trans e))
    filter_upwards [small,seq_nz.mp ne] with n hn he
    apply (log_le_iff_le_exp (abs_pos.mpr (show (g n:ℝ) ≠ 0 by exact_mod_cast he))).mpr
    simpa only [g,f,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hn
  have le := (s.w_spec' none eq).le (s.rate_self.mul (-c)) bad
  linarith [k.2]

end Crossings.Arithmetic

