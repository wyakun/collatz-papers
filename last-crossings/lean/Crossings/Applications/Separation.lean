module
public import Crossings.Applications.Polynomials
public import Crossings.Gap.Strict
public import Crossings.Gap.Separation

/-! Separating an integral target from the polynomial at scale. -/
@[expose] public section
noncomputable section
namespace Crossings.Specified
open Filter Set Arithmetic External Geometry Real

open scoped Topology
variable {U : Ultrafilter ℕ}

variable {k d M m : ℕ} {P : Finset Pr} {δ ρ ε : ℝ}


section
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Gap.Data K L V)

theorem mono_unit (u : Fin k → L) (hu : ∀ i, u i ≠ 0)
    (gu : ∀ i, Units.mk0 (u i) (hu i) ∈ D.G) (a : Exp k) :
    ∃ g ∈ D.G, (g : L) = mono u a := by
  let f (i) := Units.mk0 (u i) (hu i)
  refine ⟨a.prod (fun i e => f i ^ e),D.G.prod_mem (fun i _ => D.G.pow_mem (gu i) (a i)),?_⟩
  simp [Finsupp.prod,mono,f]

theorem polynomial_bound (v : V) (u : Fin k → L)
    (s : Finset (Exp k)) (c : Exp k → K) (l : ℝ) (hl : l < 0)
    (lo : ∀ a ∈ s, l ≤ D.w v (mono u a)) :
    l ≤ D.w v (∑ a ∈ s, c a • mono u a) := by
  let p := ∑ a ∈ s, c a • mono u a
  by_contra! h
  have g := D.strict_smul_sum v (D.w v p) s c (mono u)
    (fun a ha => Or.inr (h.trans_le (lo _ ha)))
  change p = 0 ∨ D.w v p < D.w v p at g
  change D.w v p < l at h
  rw [g.resolve_right (lt_irrefl _),D.w_zero] at h
  exact h.not_ge hl.le

theorem impossible [CharZero K] (v w : V) (u x : Fin k → L) (hu : ∀ i, u i ≠ 0)
    (gu : ∀ i, Units.mk0 (u i) (hu i) ∈ D.G)
    (hx : ∀ i, x i ≠ 0) (hw : ∀ i, D.w w (x i) = D.w w (u i))
    (herr : ∀ i, D.w w (u i) < D.w w (x i - u i))
    (s : Finset (Exp k)) (c : Exp k → K) (hc : ∀ a ∈ s, c a ≠ 0)
    (sep : ∀ a ∈ s, a ≠ 0 → ∀ b ∈ s, b ≠ 0 →
      D.w v (mono u a) = D.w v (mono u b) → a = b)
    (neg : ∀ a ∈ s, a ≠ 0 → D.w v (mono u a) < 0)
    (a : Exp k) (ha : a ∈ s) (han : a ≠ 0)
    (lo : ∀ d ∈ s, D.w w (mono u a) ≤ D.w w (mono u d)) (hl : D.w w (mono u a) < 0)
    {b : L} (hb : IsAlgebraic D.B b) (ho : b ∈ D.O) (hv : 0 ≤ D.w v b)
    (close : D.w w (mono u a) < D.w w (b - ∑ d ∈ s, c d • mono x d)) : False := by
  classical
  let t := s.erase 0
  let i : ↥t := ⟨a,Finset.mem_erase.mpr ⟨han,ha⟩⟩
  let _ : Nonempty ↥t := ⟨i⟩
  have ms (j : ↥t) := Finset.mem_erase.mp j.property
  choose g hg eg using fun j : ↥t => mono_unit D u hu gu j.val
  refine D.no_approximation v w hb ho hv g hg (fun j => c j.val)
    (fun j => hc _ (ms j).2) ?_ ?_ ⟨i,?_⟩
  · intro p q e
    dsimp only at e
    rw [eg,eg] at e
    exact Subtype.ext (sep _ (ms p).2 (ms p).1 _ (ms q).2 (ms q).1 e)
  · intro j
    rw [eg]
    exact neg _ (ms j).2 (ms j).1
  let l := D.w w (mono u a)
  let P := D.above w l
  let r := ∑ d ∈ s, c d • mono x d
  let z := ∑ d ∈ s, c d • mono u d
  let z' := ∑ d ∈ t, c d • mono u d
  have h₁ : b - r ∈ P := fun _ => close
  have h₂ : r - z ∈ P := fun ne =>
    (D.strict_polynomial w u x hu hx hw (fun j => Or.inr (herr j)) l s c lo).resolve_left ne
  have h₃ : z - z' ∈ P := by
    by_cases m : (0 : Exp k) ∈ s
    · have e : z = c 0 • mono u 0 + z' := (Finset.add_sum_erase _ _ m).symm
      rw [e,add_sub_cancel_right]
      apply P.smul_mem
      intro _
      change D.w w (mono u a) < D.w w (mono u 0)
      simpa [mono,D.w_one] using hl
    · have e : t = s := Finset.erase_eq_of_notMem m
      have f : z' = z := by simp [z',z,e]
      rw [f,sub_self]
      exact P.zero_mem
  have e : ∑ j, c j.val • (g j : L) = z' := by
    simp_rw [eg]
    exact Finset.sum_attach t (fun d => c d • mono u d)
  dsimp only
  rw [eg,e]
  have f : b-z' ∈ P := by
    simpa only [sub_add_sub_cancel] using P.add_mem (P.add_mem h₁ h₂) h₃
  exact or_iff_not_imp_left.mpr f

end

theorem negative_weight (t : Fin k → ℝ) (ht : ∀ i, t i < 0) {a : Exp k} (ha : a ≠ 0) :
    weight t a < 0 := by
  unfold weight Finsupp.sum
  exact Finset.sum_neg (fun i hi => mul_neg_of_pos_of_neg
    (by exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (ht i))
    (Finsupp.support_nonempty_iff.mpr ha)

theorem interior_window {x N : ℕ → ℕ}
    (growth : Tendsto N U atTop) (pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n)
    (hm : 1 < m) (hr : 0 < ρ) (near : ∀ᶠ n in (U : Filter ℕ), Near m ρ (x n) (N n))
    {j : ℕ → Fin k → ℕ} (hd : 0 < δ)
    (hj : ∀ᶠ n in (U : Filter ℕ), Interior m δ (N n) (j n)) :
    ∃ J : ℕ → ℕ, Nonempty (Window U (Finite.size N) J x) ∧
      ∀ i, Window.Within U J (fun n => j n i) := by
  let r := log (m:ℝ) / log 2
  let J : ℕ → ℕ := fun n => ⌊r * N n⌋₊
  let s : Scale U := ⟨Finite.size N,tendsto_natCast_atTop_atTop.comp growth⟩
  have pm : 1 ≤ (m:ℝ) := by exact_mod_cast hm.le
  have rp : 0 ≤ r := div_nonneg (log_nonneg pm) log_two_pos.le
  have len : s.Bdd (fun n => (J n:ℝ)) :=
    ⟨r,Eventually.of_forall fun n => Nat.floor_le (mul_nonneg rp (Nat.cast_nonneg _))⟩
  have start : s.Bdd (fun n => log ((x n:ℝ)+1)) := by
    refine ⟨log 3 + log m,?_⟩
    filter_upwards [near,growth.eventually (eventually_gt_atTop 0)] with n hn large
    have e : (m:ℝ)^((1-ρ)*(N n:ℝ)) ≤ (m:ℝ)^N n := by
      conv_rhs => rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le pm (by nlinarith [Nat.cast_nonneg (α := ℝ) (N n)])
    have h : (x n:ℝ) + 1 ≤ 3 * (m:ℝ)^N n := by
      have hh := (le_abs_self _).trans (hn.trans e)
      linarith [one_le_pow₀ pm (n:=N n)]
    have b := Finite.bits_power hm (by norm_num : (1:ℝ) ≤ 3) large h
    rw [bits,div_mul_eq_mul_div] at b
    exact (div_le_div_iff_of_pos_right log_two_pos).mp b
  refine ⟨J,(Window.exists_iff s).mpr ⟨pos,len,start⟩,?_⟩
  intro i
  filter_upwards [hj] with n hn
  exact Nat.le_floor ((hn i).2.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hd.le)
    (Nat.cast_nonneg _)))

variable {N J x : ℕ → ℕ} (W : Window U (Finite.size N) J x)
    {j : ℕ → Fin k → ℕ} {t : Fin k → ℝ}

theorem weight_rate (l : ∀ i, Lim U (Finite.size N) (fun n => j n i) (t i)) (a : Exp k) :
    W.scale.Rate (fun n => weight (fun i => (j n i : ℝ)) a) (weight t a) :=
  W.scale.rate_sum a.support (a := fun i n => (a i:ℝ) * (j n i:ℝ))
    (fun i _ => Scale.Rate.mul (s := W.scale) (x := fun n => (j n i:ℝ)) (l i) _)

theorem date_weight (st : Schlickewei)
    (u : Fin k → W.scale.L) (hu : ∀ i, u i ≠ 0)
    (e : ∀ i, W.scale.w v2 (u i) = -t i * log 2) (a : Exp k) :
    W.scale.w v2 (mono u a) = weight t a * (-log 2) := by
  rw [show W.scale.w v2 (mono u a) =
      a.sum (fun i n => (n:ℝ) * W.scale.w v2 (u i)) from
    (W.scale.data st).w_monomial v2 u hu a]
  simp only [weight,Finsupp.sum,Finset.sum_mul,e,mul_neg,neg_mul,mul_assoc,Finset.sum_neg_distrib]

theorem distinct_weights (st : Schlickewei)
    (u : Fin k → W.scale.L) (hu : ∀ i, u i ≠ 0)
    (e : ∀ i, W.scale.w v2 (u i) = -t i * log 2)
    (l : ∀ i, Lim U (Finite.size N) (fun n => j n i) (t i))
    {s : Finset (Exp k)} (hd : 0 < δ)
    (sep : ∀ᶠ n in (U : Filter ℕ), Separated δ (N n) (j n) s) :
    ∀ a ∈ s, a ≠ 0 → ∀ b ∈ s, b ≠ 0 →
      W.scale.w v2 (mono u a) = W.scale.w v2 (mono u b) → a = b := by
  intro a ha na b hb nb eq
  by_contra ne
  rw [date_weight W st u hu e a,date_weight W st u hu e b] at eq
  have g := mul_right_cancel₀ (neg_ne_zero.mpr log_two_pos.ne') eq
  have m := (W.scale.rate_self.mul δ).le
    (((weight_rate W l a).sub (weight_rate W l b)).abs)
    (sep.mono fun n hn => hn a ha na b hb nb ne)
  rw [g,sub_self,abs_zero,mul_one] at m
  exact hd.not_ge m

include W in
theorem interior_time (l : ∀ i, Lim U (Finite.size N) (fun n => j n i) (t i))
    (hd : 0 < δ) (hj : ∀ᶠ n in (U : Filter ℕ), Interior m δ (N n) (j n)) (i : Fin k) :
    0 < t i ∧ t i * log 2 < log m := by
  have r : W.scale.Rate (fun n => (j n i:ℝ)) (t i) := l i
  have a := (W.scale.rate_self.mul δ).le r (hj.mono fun n hn => (hn i).1)
  have b := r.le (W.scale.rate_self.mul (log m/log 2 - δ)) (hj.mono fun n hn => (hn i).2)
  rw [mul_one] at a b
  exact ⟨hd.trans_le a,(lt_div_iff₀ log_two_pos).mp (b.trans_lt (sub_lt_self _ hd))⟩

theorem negative_mono (st : Schlickewei) (u : Fin k → W.scale.L) (hu : ∀ i, u i ≠ 0)
    (v : Place) (h : ∀ i, W.scale.w v (u i) < 0) (a : Exp k) (ha : a ≠ 0) :
    W.scale.w v (mono u a) < 0 :=
  ((W.scale.data st).w_monomial v u hu a).trans_lt (negative_weight _ h ha)

theorem minimum_term (st : Schlickewei) (u : Fin k → W.scale.L) (hu : ∀ i, u i ≠ 0)
    (h : ∀ i, W.scale.w none (u i) < 0) (s : Finset (Exp k)) (ne : ∃ a ∈ s, a ≠ 0) :
    ∃ a ∈ s, a ≠ 0 ∧ W.scale.w none (mono u a) < 0 ∧
      ∀ b ∈ s, W.scale.w none (mono u a) ≤ W.scale.w none (mono u b) := by
  obtain ⟨b,hb,bn⟩ := ne
  obtain ⟨a,ha,lo⟩ := s.exists_min_image (fun d => W.scale.w none (mono u d)) ⟨b,hb⟩
  have v := (lo b hb).trans_lt (negative_mono W st u hu none h b bn)
  refine ⟨a,ha,?_,v,lo⟩
  rintro rfl
  simp [mono] at v

end Crossings.Specified
