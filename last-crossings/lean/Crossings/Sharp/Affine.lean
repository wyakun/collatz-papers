module
public import Crossings.Sharp.WordEnds
public import Crossings.Sharp.Weights
public import Crossings.Applications.Windows

/-! Every date in the periodic suffix has one of three small
translations. This proves deletion of the entire open band and
also identifies the inverse prefix intercepts on perturbed dates. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Filter Geometry Geometry.Window Arithmetic Real Set
open scoped Classical Topology

variable {U : Ultrafilter ℕ} {p : Pr}
  (W : Window U (Finite.size spanN) spanN (start p.val))

def intercept : W.scale.L := mainFactor W p - W.N 0

theorem intercept_val (hp : 5 ≤ p.val) :
    seq U (fun n => 10*(2:ℚ)^half n) = (intercept W).val := by
  unfold intercept
  change _ = (mainFactor W p).val - (W.N 0).val
  rw [← main_val,← W.N0]
  refine (seq_eq (g:=fun n => (2:ℚ)^spanN n * (p.val:ℚ)^half n - start p.val n)).mpr ?_
  filter_upwards [W.cofinal (eventually_gt_atTop 0)] with n hn
  rw [start,Nat.cast_mul,Nat.cast_sub (base_gt hp hn).le,spanN,two_mul,pow_add]
  push_cast
  rw [mul_pow]
  ring

theorem intercept_ne (hp : 5 ≤ p.val) : intercept W ≠ 0 := by
  intro e
  have h := (intercept_val W hp).trans (congrArg Subtype.val e)
  exact (seq_nz.mpr (Eventually.of_forall (fun _ => by positivity))) h

theorem intercept_two (hp : 5 ≤ p.val) :
    W.scale.w v2 (intercept W) = log 2 / 2 := by
  have a : lv v2 2 = -log 2 := by simpa [v2,two] using lv_p_self two
  have r : W.scale.Rate (fun n => (half n:ℝ)) (1/2) := middle_lim W
  apply neg_injective
  rw [show -(log 2 / 2) = 0 + -log 2 * (1/2) by ring]
  apply (W.scale.w_spec' v2 (x:=intercept W) (intercept_val W hp)).unique
  apply ((W.scale.rate_const (lv v2 10)).add (r.mul (-log 2))).congr
  filter_upwards with n
  rw [lv_mul _ (by norm_num) (by positivity),lv_pow,a]
  ring

/-- Choose a single rational phase after passing to the ultrafilter. -/
theorem phase {i : ℕ → ℕ} {t : ℝ} (hp : 5 ≤ p.val) (hi : Within U spanN i)
    (li : Lim U (Finite.size spanN) i t) (late : 1/2 < t) :
    ∃ r : W.scale.K, r ≠ 0 ∧ W.N i = moving W p i + r.val ∧
      W.S i = intercept W + r.val * W.X i := by
  let E := fun (n : ℕ) (a : ℚ) => Finite.px (start p.val n) (i n) *
    ((step^[i n] (start p.val n) : ℚ) - a) = (2:ℚ)^spanN n * (p.val:ℚ)^half n
  have cases' : ∀ᶠ n in (U : Filter ℕ), E n (-10) ∨ E n (-5) ∨ E n (-7) := by
    filter_upwards [W.cofinal (eventually_gt_atTop 0),hi,W.lim_lt (middle_lim W) li late]
      with n hn le gt
    obtain ⟨r,hr,eq⟩ := suffix _ _ _ hp hn gt.le le
    rcases hr with rfl | rfl | rfl
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr eq)
  have fixed : ∃ a : ℚ, a ≠ 0 ∧ ∀ᶠ n in (U : Filter ℕ), E n a := by
    rw [Ultrafilter.eventually_or,Ultrafilter.eventually_or] at cases'
    rcases cases' with h | h | h
    · exact ⟨-10,by norm_num,h⟩
    · exact ⟨-5,by norm_num,h⟩
    · exact ⟨-7,by norm_num,h⟩
  obtain ⟨a,na,ea⟩ := fixed
  have sm : seq U (fun _ => a) ∈ W.scale.small :=
    (W.scale.mem_small _).mpr (W.scale.rate_const (ratHeight a))
  let r : W.scale.K := ⟨⟨_,W.scale.small_le sm⟩,sm⟩
  have nz : r ≠ 0 := by
    intro e
    exact (seq_nz.mpr (Eventually.of_forall (fun _ => na)))
      (congrArg (fun b : W.scale.K => b.val.val) e)
  have h : W.X i * (W.N i - r.val) = mainFactor W p := by
    apply Subtype.ext
    change (W.X i).val * ((W.N i).val - seq U (fun _ => a)) = _
    rw [← W.X_val hi,← W.N_val hi,← main_val]
    exact (seq_eq (f:=fun n => Finite.px (start p.val n) (i n) *
      ((step^[i n] (start p.val n) : ℚ) - a))).mpr ea
  refine ⟨r,nz,?_,?_⟩
  · apply sub_eq_iff_eq_add.mp
    exact (eq_div_iff (W.X_ne i)).mpr ((mul_comm _ _).trans h)
  · rw [S,intercept,← h]
    ring

theorem middle_value (hp : 5 ≤ p.val) : W.p (1/2) = left p.val := by
  have hm : Within U spanN half := Eventually.of_forall fun n => by unfold spanN; omega
  apply tendsto_nhds_unique (W.p_lim hm (middle_lim W))
  have t := (lo_tendsto hp).mono_left W.cofinal
  simpa only [lo,bits,Geometry.ht,div_mul_cancel₀ _ log_two_pos.ne'] using t

theorem open_band (hp : 5 ≤ p.val) : Ioo (left p.val) (right p.val) ⊆ W.band := by
  apply Ioo_subset_Ioo
  · rw [← middle_value W hp]
    apply W.h₀_le
    rw [Finite.full_time W]
    norm_num
  · exact (tendsto_nhds_unique ((hi_tendsto hp).mono_left W.cofinal)
      (Finite.bit_end_lim W)).le

theorem crossing_late (hp : 5 ≤ p.val) {h : ℝ} (m : h ∈ Ioo (left p.val) (right p.val)) :
    1/2 < W.q h := by
  by_contra! lt
  refine m.1.not_ge ?_
  rw [← middle_value W hp]
  rcases lt.eq_or_lt with a | a
  · rw [← a,W.p_q (open_band W hp m)]
  · exact W.after_q a (by rw [Finite.full_time W]; norm_num)

/-- The whole positive-width open band is covered by rational witnesses. -/
theorem no_survivors (hp : 5 ≤ p.val) :
    W.G W.RationalHit ∩ Ioo (left p.val) (right p.val) = ∅ := by
  rw [W.survivors_rational]
  apply eq_empty_of_forall_notMem
  rintro h ⟨g,l,r⟩
  obtain ⟨c,lc,ch⟩ := exists_between l
  obtain ⟨d,hd,dr⟩ := exists_between r
  have mc : c ∈ Ioo (left p.val) (right p.val) := ⟨lc,ch.trans r⟩
  have md : d ∈ Ioo (left p.val) (right p.val) := ⟨l.trans hd,dr⟩
  obtain ⟨a,_,_,ha⟩ := phase W hp (W.at_I c) (W.I_lim c) (crossing_late W hp mc)
  obtain ⟨b,_,_,hb⟩ := phase W hp (W.at_I d) (W.I_lim d) (crossing_late W hp md)
  exact g.2.1 ⟨c,d,open_band W hp mc,open_band W hp md,⟨ch,hd⟩,
    intercept W,a,b,by rw [ha,mul_comm],by rw [hb,mul_comm]⟩

end Crossings.Sharp
