module
public import Crossings.Parameters.Controlled
public import Crossings.Orbit.Displacement

/-! The complex coordinates and their diagonal behavior. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Parameters Real

open scoped Topology
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)


def embed : W.scale.L →+* A U := (inc U).comp W.scale.L.subtype
def horizontal (t : ℝ) := W.embed (W.X (W.date t))
def vertical (t : ℝ) := W.embed (W.S (W.date t))

def algClass (t u : ℝ) : Prop :=
  IsAlgebraic W.scale.B (W.S (W.date u) - W.S (W.date t))

theorem embed_small {r : W.scale.L} (h : r ∈ W.scale.K) : W.embed r ∈ tiny W.scale :=
  ⟨r.val,h,rfl⟩

theorem embed_base {r : W.scale.L} (h : r ∈ W.scale.B) : W.embed r ∈ wideC W.scale :=
  ⟨r.val,W.scale.BQ_wideAll (W.scale.BQ_mem.mpr h),rfl⟩

theorem horizontal_mem (t : ℝ) : W.horizontal t ∈ wideC W.scale := W.embed_base (W.X_B _)

theorem horizontal_ne (t : ℝ) : W.horizontal t ≠ 0 :=
  (map_ne_zero W.embed).mpr (W.X_ne _)

theorem embed_alg (input : Schlickewei) {z : W.scale.L} :
    IsAlgebraic (wideC W.scale) (W.embed z) ↔ IsAlgebraic W.scale.B z :=
  (algebraic_map (K := W.scale.wideAll) (x := z.val) (inc U)).trans
    (W.scale.algebraic_wideAll input)

theorem algClass_iff (input : Schlickewei) (t u : ℝ) :
    W.algClass t u ↔ IsAlgebraic (wideC W.scale) (W.vertical u - W.vertical t) := by
  rw [algClass,← W.embed_alg input,map_sub,vertical,vertical]

variable {t u : ℝ}

theorem horizontal_ratio (ht : t ∈ Icc 0 W.T) (hu : u ∈ Icc 0 W.T)
    (h : IsAlgebraic (tiny W.scale) (W.horizontal u / W.horizontal t)) :
    t = u := by
  rw [horizontal,horizontal,←map_div₀] at h
  let y := W.R (W.date t) (W.date u)
  have k : y ∈ W.scale.K :=
    W.scale.closed_small ((algebraic_map (K := W.scale.small) (x := y.val) (inc U)).mp h)
  have e := W.scale.w_small v2 k
  unfold y R at e
  rw [W.scale.w_div _ (W.X_ne _) (W.X_ne _),W.X_two (W.at_date u) (W.date_lim hu),
    W.X_two (W.at_date t) (W.date_lim ht)] at e
  exact (mul_right_cancel₀ log_two_pos.ne' (sub_eq_zero.mp e)).symm

theorem D_tends {z : ℕ → ℝ} (ht : t ∈ Icc 0 W.T) (hz : ∀ n, z n ∈ Icc 0 W.T)
    (l : Tendsto z atTop (𝓝 t)) :
    Tendsto (fun n => W.scale.h (W.D (W.date t) (W.date (z n)))) (U : Filter ℕ) (𝓝 0) := by
  have g := ((l.mono_left W.cofinal).sub (tendsto_const_nhds (x := t))).abs.const_mul (log 4)
  rw [sub_self,abs_zero,mul_zero] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun n => W.scale.h_nonneg _) (fun n => W.D_height (W.at_date t) (W.at_date (z n))
      (W.date_lim ht) (W.date_lim (hz n)))

theorem R_tends {z : ℕ → ℝ} (ht : t ∈ Icc 0 W.T) (hz : ∀ n, z n ∈ Icc 0 W.T)
    (l : Tendsto z atTop (𝓝 t)) :
    Tendsto (fun n => W.scale.h (W.R (W.date t) (W.date (z n)))) (U : Filter ℕ) (𝓝 0) := by
  have g := ((l.mono_left W.cofinal).sub (tendsto_const_nhds (x := t))).abs.const_mul (log 2+log 3)
  rw [sub_self,abs_zero,mul_zero] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun n => W.scale.h_nonneg _) (fun n => W.R_height (W.at_date t) (W.at_date (z n))
      (W.date_lim ht) (W.date_lim (hz n)))

theorem horizontal_LF {z : ℕ → ℝ} (ht : t ∈ Icc 0 W.T) (hz : ∀ n, z n ∈ Icc 0 W.T)
    (l : Tendsto z atTop (𝓝 t)) :
    seq U (fun n => W.horizontal (z n) / W.horizontal t) ∈ LF (tiny W.scale) := by
  have e : (fun n => W.horizontal (z n) / W.horizontal t) =
      (fun n => W.embed (W.R (W.date t) (W.date (z n)))) := by
    funext n
    rw [R,map_div₀,horizontal,horizontal]
  rw [e]
  exact vanishing W.scale (fun n => W.R (W.date t) (W.date (z n))) (W.R_tends ht hz l)

theorem vertical_LF {z : ℕ → ℝ} (ht : t ∈ Icc 0 W.T) (hz : ∀ n, z n ∈ Icc 0 W.T)
    (l : Tendsto z atTop (𝓝 t)) :
    seq U (fun n => W.vertical (z n) - W.vertical t) ∈ LF (wideC W.scale) := by
  have eq : (fun n => W.vertical (z n) - W.vertical t) =
      fun n => W.horizontal t * W.embed (W.D (W.date t) (W.date (z n))) := by
    funext n
    rw [horizontal,←map_mul,W.D_mul,map_sub,vertical,vertical]
  rw [eq]
  exact (LF (wideC W.scale)).mul_mem (LF_const (W.horizontal_mem t))
    (LF_mono (small_wide W.scale)
      (vanishing W.scale (fun n => W.D (W.date t) (W.date (z n))) (W.D_tends ht hz l)))

theorem horizontal_controlled : Controlled (tiny W.scale) W.T W.horizontal := by
  intro t ht u hu l
  let r := seq U (fun n => W.horizontal (u n) / W.horizontal t)
  have nz : Parameters.const U _ (W.horizontal t) ≠ 0 :=
    (map_ne_zero _).mpr (W.horizontal_ne _)
  have nr : r ≠ 0 :=
    seq_nz.mpr (Eventually.of_forall fun _ => div_ne_zero (W.horizontal_ne _) (W.horizontal_ne _))
  refine ⟨⟨r,W.horizontal_LF ht hu l⟩,0,fun e => nr (congrArg Subtype.val e),?_⟩
  change seq U (W.horizontal ∘ u) = Parameters.const U _ (W.horizontal t) *
    (seq U (W.horizontal ∘ u) / Parameters.const U _ (W.horizontal t)) + 0
  rw [add_zero,mul_div_cancel₀ _ nz]

theorem vertical_controlled : Controlled (wideC W.scale) W.T W.vertical := by
  intro t ht u hu l
  refine ⟨1,⟨_,W.vertical_LF ht hu l⟩,one_ne_zero,?_⟩
  change seq U (W.vertical ∘ u) = Parameters.const U _ (W.vertical t) * 1 +
    (seq U (W.vertical ∘ u) - Parameters.const U _ (W.vertical t))
  rw [mul_one,add_sub_cancel]

theorem shifted_controlled (a : A U) :
    Controlled (wideC W.scale) W.T (fun t => W.vertical t - a) := by
  intro t ht u hu l
  refine ⟨1,⟨_,W.vertical_LF ht hu l⟩,one_ne_zero,?_⟩
  change seq U (W.vertical ∘ u) - Parameters.const U _ a =
    Parameters.const U _ (W.vertical t - a) * 1 +
    (seq U (W.vertical ∘ u) - Parameters.const U _ (W.vertical t))
  rw [mul_one,map_sub]
  ring

theorem horizontal_tight : Tight (tiny W.scale) W.T W.horizontal Eq := by
  intro t ht u hu l h
  let F := tiny W.scale
  let b := Parameters.const U _ (W.horizontal t)
  have bi : b⁻¹ ∈ extended F := (extended F).inv_mem (const_extended F (W.horizontal t))
  have ba : IsAlgebraic (extended F) b⁻¹ :=
    isAlgebraic_algebraMap (R := extended F) (A := Ultra U (A U)) (⟨_,bi⟩ : extended F)
  have a : IsAlgebraic (extended F) (seq U (fun n => W.horizontal (u n) / W.horizontal t)) := by
    change IsAlgebraic (extended F) (seq U (W.horizontal ∘ u) / b)
    rw [div_eq_mul_inv]
    exact h.mul ba
  exact (specialize F W.cofinal (W.horizontal_LF ht hu l) a).mono fun n hn =>
    W.horizontal_ratio ht (hu n) hn

theorem vertical_tight (input : Schlickewei) :
    Tight (wideC W.scale) W.T W.vertical W.algClass := by
  intro t ht u hu l h
  let F := wideC W.scale
  have ba : IsAlgebraic (extended F) (Parameters.const U _ (W.vertical t)) :=
    isAlgebraic_algebraMap (A := Ultra U (A U)) (⟨_,const_extended F (W.vertical t)⟩ : extended F)
  exact (specialize F W.cofinal (W.vertical_LF ht hu l) (h.sub ba)).mono fun n hn =>
    (W.algClass_iff input t (u n)).mpr hn

end Crossings.Geometry.Window
