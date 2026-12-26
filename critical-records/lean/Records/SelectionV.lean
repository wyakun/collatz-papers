module

public import Records.Admissions

/-! Selection for actual critical records in prescribed cells. All auxiliary estimates and choices are internal. The two named inputs are inherited from Fourier–Rees. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Rees
open GapLaw (radius loss)
open Scale

variable {α K : ℝ}

lemma duration_log {n S : ℕ} {D : ℝ} (h : |(S:ℝ)-log 3/log 2*n| ≤ D) :
    |n*log 3-S*log 2| ≤ D*log 2 := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  rw [show (n:ℝ)*log 3-S*log 2 = -((S:ℝ)-log 3/log 2*n)*log 2 by field_simp; ring,
    abs_mul,abs_neg,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_right h ht.le

set_option maxHeartbeats 800000 in
/-- (V), the invariant comparison law and the resulting discrepancy of
the true record event. The choice of matching and precision precedes D.
The barriers are fixed before the duration, cell or margin. -/
theorem selection_V (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hu : α ≤ 1) (hK : 0 < K) :
    ∃ M : MatchingAt, Valid M ∧ ∃ c : ℝ, 0 < c ∧
    ∀ D : ℝ, 0 ≤ D → ∃ C V : ℝ, 0 < C ∧ 0 < V ∧
    ∀ᶠ n : ℕ in atTop, ∃ B U ε : ℝ, 0 ≤ B ∧ 0 ≤ U ∧ 0 < ε ∧
    ∀ (S : ℕ) (cs : List Cut), |(S:ℝ)-log 3/log 2*n| ≤ D →
      Windows α K n S cs → 1/radius c n ≤ volume cs →
      let m := ⌊α*n/100⌋₊
      let p := ⌊α*n/4⌋₊
      ∃ g : Layout S cs, g.Room (α/5000) K n ∧ g.Fixed p ∧
      ∀ (o : Sides) (t : ℝ), 0 ≤ t →
        let E := tests (l := S) o cs n
        let F := actual (S := S) n t
        let G := proxy g M n p m (m/10) t B U ε
        g.Accepts M G ∧
        charge E (volume cs) (fun x => G x ∧ ¬F x) ≤ 5*(3^cs.length+1)*volume cs/(n:ℝ)^3 ∧
        discrepancy F G E (volume cs) ≤ C * volume cs * rateV n ∧
        |prob slope (fun x => G x ∧ E x) - volume cs * prob slope G| ≤ V * volume cs * loss 8 n ∧
        |prob slope (fun x => F x ∧ E x) - volume cs * prob slope F| ≤
          (C+V) * volume cs * rateV n ∧
        ∀ A, g.observes M A →
          |prob slope (fun x => (F x ∧ A x) ∧ E x) -
           volume cs * prob slope (fun x => F x ∧ A x)| ≤ (C+V) * volume cs * rateV n := by
  let δ := α/5000
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM,c,V,κ,hc,hV,hκ,hh⟩ := finite_V lines logs hd hα hK
  obtain ⟨b,hb,hfalse⟩ := false_price lines logs hα hK
  refine ⟨M,hM,min (min c b) (cap δ),lt_min (lt_min hc hb) (cap_pos hd),?_⟩
  intro D hD
  have hD' := mul_nonneg hD (log_pos (by norm_num : (1:ℝ)<2)).le
  obtain ⟨A,hA,hh⟩ := hh _ hD'
  obtain ⟨C,hC,hp⟩ := Scale.choose hκ hd
  let r := ⌈3/α⌉₊
  let F₀ := totalC δ C (D*log 2) A V r
  refine ⟨F₀,2^r*V,totalC_pos hd hC hD' hA hV r,by positivity,?_⟩
  filter_upwards [hh,hfalse,hp,clocks hα hu,Scale.duration hD',Scale.tails hd,x_large 2,eventually_gt_atTop 0]
    with n hh hfalse hp hcl htime htail hx hn
  obtain ⟨z,hz⟩ := hp
  refine ⟨z.B,z.U,z.ε,hz.b0,hz.u0,hz.eps,?_⟩
  intro S cs hs hwin hw m p
  let J := m/10
  let l := m/2
  let f := ⌊α*n/8⌋₊
  change Clocks δ α n p m J l f at hcl
  have hs' := duration_log hs
  obtain ⟨hnS,hS⟩ := htime S hs'
  have hmn := hcl.small
  have hl := hcl.lle
  have hvb := lower_precision (min_le_left _ _) hw
  have hv := lower_precision (min_le_left _ _) hvb
  have hfb := lower_precision (min_le_right _ _) hvb
  have hw' := lower_precision (min_le_right _ _) hw
  have hk : z.k ≤ J := by exact_mod_cast hz.ksmall.trans hcl.jlow
  have hj := hcl.jle
  have hlg : (z.L:ℝ)+f ≤ α*n/4 := by
    have hm := hz.Lsmall
    unfold Params.H at hm
    rw [Nat.cast_add] at hm
    linarith only [hm,hcl.gap,Nat.cast_nonneg (α := ℝ) z.E]
  obtain ⟨hnum,g,hr,hfix⟩ := hwin.layout hα hn hcl.fit hcl.start (hcl.space.trans hnS)
  have hcount : cs.length ≤ r := number hα hn hnum hS
  have hpos := (g.width hr).1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ S by omega)
  have ht : 1 ≤ x n := by linarith
  have ha : 0 < a n := by unfold a; have := zero_lt_one.trans_le ht; positivity
  have ha' : a n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hpr := hz.absorb hC hD' hd hA hV hn ht hs' hS hcl (htail.1 p hcl.start) hpos hcount
    (htail.2 _ hw')
  have hb := block_bound hV hn hpos.le hcount
  refine ⟨g,hr,hfix,?_⟩
  intro o t ht' E F G
  have result := hh g hr hcl.early hwin hv hs' p m J z.k z.L z.E (trial n) z.Q z.H z.R
    (z.u J) z.g z.W f t z.B z.U z.ε (a n) o hfix hcl.positive (by omega)
    hj (by omega) (by omega) hcl.reserve (hz.trunc _ hS) hz.reserve ht' hz.b0 hz.u0 hz.eps
    (hz.short hcl hS) ha ha' (hz.offset _ hS) hlg (covered_gap hw' hcl.lower)
  have hfp := hfalse g M hcl.early hwin hfb p m J z.L z.E (trial n) z.Q z.H z.R
    (z.u J) z.g z.W f t z.B z.U z.ε (a n) o (hz.short hcl hS) hcl.positive
    ha ha' (hz.offset _ hS) hlg (covered_gap hw' hcl.lower) ht'
  have hf := hz.false_absorb hn hcl.first (by omega) hS hpos
  refine ⟨g.core_accept,hfp.trans hf,result.1.trans hpr,result.2.1.trans hb,?_⟩
  have hv' := hb.trans (mul_le_mul_of_nonneg_left ((loss_unit hn).trans (unit_le hn ht))
    (show 0 ≤ 2^r*V*volume cs by positivity))
  have hfull := add_le_add hv' hpr
  have hc' : 2^r*V*volume cs*rateV n + F₀*volume cs*rateV n =
      (F₀+2^r*V)*volume cs*rateV n := by ring
  exact ⟨result.2.2.1.trans (hfull.trans hc'.le),
    fun A hA => (result.2.2.2 A hA).trans (hfull.trans hc'.le)⟩

end
end Collatz.B2
