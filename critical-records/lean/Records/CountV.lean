module

public import Records.SelectionV
public import Records.Representative

/-! Corollary 8.7 on the canonical input-bit encodings. Each history is counted once, independently of the number of odd lifts. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Rees
open GapLaw (radius)
open Scale (rateV)

variable {α K D : ℝ} {n S : ℕ}

/-- Binary entropy in bits at the critical density. -/
def theta := -(Rates.slope*log Rates.slope + (1-Rates.slope)*log (1-Rates.slope))/log 2

def multiplicity (P : Bits S → Prop) := (univ.filter P).card
def wordMass (n S : ℕ) := Rates.slope^n * (1-Rates.slope)^(S-n)

theorem fixed_mass {P : Bits S → Prop} (h : ∀ x, P x → count x=n) :
    prob slope P = (multiplicity P:ℝ) * wordMass n S := by
  rw [prob_sum,← sum_filter]
  unfold multiplicity
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => by rw [wt,h x (mem_filter.mp hx).2,wordMass]

lemma wordMass_pos (n S : ℕ) : 0 < wordMass n S :=
  mul_pos (pow_pos slope_bias.1 _) (pow_pos slope_bias.compl.1 _)

theorem entropy_identity (hs : n ≤ S) :
    (wordMass n S)⁻¹ = (3:ℝ)^(theta*n) *
      exp (-((S:ℝ)-log 3/log 2*n)*log (1-Rates.slope)) := by
  have hp := slope_bias.1
  have hq : 0 < 1-Rates.slope := slope_bias.compl.1
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  rw [← exp_log (inv_pos.mpr (wordMass_pos n S)),log_inv,wordMass,
      log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub hs,
      Real.rpow_def_of_pos (by norm_num),← exp_add]
  congr 1
  unfold theta Rates.slope
  field_simp
  ring

lemma count_transfer {P E : Bits S → Prop} {C w : ℝ}
    (h : ∀ x, P x → count x=n) (hs : n ≤ S) (hd : |(S:ℝ)-log 3/log 2*n| ≤ D)
    (hp : |prob slope (fun x => P x ∧ E x) - w * prob slope P| ≤ C) :
    |(multiplicity (fun x => P x ∧ E x):ℝ) - w * multiplicity P| ≤
      C * ((3:ℝ)^(theta*n) * exp (D*|log (1-Rates.slope)|)) := by
  have hc := (abs_nonneg _).trans hp
  rw [fixed_mass (fun _ hx => h _ hx.1),fixed_mass h,← mul_assoc,← sub_mul,
    abs_mul,abs_of_pos (wordMass_pos n S)] at hp
  apply ((le_div_iff₀ (wordMass_pos n S)).mpr hp).trans
  rw [div_eq_mul_inv,entropy_identity hs]
  apply mul_le_mul_of_nonneg_left _ hc
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply (le_abs_self _).trans
  rw [abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

theorem count_Aplus (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hu : α ≤ 1) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ (S : ℕ) (cs : List Cut), |(S:ℝ)-log 3/log 2*n| ≤ D →
      Windows α K n S cs → 1/radius c n ≤ volume cs →
      ∀ (o : Sides) (t : ℝ), 0 ≤ t →
        let E := tests (l := S) o cs n
        let F := actual (S := S) n t
        |(multiplicity (fun x => F x ∧ E x):ℝ) - volume cs * multiplicity F| ≤
          C * volume cs * (3:ℝ)^(theta*n) * rateV n := by
  obtain ⟨M,_,c,hc,H⟩ := selection_V lines logs hα hu hK
  refine ⟨c,hc,?_⟩
  intro D hD
  obtain ⟨C,V,hC,hV,h⟩ := H D hD
  refine ⟨(C+V)*exp (D*|log (1-Rates.slope)|),by positivity,?_⟩
  filter_upwards [h,Scale.duration (mul_nonneg hD (log_pos (by norm_num : (1:ℝ)<2)).le)]
    with n h htime
  intro S cs hs hw hv o t ht E F
  obtain ⟨B,U,ε,_,_,_,h⟩ := h
  obtain ⟨g,_,_,hp⟩ := h S cs hs hw hv
  have hn := (htime S (duration_log hs)).1
  apply (count_transfer (P := F) (E := E) (fun _ hx => hx.1) hn hs (hp o t ht).2.2.2.2.1).trans
  exact le_of_eq (by ring)

end
end Collatz.B2
