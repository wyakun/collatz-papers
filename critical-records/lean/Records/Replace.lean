module

public import Records.Peel
public import Mathlib.Data.Int.ModEq

/-! The second substitution. Each fixed past may choose an arbitrary
signed shift and an excess count. No measurable choice of a competitor
is required, and the image is enlarged only after bounding multiplicity. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Exchange Finset Classical Filter

noncomputable section

variable {d l : ℕ}

/-- A functional inverse on a relation is enough for a weighted count. -/
theorem transport (A : Bits d → Prop) (B : Bits l → Prop) (R : Bits d → Bits l → Prop)
    (q : ℝ) (hq : 0 ≤ q)
    (hex : ∀ x, A x → ∃ y, B y ∧ R x y)
    (hi : ∀ x y z, A x → A y → R x z → R y z → x = y)
    (hw : ∀ x z, A x → B z → R x z → wt slope x ≤ q * wt slope z) :
    prob slope A ≤ q * prob slope B := by
  let f (x : Bits d) : Bits l := if h : A x then (hex x h).choose else fun _ => false
  have hf (x : Bits d) (h : A x) : B (f x) ∧ R x (f x) := by
    rw [show f x = (hex x h).choose from dite_eq_left h]
    exact (hex x h).choose_spec
  let S := univ.filter A
  have ha {x} (h : x ∈ S) : A x := (mem_filter.mp h).2
  have hinj : Set.InjOn f S := by
    intro x hx y hy he
    exact hi x y (f y) (ha hx) (ha hy) (he ▸ (hf x (ha hx)).2) (hf y (ha hy)).2
  have hsub : S.image f ⊆ univ.filter B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(hf x (ha hx)).1⟩
  rw [prob_sum,prob_sum,← sum_filter,← sum_filter]
  calc
    _ ≤ ∑ x ∈ S, q * wt slope (f x) := sum_le_sum fun x hx =>
      hw x (f x) (ha hx) (hf x (ha hx)).1 (hf x (ha hx)).2
    _ = q * ∑ z ∈ S.image f, wt slope z := by rw [sum_image hinj,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => (wt_pos slope_bias z).le)) hq

def odds := (1-slope)/slope

lemma odds_bounds : 0 < odds ∧ odds < 1 := by
  unfold odds
  exact ⟨div_pos slope_bias.compl.1 slope_bias.1,
    (div_lt_one slope_bias.1).mpr (by linarith [slope_bounds.1])⟩

theorem weight_ratio {x y : Bits d} {g : ℕ} (hc : count y = count x + g) :
    wt slope x = odds^g * wt slope y := by
  have he : d-count x = g + (d-count y) := by have := count_le y; omega
  rw [wt,he,pow_add,wt,hc,pow_add,odds,div_pow]
  have hp := slope_bias.1
  field_simp

/-- One representative for all the cuts, even for a negative shift. -/
theorem signed_exterior (cs : List Cut) (z : ℤ) :
    ∃ D : ℕ, ∀ i ∈ cs, z ≡ (D:ℤ) [ZMOD (N i.b : ℤ)] := by
  let b := (cs.map Cut.b).sum
  have hn : 0 < (N b : ℤ) := by exact_mod_cast N_pos b
  refine ⟨(z % (N b:ℤ)).toNat,?_⟩
  intro i hi
  rw [Int.toNat_of_nonneg (Int.emod_nonneg z hn.ne')]
  have hb : i.b ≤ b := by
    apply List.single_le_sum (fun _ _ => Nat.zero_le _)
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  have hd : N i.b ∣ N b := pow_dvd_pow _ hb
  exact (Int.ModEq.symm (Int.mod_modEq z (N b:ℤ))).of_dvd (by exact_mod_cast hd)

/-- A past x, k original remaining ones, g extra ones in the replacement,
and the signed difference of the two *remaining* numerators. -/
def replaceable (cs : List Cut) (x : Bits l) (k g : ℕ) (z : ℤ) (y : Bits d) :=
  count y = k ∧ cell cs (count x+k) (num (Fin.append x y)) ∧
    ∃ v : Bits d, count v = k+g ∧ (num y:ℤ) = num v + z

lemma replace_image {cs : List Cut} {x : Bits l} {k g D : ℕ} {z : ℤ}
    (hg : g ≤ count x)
    (hz : ∀ i ∈ cs, (M k:ℤ) * num x + (N l:ℤ)*z ≡ (D:ℤ) [ZMOD (N i.b:ℤ)])
    {y : Bits d} (hy : replaceable cs x k g z y) :
    ∃ v : Bits d, tested cs l (count x-g) 0 (k+g) D v ∧ (num y:ℤ) = num v + z := by
  obtain ⟨hk,he,v,hv,hΔ⟩ := hy
  refine ⟨v,⟨hv,?_⟩,hΔ⟩
  intro i hi
  have hm : num (Fin.append x y) ≡ D + N l * M 0 * num v [MOD N i.b] := by
    rw [num_append,hk,show M 0 = 1 from rfl,mul_one,← Int.natCast_modEq_iff]
    simp only [Nat.cast_add,Nat.cast_mul]
    rw [hΔ,show (M k:ℤ)*num x + N l*((num v:ℤ)+z) =
      (M k:ℤ)*num x + N l*z + N l*num v by ring]
    exact (hz i hi).add_right _
  have hh := he i hi
  rw [Cut.hit,Interior.angle_congr hm] at hh
  rw [show count x-g+(k+g)+0 = count x+k by omega]
  exact hh

theorem equal_time {B v : ℝ} {D : ℕ} {cs : List Cut}
    (free : ∀ j ≥ D, FreeAt B v j)
    (x : Bits l) (k g : ℕ) (z : ℤ) (hg : g ≤ count x)
    (fit : Fits B v D l (count x-g) d cs) :
    prob slope (replaceable (d := d) cs x k g z) ≤ odds^g * cost cs := by
  obtain ⟨W,hW⟩ := signed_exterior cs ((M k:ℤ)*num x + N l*z)
  have hq := pow_nonneg odds_bounds.1.le g
  apply le_trans _ (mul_le_mul_of_nonneg_left (peel free fit 0 (k+g) W) hq)
  refine transport _ _ (fun y u => (num y:ℤ) = num u + z) _ hq
    (fun _ h => replace_image hg hW h) ?_ ?_
  · intro y y' u hy hy' h h'
    apply num_injective (hy.1.trans hy'.1.symm)
    exact_mod_cast h.trans h'.symm
  intro y u hy hu _
  exact (weight_ratio (show count u = count y + g by rw [hy.1,hu.1])).le

lemma Fits.lower {B v : ℝ} {D u a L : ℕ} {cs : List Cut}
    (fit : Fits B v D u a L cs) {a' : ℕ} (ha : a' ≤ a) : Fits B v D u a' L cs := by
  induction fit with
  | nil => exact .nil _
  | tail _ old ih => exact .tail ih old
  | @step m d p i cs _ old he hl hd hh hp hw hu hr ih =>
    exact .step ih old he hl hd (le_trans (by exact_mod_cast
      (show a'+m+i.h ≤ a+m+i.h by omega)) hh) hp hw hu hr

/-- The bound permits an arbitrary choice of parameters at each past.
The cut geometry is checked just once with a = l. -/
theorem past_bound {B v : ℝ} {D g₀ : ℕ} {cs : List Cut}
    (free : ∀ j ≥ D, FreeAt B v j) (fit : Fits B v D l l d cs)
    (k g : Bits l → ℕ) (z : Bits l → ℤ) :
    E slope (fun x : Bits l => prob slope (fun y : Bits d =>
      g₀ ≤ g x ∧ g x ≤ count x ∧ replaceable cs x (k x) (g x) (z x) y)) ≤
    odds^g₀ * cost cs := by
  rw [← E_const (n := l) slope (odds^g₀ * cost cs)]
  apply E_mono slope_bias
  intro x
  by_cases h : g₀ ≤ g x ∧ g x ≤ count x
  · simp only [h.1,h.2,true_and]
    apply (equal_time free x _ _ _ h.2 (fit.lower ((Nat.sub_le _ _).trans (count_le x)))).trans
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one odds_bounds.1.le odds_bounds.2.le h.1) fit.cost_nonneg
  rw [prob_empty slope (fun _ hh => h ⟨hh.1,hh.2.1⟩)]
  exact mul_nonneg (pow_nonneg odds_bounds.1.le _) fit.cost_nonneg

/-- Only the two inputs of B enter the existence of the common constants. -/
theorem replacement_law (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) {B : ℝ} (hb : 0 < B) :
    ∃ v : ℝ, 0 < v ∧ ∃ D : ℕ, ∀ {l d g₀ : ℕ} {cs : List Cut},
      Fits B v D l l d cs → ∀ (k g : Bits l → ℕ) (z : Bits l → ℤ),
      E slope (fun x : Bits l => prob slope (fun y : Bits d =>
        g₀ ≤ g x ∧ g x ≤ count x ∧ replaceable cs x (k x) (g x) (z x) y)) ≤
        odds^g₀ * (3^cs.length * volume cs) := by
  obtain ⟨v,hv,h⟩ := free_at_large lines logs hb
  obtain ⟨D,hD⟩ := eventually_atTop.mp h
  exact ⟨v,hv,D,fun hfit k g z => past_bound hD hfit k g z⟩

end
end Collatz.B2
