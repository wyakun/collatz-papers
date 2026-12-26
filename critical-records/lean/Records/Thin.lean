module

public import Records.Concrete

/-! Anti-concentration of the normalized intercept near a periodic Bellman threshold. After fixing a suffix at most one initial string is possible, with no pair conditioning. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Function Real Rees
variable {S d k n m X Z : ℕ} {u v : Bits k} {y : Bits d} {t a b : ℝ}

def normalized (x : Bits S) := (num x:ℝ)/3^count x

lemma normalized_gain (x : Bits S) : normalized x * gain x = flow 0 x S := by
  rw [flow_num,normalized,gain]
  field_simp

lemma normalized_append (u : Bits k) (y : Bits d) :
    normalized (Fin.append u y) = ((num u:ℝ) + 2^k * normalized y)/3^count u := by
  rw [normalized,normalized,num_append,count_append,pow_add]
  simp only [M,N,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

lemma bits_end (X : ℕ) (h : bits X (k+d) = Fin.append u y) :
    bits (T^[k] X) d = y := by
  rw [append_bits] at h
  have he := (Fin.appendEquiv k d).injective
    (show Fin.appendEquiv k d (bits X k,bits (T^[k] X) d) =
      Fin.appendEquiv k d (u,y) from h)
  exact congrArg Prod.snd he

lemma suffix_table (hm : m ≤ count y)
    (hx : bits X (k+d) = Fin.append u y) (hz : bits Z (k+d) = Fin.append v y) :
    table m (T^[k+d] X) = table m (T^[k+d] Z) := by
  have hf (W : ℕ) (h : bits (T^[k] W) d = y) :
      2^d * T^[k+d] W ≡ num y [MOD 3^m] := by
    have h₁ := count_bits (T^[k] W) d
    have h₂ := num_bits (T^[k] W) d
    rw [h] at h₁ h₂
    rw [Nat.add_comm k d,iterate_add_apply,affine,← h₁,← h₂]
    have h₃ : 3^count y * T^[k] W ≡ 0 [MOD 3^m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 3 hm) _)
    simpa only [zero_add] using h₃.add_right (num y)
  have hp : Nat.Coprime (3^m) (2^d) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  exact table_period (Nat.ModEq.cancel_left_of_coprime hp
    ((hf X (bits_end X hx)).trans (hf Z (bits_end Z hz)).symm))

def thin (n m : ℕ) (t a b : ℝ) (x : Bits S) :=
  count x = n ∧ ∃ X, bits X S = x ∧
    normalized x - t - table m (T^[S] X) / gain x ∈ Set.Icc a b

lemma prefix_order (hc : count u = count v) (he : b-a < 1/3^k)
    (c : ℝ) (hx : normalized (Fin.append u y) - c ∈ Set.Icc a b)
    (hz : normalized (Fin.append v y) - c ∈ Set.Icc a b) :
    num u ≤ num v := by
  by_contra! hh
  have hj : (num v : ℝ)+1 ≤ num u := by exact_mod_cast (show num v + 1 ≤ num u by omega)
  have hd : 1/(3:ℝ)^k ≤ 1/3^count u :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (count_le u))
  have h₁ := hx.2
  have h₂ := hz.1
  rw [normalized_append] at h₁
  rw [normalized_append,← hc] at h₂
  have h₃ : ((num v:ℝ) + 2^k*normalized y)/3^count u + 1/3^count u ≤
      ((num u:ℝ) + 2^k*normalized y)/3^count u := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith only [h₁,h₂,h₃,hd,he]

theorem thin_unique (hm : k+m ≤ n) (he : b-a < 1/3^k)
    (hx : thin n m t a b (Fin.append u y)) (hz : thin n m t a b (Fin.append v y)) : u = v := by
  obtain ⟨h₁,X,hx,hx'⟩ := hx
  obtain ⟨h₂,Z,hz,hz'⟩ := hz
  have hg : gain (Fin.append v y) = gain (Fin.append u y) := by rw [gain,gain,h₁,h₂]
  rw [count_append] at h₁ h₂
  have hc : count u = count v := by omega
  have ht := suffix_table (show m ≤ count y by have := count_le u; omega) hx hz
  rw [hg,← ht,sub_sub] at hz'
  rw [sub_sub] at hx'
  exact num_injective hc (le_antisymm (prefix_order hc he _ hx' hz')
    (prefix_order hc.symm he _ hz' hx'))

lemma single_prefix (P : Bits k → Prop) (hu : ∀ u v, P u → P v → u=v) :
    prob slope P ≤ slope^k := by
  by_cases h : ∃ u, P u
  · obtain ⟨u,h⟩ := h
    rw [prob_sum,sum_eq_single_of_mem u (mem_univ u)]
    · rw [ite_eq_left h,wt]
      have hp : (1-slope) ≤ slope := by linarith [slope_bounds.1]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ slope_bias.compl.1.le hp (k-count u))
        (pow_pos slope_bias.1 (count u)).le).trans
      rw [← pow_add,Nat.add_sub_of_le (count_le u)]
    intro v _ hv
    exact ite_eq_right (fun h' => hv (hu v u h' h))
  rw [prob_empty _ (fun x hx => h ⟨x,hx⟩)]
  exact (pow_pos slope_bias.1 _).le

theorem thin_bound (hm : k+m ≤ n) (he : b-a < 1/3^k) (t : ℝ) :
    prob slope (thin n m t a b (S := k+d)) ≤ slope^k := by
  rw [prob,E_append,E_swap]
  apply le_trans _ (E_const (n := d) slope (slope^k)).le
  apply E_mono slope_bias
  intro y
  exact single_prefix (fun u : Bits k => thin n m t a b (Fin.append u y))
    (fun _ _ hx hz => thin_unique hm he hx hz)

end
end Collatz.B2
