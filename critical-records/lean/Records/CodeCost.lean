module

public import Records.BandCode

/-! The continuation has at most two choices per bit. Its entropy is strictly smaller than the gain in product weight. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {S n L t d e r q R : ℕ} {K y u : ℝ}
    {x : Bits S} {w : Bits t}

def ratio (L : ℕ) := slope^L / (1-slope)^(L+extra L)

lemma ratio_pos (L : ℕ) : 0 < ratio L :=
  div_pos (pow_pos slope_bias.1 _) (pow_pos slope_bias.compl.1 _)

lemma weight (hx : count x=n+L) (hw : count w=n) (hr : t+r=S+extra L) :
    wt slope x = ratio L * (1-slope)^r * wt slope w := by
  have hq := slope_bias.compl.1
  have he : S-(n+L)+(L+extra L)=r+(t-n) := by
    have := count_le x
    have := count_le w
    omega
  have hu : (1-slope)^(S-(n+L))*(1-slope)^(L+extra L) =
      (1-slope)^r * (1-slope)^(t-n) := by rw [← pow_add,← pow_add,he]
  rw [wt,wt,hx,hw,pow_add,ratio]
  field_simp
  linear_combination slope^n*slope^L*hu

lemma packed_cost (v : Bits e) (q : ℕ) (hr : t+r=S+extra L) (n : ℕ) (u : ℝ) :
    prob slope (packed n L t q u v (S := S)) ≤
    ratio L*(1-slope)^r * prob slope (actual n u (S := t)) := by
  apply transport _ _ (fun x w => count w = n ∧ linked n L q v x w) _
    (mul_nonneg (ratio_pos _).le (pow_nonneg slope_bias.compl.1.le _))
  · rintro x ⟨w,h,hx⟩
    exact ⟨w,h,h.1,hx⟩
  · exact fun _ _ _ _ _ h h' => link_inj h.1 h.2 h'.2
  exact fun _ _ _ _ h => (weight h.2.1 h.1 hr).le

lemma all_words (d : ℕ) : ((univ : Finset (Bits d)).card:ℝ) = 2^d := by
  simp [Bits]

def codeC (K : ℝ) (L : ℕ) := (codes K L:ℝ) * ratio L

lemma codeC_pos (K : ℝ) (L : ℕ) : 0 < codeC K L :=
  mul_pos (by unfold codes; positivity) (ratio_pos _)

lemma bundle_cost (hr : t+r=S+extra L) (n : ℕ) (u K : ℝ) :
    prob slope (bundle n L t r K u (S := S)) ≤
    codeC K L*(r+1)*decay^r * prob slope (actual n u (S := t)) := by
  let p := prob slope (actual n u (S := t))
  let P (q e : ℕ) (x : Bits S) := ∃ v ∈ (univ : Finset (Bits e)), packed n L t q u v x
  have hv (q e : ℕ) (he : e ∈ range (r+1)) :
      prob slope (P q e) ≤ (2:ℝ)^r * (ratio L*(1-slope)^r*p) := by
    apply (union_price univ (packed n L t q u (e := e) (S := S))
      fun v _ => packed_cost v q hr n u).trans
    rw [all_words]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp he)))
      (mul_nonneg (mul_nonneg (ratio_pos _).le (pow_nonneg slope_bias.compl.1.le _))
        (prob_nonneg slope_bias _))
  let Q (q : ℕ) (x : Bits S) := ∃ e ∈ range (r+1), P q e x
  apply (union_price (range (codes K L)) Q
    fun q _ => union_price (range (r+1)) (P q) (hv q)).trans
  rw [card_range,card_range,Nat.cast_add,Nat.cast_one,decay,mul_pow]
  exact le_of_eq (by unfold p codeC; ring)

lemma represented_cost (hr : r ≤ S+extra L) (n : ℕ) (K : ℝ) :
    prob slope (represented n L r K (margin L r) (S := S)) ≤
    codeC K L*(r+1)*decay^r * prob slope (actual n (margin L r) (S := S+extra L-r)) :=
  bundle_cost (Nat.sub_add_cancel hr) _ _ _

end Band

end
end Collatz.B2
