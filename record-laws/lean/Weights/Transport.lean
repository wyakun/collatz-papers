module

public import Weights.CenterUpper
public import Records.CodeCost

/-! Changing the Bernoulli bias in the finite code of the critical-band paper. The combinatorial injection is independent of the bias. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates B2.Band MeasureTheory
variable {p : ℝ}

theorem compareWeights {d l : ℕ} (hp : Bias p) (A : Bits d → Prop) (B : Bits l → Prop) (R : Bits d → Bits l → Prop)
    (q : ℝ) (hq : 0 ≤ q)
    (hex : ∀ x, A x → ∃ y, B y ∧ R x y)
    (hi : ∀ x y z, A x → A y → R x z → R y z → x = y)
    (hw : ∀ x z, A x → B z → R x z → wt p x ≤ q * wt p z) :
    prob p A ≤ q * prob p B := by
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
    _ ≤ ∑ x ∈ S, q * wt p (f x) := sum_le_sum fun x hx =>
      hw x (f x) (ha hx) (hf x (ha hx)).1 (hf x (ha hx)).2
    _ = q * ∑ z ∈ S.image f, wt p z := by rw [sum_image hinj,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => (wt_pos hp z).le)) hq


lemma flat_union {ι : Type} {n : ℕ} (hp : Bias p) (s : Finset ι) (A : ι → Bits n → Prop)
    {C : ℝ} (h : ∀ i ∈ s, prob p (A i) ≤ C) :
    prob p (fun w => ∃ i ∈ s, A i w) ≤ s.card*C := by
  apply (union_prob s hp A fun _ he => he).trans
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul])

namespace Change
variable {S n L t d e r q R : ℕ} {K y u : ℝ}
    {x : Bits S} {w : Bits t}

def ratio (p : ℝ) (L : ℕ) := p^L / (1-p)^(L+extra L)

lemma ratio_pos (hp : Bias p) (L : ℕ) : 0 < ratio p L :=
  div_pos (pow_pos hp.1 _) (pow_pos hp.compl.1 _)

lemma weight (hp : Bias p) (hx : count x=n+L) (hw : count w=n) (hr : t+r=S+extra L) :
    wt p x = ratio p L * (1-p)^r * wt p w := by
  have hq := hp.compl.1
  have he : S-(n+L)+(L+extra L)=r+(t-n) := by
    have := count_le x
    have := count_le w
    omega
  have hu : (1-p)^(S-(n+L))*(1-p)^(L+extra L) =
      (1-p)^r * (1-p)^(t-n) := by rw [← pow_add,← pow_add,he]
  rw [wt,wt,hx,hw,pow_add,ratio]
  field_simp
  linear_combination p^n*p^L*hu

lemma packed_cost (hp : Bias p) (v : Bits e) (q : ℕ) (hr : t+r=S+extra L) (n : ℕ) (u : ℝ) :
    prob p (packed n L t q u v (S := S)) ≤
    ratio p L*(1-p)^r * prob p (actual n u (S := t)) := by
  apply compareWeights hp _ _ (fun x w => count w = n ∧ linked n L q v x w) _
    (mul_nonneg (ratio_pos hp _).le (pow_nonneg hp.compl.1.le _))
  · rintro x ⟨w,h,hx⟩
    exact ⟨w,h,h.1,hx⟩
  · exact fun _ _ _ _ _ h h' => link_inj h.1 h.2 h'.2
  exact fun _ _ _ _ h => (weight hp h.2.1 h.1 hr).le

def codeC (p : ℝ) (K : ℝ) (L : ℕ) := (codes K L:ℝ) * ratio p L

lemma codeC_pos (hp : Bias p) (K : ℝ) (L : ℕ) : 0 < codeC p K L :=
  mul_pos (by unfold codes; positivity) (ratio_pos hp _)

lemma bundle_cost (hp : Bias p) (hr : t+r=S+extra L) (n : ℕ) (u K : ℝ) :
    prob p (bundle n L t r K u (S := S)) ≤
    codeC p K L*(r+1)*(2*(1-p))^r * prob p (actual n u (S := t)) := by
  let mass := prob p (actual n u (S := t))
  let P (q e : ℕ) (x : Bits S) := ∃ v ∈ (univ : Finset (Bits e)), packed n L t q u v x
  have hv (q e : ℕ) (he : e ∈ range (r+1)) :
      prob p (P q e) ≤ (2:ℝ)^r * (ratio p L*(1-p)^r*mass) := by
    apply (flat_union hp univ (packed n L t q u (e := e) (S := S))
      fun v _ => packed_cost hp v q hr n u).trans
    rw [all_words]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp he)))
      (mul_nonneg (mul_nonneg (ratio_pos hp _).le (pow_nonneg hp.compl.1.le _))
        (prob_nonneg hp _))
  let Q (q : ℕ) (x : Bits S) := ∃ e ∈ range (r+1), P q e x
  apply (flat_union hp (range (codes K L)) Q
    fun q _ => flat_union hp (range (r+1)) (P q) (hv q)).trans
  rw [card_range,card_range,Nat.cast_add,Nat.cast_one,mul_pow]
  exact le_of_eq (by unfold mass codeC; ring)

lemma represented_cost (hp : Bias p) (hr : r ≤ S+extra L) (n : ℕ) (K : ℝ) :
    prob p (represented n L r K (margin L r) (S := S)) ≤
    codeC p K L*(r+1)*(2*(1-p))^r * prob p (actual n (margin L r) (S := S+extra L-r)) :=
  bundle_cost hp (Nat.sub_add_cancel hr) _ _ _


end Change

end
end Collatz.Weights
