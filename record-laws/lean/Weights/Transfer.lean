module

public import Weights.Realized
public import Weights.Survival

/-! Removing the first 30 bits. Constants are uniform in the advantage cut, the endpoint, and the requested depth. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)
variable {m n S k : ℕ} {a b c y ε C : ℝ}

lemma union_prob {ι : Type} (s : Finset ι) {q : ℝ} (hq : Bias q)
    {R : Bits S → Prop} (F : ι → Bits S → Prop) (h : ∀ w, R w → ∃ i ∈ s, F i w) :
    prob q R ≤ ∑ i ∈ s, prob q (F i) := by
  simp only [prob,← E_sum]
  apply E_mono hq
  intro w
  have hn (i : ι) (_ : i ∈ s) : (0:ℝ) ≤ if F i w then 1 else 0 := by split <;> norm_num
  split
  · rename_i hw
    obtain ⟨i,hi,he⟩ := h w hw
    simpa only [ite_eq_left he] using single_le_sum hn hi
  exact sum_nonneg hn

lemma level_min {i : ℕ} (w : Bits m) (hi : i ≤ m) : -(m:ℝ) ≤ level w i := by
  have hu : (i:ℝ) ≤ m := by exact_mod_cast hi
  simp only [level,height,one_mul]
  linarith only [hu,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) i) slope_bias.2.le,
    Nat.cast_nonneg (α := ℝ) (ones w i)]

def plunged (n : ℕ) (c b : ℝ) (w : Bits S) := actual n c w ∧ ∃ i ≤ S, level w i ≤ -b

lemma transfer (hm : 30 ≤ m) {u : Bits m} {w : Bits S} (hn : 14 ≤ n)
    (hw : plunged n c b (Fin.append u w)) :
    ∃ r ∈ range modulus, event r (flow 0 u m) (distance n (m+S)-level u m) (b-m) w := by
  obtain ⟨r,_,hr⟩ := realized hn hw.1
  have ht : test (route r u m) (flow 0 u m) w := by
    intro i hi
    have h := hr (m+i) (by omega) (by omega)
    rwa [route_right r u w hi,flow_right u w hi] at h
  refine ⟨_,mem_range.mpr ht.start.1,ht,?_,?_⟩
  · have he := level_last (Fin.append u w)
    rw [hw.1.1,level_right u w le_rfl] at he
    unfold distance
    linarith only [he]
  obtain ⟨i,hi,hl⟩ := hw.2
  rcases le_or_gt i m with h|h
  · rw [level_left u w h] at hl
    refine ⟨0,by omega,?_⟩
    have he := level_min u h
    simp only [level, height, ones_zero, Nat.cast_zero,one_mul,zero_mul,sub_zero] at he ⊢
    simp only [level,height,one_mul] at hl
    linarith
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [level_right u w (by omega)] at hl
  have he := level_min u le_rfl
  exact ⟨j,by omega,by linarith⟩

def meanStart (m : ℕ) := 1+E slope fun u : Bits m => flow 0 u m

lemma meanStart_pos (m : ℕ) : 0 < meanStart m :=
  add_pos_of_pos_of_nonneg one_pos (mean_nn fun _ => flow_nn le_rfl _ _)

lemma splice (ha : 0 < a) (_he : 0 < ε) (u : Bits m) (y b : ℝ) :
    factor a ε (y-level u m) (b-m) ≤ exp ((a+ε)*m) * factor a ε y b := by
  rw [factor,factor,← exp_add,exp_le_exp]
  have h := level_min u le_rfl
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

theorem Tilted.uniform (g : Tilted a) (hm' : 30 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ n S : ℕ, 14 ≤ n → m ≤ S → ∀ c b : ℝ,
      prob slope (plunged n c b (S := S)) ≤ C * factor a g.ε (distance n S) b * decay S := by
  obtain ⟨C,hC,h⟩ := g.endpoint
  have hm : (0:ℝ)<modulus := by exact_mod_cast (by decide : 0 < modulus)
  have hp : 0 < meanStart m := meanStart_pos m
  have ht := rt_pos m
  refine ⟨modulus*C*exp ((a+g.ε)*m)*meanStart m*rt m^3,by positivity,?_⟩
  intro n S hn hS c b
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hS
  let D := (modulus:ℝ)*C*exp ((a+g.ε)*m)*factor a g.ε (distance n (m+s)) b*decay s
  have hf := factor_pos a g.ε (distance n (m+s)) b
  have hd := decay_pos s
  have hD : 0 ≤ D := by unfold D; positivity
  apply le_trans (b := D*meanStart m)
  · rw [prob,E_append,meanStart,mul_add,← E_mul]
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hD zero_le_one))
    apply E_mono slope_bias
    intro u
    have hx := flow_nn (h := 0) le_rfl u m
    apply (union_prob (range modulus) slope_bias (fun r =>
      event r (flow 0 u m) (distance n (m+s)-level u m) (b-m) (n := s))
      (fun w hw => transfer hm' hn hw)).trans
    apply (sum_le_sum fun r _ => h s r _ _ _ hx).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    have hv := splice g.ha g.he u (distance n (m+s)) b
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (mul_nonneg hC.le hx)) hd.le) hm.le).trans
    exact le_of_eq (by unfold D; ring)
  have hr := shift_back s m
  rw [Nat.add_comm s m] at hr
  unfold D
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) hp.le).trans
  exact le_of_eq (by ring)

theorem sharp_endpoint (cert : Grid.Certificate) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a ≤ P → ∃ C : ℝ, 0 < C ∧
      ∀ n S : ℕ, 14 ≤ n → 30 ≤ S → ∀ c b : ℝ,
      prob slope (plunged n c b (S := S)) ≤ C * factor a ε (distance n S) b * decay S := by
  obtain ⟨g⟩ := renewal_exists cert
  obtain ⟨ε,he,ht⟩ := g.tilted
  refine ⟨ε,he,?_⟩
  intro a ha haP
  obtain ⟨f,rfl⟩ := ht a ha haP
  exact f.uniform (m := 30) le_rfl

end
end Collatz.Weights
