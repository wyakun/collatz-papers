module

public import Records.FairSurvival

/-! Lifetime in odd steps. Only k minus one free bits are needed. No restriction on the duration or threshold at the later record is made. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {P : Finset ℕ} {n m k j X : ℕ} {R z δ t H : ℝ}

def remain (P : Finset ℕ) (n k : ℕ) :=
  P.filter (fun X => retained (n+k) 0 X)

def lifeRate (δ : ℝ) := min (δ*(gamma/2)) (gamma/2)
def lifeC (R : ℝ) := 2*R+2*exp (33*gamma)*(2^40+2)

lemma lifeRate_pos (hδ : 0 < δ) : 0 < lifeRate δ := by
  have := gamma_pos
  unfold lifeRate; positivity

lemma lifeC_pos (hR : 0 < R) : 0 < lifeC R := by unfold lifeC; positivity

lemma beyond (P : Finset ℕ) (n : ℕ) (hk : 0 < k) (hj : k ≤ j) (ht : 0 ≤ t) :
    P.filter (retained (n+j) t) ⊆ remain P n k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  intro X hx
  obtain ⟨hp,hr⟩ := mem_filter.mp hx
  rw [← Nat.add_assoc] at hr
  exact mem_filter.mpr ⟨hp,retained_mono (retained_prefix (by omega) hr) ht⟩

lemma with_cut (h : Law P n m z R δ) (hk : 0 < k) (hm : k-1 ≤ m) (hH : 1 ≤ H) :
    ((remain P n k).card:ℝ) ≤
      (2*R*H^(-δ)+2*exp (-gamma*(↑(k-1:ℕ)-32))*reserve (2*H))*P.card := by
  have hu : remain P n k ⊆ above P n H ∪
      P.filter (fun X => live (1/4) (2*H) (future n (k-1) X)) := by
    intro X hx
    obtain ⟨hp,hr⟩ := mem_filter.mp hx
    rw [mem_union]
    rcases lt_or_ge H (intercept n X) with hb|hb
    · exact Or.inl (mem_filter.mpr ⟨hp,hb⟩)
    exact Or.inr (mem_filter.mpr ⟨hp,live_forced hk hr hH hb⟩)
  apply le_trans (Nat.cast_le.mpr ((card_le_card hu).trans (card_union_le _ _)))
  rw [Nat.cast_add,add_mul]
  apply add_le_add (h.high hH)
  apply (h.events hm (live (1/4) (2*H))).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (fair_survival _ (by linarith)) (by norm_num)

lemma free_decay (hk : 0 < k) (δ : ℝ) :
    exp (-gamma*(↑(k-1:ℕ)-32)) * reserve (2*exp (gamma/2*k)) ≤
    exp (33*gamma)*(2^40+2)*exp (-lifeRate δ*k) := by
  have hg := gamma_pos
  have hh := one_le_exp (show 0 ≤ gamma/2*k by positivity)
  have he : reserve (2*exp (gamma/2*k)) ≤ (2^40+2)*exp (gamma/2*k) := by
    have hs : √(2*exp (gamma/2*k)) ≤ 2*exp (gamma/2*k) :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    unfold reserve
    linarith
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right (δ*(gamma/2)) (gamma/2))) (Nat.cast_nonneg k))) (by positivity))
  rw [Nat.cast_sub hk,Nat.cast_one,mul_left_comm,← exp_add,
    mul_comm (exp (33*gamma)),mul_assoc,← exp_add]
  exact le_of_eq (by ring_nf)

theorem Law.lifespan (h : Law P n m z R δ) (hk : 0 < k) (hm : k-1 ≤ m) :
    ((remain P n k).card:ℝ) ≤ lifeC R * exp (-lifeRate δ*k) * P.card := by
  have hg := gamma_pos
  have hr := h.const
  have hh := one_le_exp (show 0 ≤ gamma/2*k by positivity)
  have hd : exp (gamma/2*k)^(-δ) ≤ exp (-lifeRate δ*k) := by
    rw [← Real.exp_mul,exp_le_exp,lifeRate]
    linarith only [mul_le_mul_of_nonneg_right
      (min_le_left (δ*(gamma/2)) (gamma/2)) (Nat.cast_nonneg (α := ℝ) k)]
  apply (with_cut h hk hm hh).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold lifeC
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*R by positivity),free_decay hk δ]

end Starts

end
end Collatz.B2
