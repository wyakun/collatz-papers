module

public import CollatzRank.ParityLift
public import CollatzRank.Stability

/-! Two periodic choices of blocks 01 and 10. A linear combination
continues to follow the weighted alphabet up to the first overlap. -/

@[expose] public section
namespace CollatzRank.Blocks
open Polynomial
noncomputable section

def pulse (p j : ℕ) : ℚ := if p ∣ j+1 then 1 else 0

def count (p j : ℕ) := pulse p j + pulse (p+1) j

def channel (p : ℕ) (c : ℚ) (i : ℕ) : ℚ :=
  3^(i/2) * (if i%2 = 0 then pulse p (i/2) else 3*(c-pulse p (i/2)))

def model (p : ℕ) := channel p 1 + channel (p+1) 0

def blocks (p : ℕ) := p*(p+1)-1

theorem model_pair (p j : ℕ) :
    model p (2*j) = 3^j * count p j ∧
    model p (2*j+1) = 3^(j+1) * (1-count p j) := by
  simp only [model,Pi.add_apply,channel,count,show 2*j/2=j by omega,
    show (2*j+1)/2=j by omega,show 2*j%2=0 by omega,
    show (2*j+1)%2 ≠ 0 by omega,ite_true,ite_false,pow_succ]
  constructor <;> ring

theorem channel_killed (p : ℕ) (c : ℚ) :
    act (X^(2*p)-C (3^p)) (channel p c) = 0 := by
  have hw : ∀ j, pulse p (p+j) = pulse p j := by
    intro j
    rw [pulse,pulse,Nat.add_assoc]
    simp
  funext i
  have he := act_period 0 (2*p) ((3:ℚ)^p) (channel p c) i
  rw [pow_zero,one_mul,zero_add,zero_add] at he
  rw [he,Pi.zero_apply,sub_eq_zero,channel,channel,
    show (2*p+i)/2 = p+i/2 by omega,show (2*p+i)%2 = i%2 by omega,hw,pow_add,mul_assoc]

theorem count_initial {p j : ℕ} (hj : j < blocks p) : count p j = 0 ∨ count p j = 1 := by
  have ht : ¬ (p ∣ j+1 ∧ p+1 ∣ j+1) := by
    rintro ⟨h₁,h₂⟩
    have hc : p.Coprime (p+1) := Nat.coprime_self_add_right.mpr (by simp)
    have h := Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h₁ h₂)
    unfold blocks at hj
    omega
  unfold count pulse
  split_ifs <;> first | tauto | norm_num

theorem count_last {p : ℕ} (hp : 0 < p) : count p (blocks p) = 2 := by
  have h : blocks p+1 = p*(p+1) := Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos _))
  rw [count,pulse,pulse,h,ite_eq_left (dvd_mul_right _ _),ite_eq_left (dvd_mul_left _ _)]
  norm_num

def chooseOdd (p i : ℕ) : Prop :=
  if i%2 = 0 then count p (i/2) = 1 else count p (i/2) = 0

theorem realize_model (p : ℕ) :
    ∃ x : ℤ, 0 < x ∧ ∀ i < 2*blocks p, (table x true i:ℚ) = model p i := by
  obtain ⟨x,hx,h⟩ := realize_parities (chooseOdd p) (2*blocks p)
  have bits (j : ℕ) (hj : j < blocks p) :
      (orbit x (2*j) % 2 ≠ 0 ↔ count p j = 1) ∧
      (orbit x (2*j+1) % 2 ≠ 0 ↔ count p j = 0) := by
    rw [h _ (by omega : 2*j < 2*blocks p),h _ (by omega : 2*j+1 < 2*blocks p)]
    simp only [chooseOdd,show 2*j/2=j by omega,show (2*j+1)/2=j by omega,
      show 2*j%2=0 by omega,show (2*j+1)%2 ≠ 0 by omega,ite_true,ite_false,and_self]
  have pair (j : ℕ) (hj : j < blocks p) (hs : scale3 x (2*j) = 3^j) :
      scale3 x (2*(j+1)) = 3^(j+1) ∧
      (table x true (2*j):ℚ) = model p (2*j) ∧
      (table x true (2*j+1):ℚ) = model p (2*j+1) := by
    obtain ⟨h₀,h₁⟩ := bits j hj
    rw [show 2*(j+1) = 2*j+1+1 by omega,scale3_step,scale3_step,
      (model_pair p j).1,(model_pair p j).2,table,table,scale3_step,hs]
    rcases count_initial hj with he|he
    · have ha : orbit x (2*j) % 2 = 0 := by
        by_contra hn
        exact zero_ne_one (he.symm.trans (h₀.mp hn))
      have hb := h₁.mpr he
      rw [ite_eq_right hb,ite_eq_left ha,ite_eq_left ha]
      simp only [ite_true,ite_eq_right hb,ite_eq_left ha,he]
      push_cast
      simp [pow_succ,mul_comm]
    · have ha := h₀.mpr he
      have hb : orbit x (2*j+1) % 2 = 0 := by
        by_contra hn
        exact one_ne_zero (he.symm.trans (h₁.mp hn))
      simp only [ite_true,ite_eq_right ha,ite_eq_left hb,he]
      push_cast
      simp [pow_succ,mul_comm]
  have scales (j : ℕ) (hj : j ≤ blocks p) : scale3 x (2*j) = 3^j := by
    induction j with
    | zero => simp [scale3,evenCount]
    | succ j ih => exact (pair j hj (ih (by omega))).1
  refine ⟨x,hx,?_⟩
  intro i hi
  have hj : i/2 < blocks p := by omega
  have hs := (pair (i/2) hj (scales _ hj.le)).2
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with he|he
  · exact he.symm ▸ hs.1
  · exact he.symm ▸ hs.2

theorem fails_next (x : ℤ) {p : ℕ} (hp : 0 < p) :
    (table x true (2*blocks p):ℚ) ≠ model p (2*blocks p) := by
  rw [(model_pair p _).1,count_last hp,table,ite_eq_left rfl]
  split
  · exact ne_of_lt (by push_cast; positivity)
  · intro h
    have he : scale3 x (2*blocks p) = 3^blocks p * 2 := by exact_mod_cast h
    obtain ⟨k,hk⟩ : Odd (scale3 x (2*blocks p)) := (by decide : Odd (3:ℤ)).pow
    omega

end
end CollatzRank.Blocks
