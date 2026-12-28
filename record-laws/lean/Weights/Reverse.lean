module

public import Weights.Exact
public import Weights.Wire

/-! The reverse traversal enumerates precisely the same predecessor
candidates as the direct comparison. The smaller scale gives the same
strict cutoff, including ties. -/

@[expose] public section

namespace Collatz.Weights
namespace Grid

open Finset B2 Function

noncomputable section

variable {n a x y : ℕ}

def halve (n y : ℕ) := (y + 3^(n+1)*(y%2))/2

lemma halve_spec (n y : ℕ) : 2*halve n y ≡ y [MOD 3^(n+1)] := by
  have ho : (y+3^(n+1)*(y%2))%2 = 0 := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    norm_num
    omega
  rw [halve,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ho),add_comm y]
  exact Nat.ModEq.modulus_mul_add

lemma halve_lt (hy : y < 3^(n+1)) : halve n y < 3^(n+1) := by
  have ht := Nat.mul_le_mul_left (3^(n+1)) (show y%2 ≤ 1 by omega)
  unfold halve
  omega

lemma halve_iter_lt (a : ℕ) (hy : y < 3^(n+1)) : (halve n)^[a] y < 3^(n+1) := by
  induction a with
  | zero => exact hy
  | succ a ih => rw [iterate_succ_apply']; exact halve_lt ih

lemma halve_iter_spec (n a y : ℕ) : 2^a*(halve n)^[a] y ≡ y [MOD 3^(n+1)] := by
  induction a with
  | zero => rw [iterate_zero_apply,pow_zero,one_mul]
  | succ a ih =>
    rw [iterate_succ_apply',pow_succ 2,mul_assoc]
    exact ((halve_spec _ _).mul_left _).trans ih

theorem reverse_iff (a : ℕ) (hx : x < 3^n) (hy : y < 3^(n+1)) :
    (halve n)^[a] (3*x+1) = y ↔ 2^a*y%3 = 1 ∧ prev y a % 3^n = x := by
  have ht : 3*x+1 < 3^(n+1) := by rw [pow_succ]; omega
  have hp := halve_iter_spec n a (3*x+1)
  constructor
  · intro h
    rw [h] at hp
    have hg : 2^a*y%3 = 1 := by
      have he := hp.of_dvd (show 3 ∣ 3^(n+1) by rw [pow_succ]; exact dvd_mul_left _ _)
      simpa [Nat.ModEq] using he
    have hm : 2^a*y = 3*prev y a+1 := by unfold prev; omega
    rw [hm,pow_succ'] at hp
    have hc := (Nat.ModEq.mul_left_cancel_iff' (by decide : 3 ≠ 0)).mp
      (hp.add_right_cancel' 1)
    exact ⟨hg,Eq.trans hc (Nat.mod_eq_of_lt hx)⟩
  rintro ⟨hg,he⟩
  have hm : 2^a*y = 3*prev y a+1 := by unfold prev; omega
  have hprev : x ≡ prev y a [MOD 3^n] := by rw [← he]; exact Nat.mod_mod _ _
  have hc : 3*x+1 ≡ 2^a*y [MOD 3^(n+1)] := by
    rw [hm,pow_succ']
    exact ((Nat.ModEq.mul_left_cancel_iff' (by decide : 3 ≠ 0)).mpr hprev).add_right 1
  have hcp : Nat.Coprime (3^(n+1)) (2^a) := Nat.Coprime.pow _ _ (by decide)
  exact (Nat.ModEq.cancel_left_of_coprime hcp (hp.trans hc)).eq_of_lt_of_lt
    (halve_iter_lt _ ht) hy

def reverseTable (m : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,y => (range (n+3)).sup fun k =>
    (range (3^n)).sup fun x =>
      if (halve n)^[k+1] (3*x+1) = y then (2^m + 3*reverseTable m n x) / 2^(k+1)
      else 0

theorem reverse_eq (m : ℕ) (hy : y < 3^n) :
    reverseTable m n y = floorTable m n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [floorTable, reverseTable]
    apply sup_congr rfl
    intro k hk
    dsimp only
    have hz : prev y (k+1)%3^n < 3^n := Nat.mod_lt _ (by positivity)
    have hx (x : ℕ) (h : x ∈ range (3^n)) := reverse_iff (k+1) (mem_range.mp h) hy
    apply le_antisymm
    · apply Finset.sup_le
      intro x h
      split
      · rename_i he
        obtain ⟨hs,rfl⟩ := (hx _ h).mp he
        rw [ite_eq_left hs,ih hz]
        exact le_rfl
      exact Nat.zero_le _
    split
    · rename_i he
      apply le_trans _ (le_sup (mem_range.mpr hz))
      rw [ite_eq_left ((reverse_iff _ hz hy).mpr ⟨he,rfl⟩),ih hz]
      exact le_rfl
    exact Nat.zero_le _

theorem reverse_keep (i : ℕ) (hy : y < 3^13) (ha : a ≤ 10) :
    keep i y a ↔ reverseTable 42 13 y < wall i * (2^42/divAt a) := by
  have hd : divAt a ∣ 2^42 := by
    change 2^9*2^a ∣ 2^42
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  have hp : 0 < divAt a := by unfold divAt; positivity
  have h (z : ℕ) : z < wall i * (2^42/divAt a) ↔ z * divAt a < wall i * 2^42 := by
    rw [← Nat.mul_lt_mul_right hp,mul_assoc (wall i),Nat.div_mul_cancel hd]
  rw [h,keep_iff _ _ ha,reverse_eq 42 hy,replay_exact le_rfl]
  rw [show cutoff = 4 * 2^42 by decide,mul_assoc,← mul_assoc (wall i),mul_comm (wall i) 4,
    mul_assoc 4 (wall i)]
  exact Nat.mul_lt_mul_left (by decide : 0 < 4)

lemma half_eq_halve (hy : y < modulus) (a : ℕ) : half^[a] y = (halve 12)^[a] y := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    have hh := halve_lt (n := 12) (halve_iter_lt a hy)
    rw [half,mul_comm _ modulus]
    exact Nat.mod_eq_of_lt hh

def triple (a y : ℕ) := (2^a*y-1)%modulus

lemma target_iter (hx : x < mod12) (k : ℕ) :
    target x k = (halve 12)^[k+1] (3*x+1) := by
  have hl : 3*x+1 < modulus := by
    change 3*x+1 < 1594323
    change x < 531441 at hx
    omega
  rw [← half_eq_halve hl,iterate_succ_apply]
  rfl

theorem reverse_edge (hx : x < mod12) (hy : y < modulus) (hp : 0 < y) (k : ℕ) :
    target x k = y ↔ triple (k+1) y = 3*x := by
  rw [target_iter hx,reverse_iff _ hx hy]
  have hr : triple (k+1) y / 3 = prev y (k+1) % mod12 := by
    rw [triple,show modulus = 3*mod12 by decide,Nat.mod_mul_right_div_self]
    rfl
  have hq : triple (k+1) y %3 = (2^(k+1)*y-1)%3 :=
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ modulus)
  have hs : 0 < 2^(k+1)*y := by positivity
  change 2^(k+1)*y%3 = 1 ∧ prev y (k+1)%mod12 = x ↔ _
  omega

theorem reverse_unit (x : ℕ) (h : x < modulus) :
    x%3 = 0 ∧ x%9 ≠ 0 ↔ ∃ r, unit r ∧ x = 3*r := by
  change x < 1594323 at h
  constructor
  · intro h₁
    exact ⟨x/3,⟨show x/3 < 531441 by omega,by omega⟩,by omega⟩
  rintro ⟨r,⟨_,hr⟩,rfl⟩
  omega

end
end Grid
end Collatz.Weights
