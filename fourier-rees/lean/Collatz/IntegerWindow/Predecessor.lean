module

public import Collatz.IntegerWindow.Main
public import Collatz.IntegerWindow.Words

/-!
# Arbitrary initial parity via a single odd predecessor

Split the starting class into three classes modulo one higher power of
three. On each class add a fixed positive multiple of 2^S. This preserves
all S input bits and places the shifted integer in the image of the odd
branch. The change of variables in the resulting count is exact.
-/

@[expose] public section

namespace Collatz.IntegerWindow

open Function Finset Rees Classical

noncomputable section

variable {s S j h p x z r a b : ℕ} {X L : ℝ}

def unrestricted (s S h p a b : ℕ) (X L : ℝ) : Finset ℕ :=
  (range (⌊X+L⌋₊+1)).filter fun x =>
    X ≤ x ∧ (x:ℝ) < X+L ∧ oddCount x S = s ∧
    x ≡ a [MOD M h] ∧ T^[S] x ≡ b [MOD N p]

lemma mem_unrestricted :
    x ∈ unrestricted s S h p a b X L ↔ X ≤ x ∧ (x:ℝ) < X+L ∧
      oddCount x S = s ∧ x ≡ a [MOD M h] ∧ T^[S] x ≡ b [MOD N p] := by
  rw [unrestricted,mem_filter,mem_range,and_iff_right_of_imp]
  intro hx
  exact Nat.lt_succ_of_le (Nat.le_floor hx.2.1.le)

lemma next_class (hj : j < 3) (x h a : ℕ) :
    x ≡ a%M h + M h*j [MOD M (h+1)] ↔ x ≡ a [MOD M h] ∧ x/M h % 3 = j := by
  have ha := Nat.mod_lt a (M_pos h)
  rw [M_succ,block_mod ha]
  constructor
  · rintro ⟨k,hx,hk⟩
    have hu : x%M h = a%M h := by rw [hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    have he : x/M h = k := by
      have ht := Nat.mod_add_div x (M h)
      rw [hu] at ht
      exact Nat.eq_of_mul_eq_mul_left (M_pos _) (Nat.add_left_cancel (ht.trans hx))
    exact ⟨hu,by rw [he]; exact Eq.trans hk (Nat.mod_eq_of_lt hj)⟩
  rintro ⟨hx,hk⟩
  change x%M h = a%M h at hx
  exact ⟨x/M h,by rw [← hx,Nat.mod_add_div],hk.trans (Nat.mod_eq_of_lt hj).symm⟩

theorem split_class (s S h p a b : ℕ) (X L : ℝ) :
    (unrestricted s S h p a b X L).card =
      ∑ j ∈ range 3, (unrestricted s S (h+1) p (a%M h + M h*j) b X L).card := by
  rw [card_eq_sum_card_fiberwise (t := range 3) (f := fun x : ℕ => x/M h % 3)
    (s := unrestricted s S h p a b X L) (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide)))]
  apply sum_congr rfl
  intro j hj
  congr 1
  ext x
  rw [mem_filter,mem_unrestricted,mem_unrestricted,next_class (mem_range.mp hj)]
  tauto

lemma odd_preimage (ha : a ≡ 2 [MOD 3]) : ∃ r : ℕ, r%2 = 1 ∧ T r = a := by
  obtain ⟨k,hk⟩ := (congr_lifts (by decide : 2 < 3) a).mp ha
  exact ⟨2*k+1,by omega,by rw [T_odd,hk]; omega⟩

lemma translate_to_odd (a S : ℕ) :
    ∃ j : ℕ, 0 < j ∧ a + N S*j ≡ 2 [MOD 3] := by
  refine ⟨w 1 S * (2*a+2) + 3,by omega,?_⟩
  have hw : N S * w 1 S ≡ 1 [MOD 3] := w_mod 1 S
  rw [mul_add (N S) _ 3,← mul_assoc]
  apply Nat.ModEq.trans (((hw.mul_right (2*a+2)).add_right (N S*3)).add_left a)
  simp only [one_mul,Nat.ModEq]
  omega

lemma odd_image_class (hz : z%2 = 1) (hr : r%2 = 1) (h : ℕ) :
    T z ≡ T r [MOD M (h+1)] ↔ z ≡ r [MOD M h] := by
  have co : Nat.Coprime (M (h+1)) 2 := (coprime 1 (h+1)).symm
  have he : T z ≡ T r [MOD M (h+1)] ↔ 2*T z ≡ 2*T r [MOD M (h+1)] :=
    ⟨fun e => e.mul_left 2,Nat.ModEq.cancel_left_of_coprime co⟩
  rw [he,double_T_odd hz,double_T_odd hr,M_succ,mul_comm (M h)]
  exact ⟨fun e => (Nat.ModEq.mul_left_cancel_iff' (by decide : 3 ≠ 0)).mp
    (e.add_right_cancel' _),fun e =>
      ((Nat.ModEq.mul_left_cancel_iff' (by decide : 3 ≠ 0)).mpr e).add_right _⟩

def before (S j : ℕ) (X : ℝ) := (2*(X+(N S*j:ℕ))-1)/3

lemma before_nonnegative (hx : 0 ≤ X) (hj : 0 < j) (S : ℕ) :
    0 ≤ before S j X := by
  have hp : (1:ℝ) ≤ ((N S*j:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (N_pos S) hj
  unfold before
  linarith

lemma earlier (hx : 0 ≤ X) (hz : z%2 = 1) (hy : before S j X ≤ z) :
    N S*j ≤ T z := by
  have he : (2:ℝ)*T z = 3*(z:ℝ)+1 := by exact_mod_cast double_T_odd hz
  unfold before at hy
  have : ((N S*j:ℕ):ℝ) ≤ T z := by linarith
  exact_mod_cast this

lemma forward_odd_count (hz : z%2 = 1) (he : T z = x + N S*j) :
    oddCount z (S+1) = 1 + oddCount x S := by
  have he' : bits (x+N S*j) S = bits x S := (bits_iff _ _ _).mpr (by
    change x+2^S*j ≡ x [MOD 2^S]
    simp [Nat.ModEq])
  have ho : oddCount z 1 = 1 := by simpa [oddCount] using hz
  rw [Nat.add_comm S,oddCount_add,ho,iterate_one,he,
    ← ones_bits (t := S) _ le_rfl,he',ones_bits _ le_rfl]

theorem predecessor_iff (hz : z%2 = 1) (hr : r%2 = 1)
    (he : T z = x + N S*j) (ha : T r = a + N S*j)
    (s h p b : ℕ) (X L : ℝ) :
    z ∈ starts (s+1) (S+1) h p r (b+M s*j) (before S j X) (2*L/3) ↔
      x ∈ unrestricted s S (h+1) p a b X L := by
  have hl : (2:ℝ) * ((x:ℝ)+((N S*j:ℕ):ℝ)) = 3 * (z:ℝ) + 1 := by
    exact_mod_cast (show 2 * (x+N S*j) = 3*z+1 by rw [← he,double_T_odd hz])
  have hc : z ≡ r [MOD M h] ↔ x ≡ a [MOD M (h+1)] := by
    rw [← odd_image_class hz hr,he,ha]
    exact ⟨fun e => e.add_right_cancel' _,fun e => e.add_right _⟩
  rw [mem_starts,mem_unrestricted,forward_odd_count hz he,hc,iterate_succ_apply,he,along]
  unfold before
  constructor
  · rintro ⟨h₁,h₂,_,hs,hm,hb⟩
    have ho : oddCount x S = s := by omega
    rw [ho] at hb
    exact ⟨by linarith,by linarith,ho,hm,hb.add_right_cancel' _⟩
  rintro ⟨h₁,h₂,ho,hm,hb⟩
  rw [ho]
  exact ⟨by linarith,by linarith,hz,by omega,hm,hb.add_right _⟩

/-- Each refined starting class contributes one ordinary odd-start count.
The prescribed length scales by 2/3. Its left endpoint stays nonnegative. -/
theorem predecessor_count (s S h p a b : ℕ) (X L : ℝ) (hx : 0 ≤ X) :
    ∃ (r b' : ℕ) (Y : ℝ), 0 ≤ Y ∧
      (unrestricted s S (h+1) p a b X L).card =
      (starts (s+1) (S+1) h p r b' Y (2*L/3)).card := by
  obtain ⟨j,hj,hs⟩ := translate_to_odd a S
  obtain ⟨r,hr,ha⟩ := odd_preimage hs
  refine ⟨r,b+M s*j,before S j X,before_nonnegative hx hj S,?_⟩
  symm
  apply card_bij (fun z _ => T z - N S*j)
  · intro z hz
    obtain ⟨hy,_,ho,_⟩ := mem_starts.mp hz
    have he := (Nat.sub_add_cancel (earlier hx ho hy)).symm
    exact (predecessor_iff ho hr he ha s h p b X L).mp hz
  · intro z hz w hw he
    obtain ⟨hy,_,ho,_⟩ := mem_starts.mp hz
    obtain ⟨hy',_,ho',_⟩ := mem_starts.mp hw
    have h₁ := earlier hx ho hy
    have h₂ := earlier hx ho' hy'
    have h₃ := double_T_odd ho
    have h₄ := double_T_odd ho'
    change T z - N S*j = T w - N S*j at he
    omega
  intro x hmem
  have ht := (mem_unrestricted.mp hmem).2.2.2.1
  have h3 : x + N S*j ≡ 2 [MOD 3] :=
    ((ht.of_dvd (by rw [M_succ]; exact dvd_mul_left _ _ : 3 ∣ M (h+1))).add_right _).trans hs
  obtain ⟨z,hz,he⟩ := odd_preimage h3
  exact ⟨z,(predecessor_iff hz hr he ha s h p b X L).mpr hmem,by
    rw [he,Nat.add_sub_cancel]⟩

end

end Collatz.IntegerWindow
