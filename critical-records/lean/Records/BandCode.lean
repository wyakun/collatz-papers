module

public import Records.Election

/-! An endpoint residue and a bounded quotient recover a clean bridge from the elected prefix and its continuation. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {S n L t d e r q X Z : ℕ} {K y u : ℝ}
    {x : Bits S} {w : Bits t} {v : Bits e}

def codes (K : ℝ) (L : ℕ) := ⌊K*3^L⌋₊+1

lemma code_bound (h : clean K y L x) (hn : count x = n+L) :
    num x / 3^n < codes K L := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have ht := h.cost
  rw [flow_num,gain,hn,pow_add,div_mul_eq_mul_div,div_le_div_iff_of_pos_right
    (by positivity)] at ht
  have hu : K*3^L < codes K L := by
    simpa only [codes,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (K*3^L)
  have hm := mul_lt_mul_of_pos_right hu (by positivity : (0:ℝ)<3^n)
  exact_mod_cast (show (num x:ℝ) < codes K L * (3:ℝ)^n by linarith only [ht,hm])

lemma num_mod (hn : n ≤ count (bits X d)) :
    2^d*T^[d] X ≡ num (bits X d) [MOD 3^n] := by
  rw [affine,← count_bits]
  have h : 3^count (bits X d)*X ≡ 0 [MOD 3^n] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 3 hn) _)
  rw [num_bits]
  simpa only [zero_add] using h.add_right (offset X d)

def linked (n L q : ℕ) (v : Bits e) (x : Bits S) (w : Bits t) :=
  count x = n+L ∧ num x / 3^n = q ∧
  ∃ X Z, bits X S=x ∧ bits Z (t+e)=Fin.append w v ∧ T^[t+e] Z=T^[S] X

lemma link_congr (hw : count w=n) (h : linked n L q v x w) :
    2^(t+e)*num x ≡ 2^S*num (Fin.append w v) [MOD 3^n] := by
  obtain ⟨hc,_,X,Z,rfl,hz,he⟩ := h
  have h₁ := num_mod (show n ≤ count (bits X S) by omega)
  have h₂ := num_mod (show n ≤ count (bits Z (t+e)) by rw [hz,count_append,hw]; omega)
  rw [he,hz] at h₂
  apply (h₁.symm.mul_left (2^(t+e))).trans
  rw [mul_left_comm]
  exact h₂.mul_left (2^S)

lemma link_inj {x' : Bits S} (hw : count w=n)
    (h : linked n L q v x w) (h' : linked n L q v x' w) : x=x' := by
  have hp : Nat.Coprime (3^n) (2^(t+e)) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have hm := Nat.ModEq.cancel_left_of_coprime hp ((link_congr hw h).trans (link_congr hw h').symm)
  apply num_injective (h.1.trans h'.1.symm)
  have h₁ := Nat.mod_add_div (num x) (3^n)
  have h₂ := Nat.mod_add_div (num x') (3^n)
  rw [h.2.1,show num x % 3^n = num x' % 3^n from hm] at h₁
  rw [h'.2.1] at h₂
  exact h₁.symm.trans h₂

def packed (n L t q : ℕ) (u : ℝ) (v : Bits e) (x : Bits S) :=
  ∃ w : Bits t, actual n u w ∧ linked n L q v x w

def bundle (n L t r : ℕ) (K u : ℝ) (x : Bits S) :=
  ∃ q ∈ range (codes K L), ∃ e ∈ range (r+1), ∃ v ∈ (univ : Finset (Bits e)), packed n L t q u v x

def represented (n L r : ℕ) (K u : ℝ) (x : Bits S) :=
  bundle n L (S+extra L-r) r K u x

lemma clean_read (h : clean K y L x) (he : y = n-S*slope) (hn : 0 < n) :
    count x=n ∧ ∃ X, reads x X := by
  subst y
  have hw := (nonnegative_iff n x).mpr h.1
  refine ⟨hw.1,?_⟩
  cases S with
  | zero => have := count_le x; have := hw.1; omega
  | succ S => exact reads_exists (Nat.succ_pos S) (nonnegative_starts_odd _ hw)

theorem clean_code (h : clean K y L x) (hn : 0 < n) (hl : 0 < L)
    (he : y = ((n+L:ℕ):ℝ)-S*slope) (hc : (3/2:ℝ)^L ≤ gain x/6) :
    ∃ r ∈ range (S+extra L+1), represented n L r K (margin L r) x := by
  obtain ⟨ha,X,hx⟩ := clean_read h he (by omega)
  obtain ⟨i,hi,hi',hj⟩ := jump_at_end h hx ha hc hl
  obtain ⟨Z,f,b,hp,hw,hs⟩ := elect hx.2.end_odd (step_pos hl (gain_pos _)) hj
  obtain ⟨d,hd,hd',hf,_⟩ := hp.encode
  rw [count_bits] at hd'
  have ht' := gain_upper (Nat.succ_le_of_lt hi')
    (show gain x=3^(n+L)/(2:ℝ)^S by rw [gain,ha]) hf
  have hu := duration_bound hl hp.gain_pos ht' hs
  obtain ⟨t,ht,hw'⟩ := take_prefix hn (show n < i+1 by omega) hp hw hd'
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le ht
  let r := S+extra L-t
  have hr : S+extra L-r=t := by unfold r; omega
  have h₁ := margin_bound hl hp.gain_pos (gain_pos x) ht' (r := r) (by unfold r; omega)
  refine ⟨r,mem_range.mpr (by unfold r; omega),?_⟩
  rw [represented,hr]
  exact ⟨_,mem_range.mpr (code_bound h ha),e,mem_range.mpr (by unfold r; omega),
    bits (T^[t] Z) e,mem_univ _,bits Z t,shrink_actual hw' h₁,
    ha,rfl,X,Z,hx.1,append_bits Z t e,hd⟩

end Band

end
end Collatz.B2
