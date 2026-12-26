module

public import Records.TableBound

/-! A jump in the last L entries of the exact endpoint table gives a record with controlled duration and a retained prefix. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {S n k j L X Y Z d t r : ℕ} {f g b y K H u v : ℝ} {x : Bits S}

lemma jump (n Y : ℕ) (hl : 0 < L) (he : table n Y + L*H ≤ table (n+L) Y) :
    ∃ i, n ≤ i ∧ i < n+L ∧ table i Y+H ≤ table (i+1) Y := by
  by_contra! h
  have h₀ (k : ℕ) (hk : k+1 ≤ L) :
      table (n+(k+1)) Y < table n Y + ((k:ℝ)+1)*H := by
    induction k with
    | zero =>
      simpa using h n le_rfl (by omega)
    | succ k ih =>
      push_cast
      rw [← Nat.add_assoc]
      linarith only [h (n+(k+1)) (by omega) (by omega),ih (by omega)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [Nat.cast_succ] at he
  exact (h₀ k le_rfl).not_ge he

lemma elect (hy : Y%2=1) (hh : 0 < H)
    (he : table j Y+H ≤ table (j+1) Y) :
    ∃ Z f b, Path Z Y (j+1) f b ∧ Wins Y (j+1) f b (H/f) ∧ 3*H ≤ f := by
  obtain ⟨Z,k,f,hk,hp⟩ := table_attains hy (j+1)
  have ht : k = j+1 := by
    by_contra h
    linarith only [hp.le_table (show k ≤ j by omega),he,hh]
  subst k
  refine ⟨Z,f,_,hp,(record_iff hp).mp ⟨rfl,?_,?_⟩,?_⟩
  · rw [Nat.add_sub_cancel]; linarith
  · rw [Nat.add_sub_cancel,div_mul_cancel₀ _ hp.gain_pos.ne']; linarith
  obtain ⟨a,q,ha⟩ := hp.drop_first
  linarith only [ha.le_table le_rfl,he]

def stepSize (L : ℕ) (g : ℝ) := g/(12*L)
def extra (L : ℕ) := 4*L
def margin (L r : ℕ) := 1/(12*L*2^r:ℝ)

lemma step_pos (hl : 0 < L) (hg : 0 < g) : 0 < stepSize L g := by
  unfold stepSize; positivity

lemma margin_pos (hl : 0 < L) (r : ℕ) : 0 < margin L r := by
  unfold margin; positivity

lemma margin_anti (hl : 0 < L) : Antitone (margin L) := by
  intro i j hij
  unfold margin
  gcongr
  norm_num

lemma gain_upper (hk : k ≤ n+L) (hg : g=3^(n+L)/(2:ℝ)^S)
    (hf : f=3^k/(2:ℝ)^d) : f*2^d ≤ g*2^S := by
  rw [hf,hg,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) hk

lemma duration_bound (hl : 0 < L) (hf : 0 < f)
    (ht : f*2^d ≤ g*2^S) (hs : 3*stepSize L g ≤ f) : d ≤ S+extra L := by
  have he : (4:ℝ)*L ≤ 2^extra L := by
    exact_mod_cast (show extra L < 2^(extra L) from Nat.lt_two_pow_self).le
  unfold stepSize at hs
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hs
  apply (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp
  apply (mul_le_mul_iff_right₀ hf).mp
  apply ht.trans
  rw [pow_add,mul_comm ((2:ℝ)^S),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hs,mul_le_mul_of_nonneg_left he hf.le]) (by positivity)

lemma margin_bound (hl : 0 < L) (hf : 0 < f) (hg : 0 < g)
    (ht : f*2^d ≤ g*2^S) (hr : S ≤ d+r) : margin L r ≤ stepSize L g/f := by
  have hm : f ≤ g * 2^r := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2^d by positivity)).mp
    apply ht.trans
    rw [mul_assoc,mul_comm ((2:ℝ)^r),← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr) hg.le
  unfold margin stepSize
  field_simp
  linarith

lemma shrink_actual (h : actual n u x) (hv : v ≤ u) : actual n v x := by
  obtain ⟨hc,X,hx,h₁,h₂,h₃⟩ := h
  exact ⟨hc,X,hx,h₁,h₂,(mul_le_mul_of_nonneg_right hv (gain_pos _).le).trans h₃⟩

lemma take_prefix (hn : 0 < n) (hk : n < k)
    (hp : Path Z Y k f b) (hw : Wins Y k f b u)
    (hd : oddCount Z d=k) :
    ∃ t ≤ d, actual n u (bits Z t) := by
  obtain ⟨a,q,c,hp',hv⟩ := hw.shorter hp hk.le
  obtain ⟨t,ht,hc,hq,hb⟩ := hp'.encode
  have hl : t ≤ d := by
    by_contra! h
    have := odd_mono Z h.le
    rw [count_bits] at hc
    omega
  have hg : gain (bits Z t) = q := by rw [gain,hc,hq]
  have he : flow 0 (bits Z t) t = c := by rw [flow_num,hb]
  refine ⟨t,hl,hc,Z,⟨rfl,?_⟩,?_⟩ <;> rw [ht,hg,he]
  · rw [hc]; exact hp'
  cases n with
  | zero => omega
  | succ n => exact (record_iff hp').mpr hv

lemma jump_at_end (h : clean K y L x) (hx : reads x X) (hn : count x=n+L)
    (hc : (3/2:ℝ)^L ≤ gain x/6) (hl : 0 < L) :
    ∃ i, n ≤ i ∧ i < n+L ∧ table i (T^[S] X)+stepSize L (gain x) ≤
      table (i+1) (T^[S] X) := by
  apply jump _ _ hl
  have hp := hx.2
  rw [hn] at hp
  have he : gain x/3 ≤ flow 0 x S := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [Nat.add_succ] at hp
    obtain ⟨z,f,hf⟩ := hp.drop_first
    linarith only [hf.intercept.1]
  have hu : (L:ℝ)*stepSize L (gain x) = gain x/12 := by
    unfold stepSize
    field_simp
  rw [hu]
  linarith only [table_budget h hx hn hc,he,hp.le_table le_rfl]

end Band

end
end Collatz.B2
