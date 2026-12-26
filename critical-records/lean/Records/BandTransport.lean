module

public import Records.BandShift
public import Records.Charges
public import Records.RunLaw

/-! An inverse substitution at a single cut. The signed displacement and the competitor word recover the discarded suffix. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

open Rees Exchange
variable {S j d m r : ℕ} {y z K : ℝ} {x : Bits S}

/-- The gain and affine term tests at a specified duration. -/
def rival (K y : ℝ) (j d : ℕ) (x : Bits S) :=
  pinned 0 y x ∧ flow 0 x S ≤ gain x*K ∧
    ∃ X Z, bits X S = x ∧ oddCount (T^[j] X) (S-j) = oddCount Z d ∧
      T^[d] Z = T^[S] X ∧ gain x * exp (-tau*level x j) ≤ rate Z d ∧
      biasTerm Z d ≤ gain x/4 + rate Z d/3

def threat (K y : ℝ) (j : ℕ) (x : Bits S) := ∃ d, rival K y j d x

lemma rival_length (h : rival K y j d x) (hj : j ≤ S) : d ≤ S-j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨hx,_,X,Z,rfl,hc,_,hg,_⟩ := h
  rw [Nat.add_sub_cancel_left] at hc ⊢
  have hz : 0 ≤ level (bits X (j+m)) j := by
    simpa [level] using hx.1 j (Nat.le_add_right _ _)
  exact (length_test hc rfl hz hg).1

def subRel (Δ : ℤ) (x : Bits (d+r)) (w : Bits d) :=
  count x = count w ∧ (num x:ℤ) = N r * (num w:ℤ) + M (count w)*Δ

def subEvent (Y : ℝ) (Δ : ℤ) (x : Bits (d+r)) :=
  ∃ w : Bits d, pinned ((r:ℝ)+1) Y w ∧ subRel Δ x w

lemma sub_price (Δ : ℤ) (Y : ℝ) (d r : ℕ) :
    prob slope (subEvent (d := d) (r := r) Y Δ) ≤ (1-slope)^r *
      prob slope (pinned ((r:ℝ)+1) Y (S := d)) := by
  apply transport _ _ (subRel Δ) _ (pow_nonneg slope_bias.compl.1.le _)
  · exact fun _ h => h
  · intro x y w _ _ hx hy
    apply num_injective (hx.1.trans hy.1.symm)
    exact_mod_cast hx.2.trans hy.2.symm
  exact fun _ _ _ _ h => (depth_weight h.1).le

def shifts (K : ℝ) (r : ℕ) := offsets 0 ⌊radius K r⌋₊

lemma shifts_card (hK : 0 ≤ K) (r : ℕ) :
    ((shifts K r).card:ℝ) ≤ (2*K+5)*(5/2)^r := by
  apply (offsets_card _ _).trans
  rw [pow_zero,one_mul]
  have h := Nat.floor_le (show 0 ≤ radius K r by unfold radius; positivity)
  unfold radius at h ⊢
  linarith only [h,one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 5/2)]

def newEnd (r : ℕ) (y z : ℝ) := y-z+r*slope

lemma rival_image (hK : 0 ≤ K) {u : Bits j} {v : Bits (d+r)}
    (h : rival K y j d (Fin.append u v)) :
    clipped 0 r u ∧ ∃ Δ ∈ shifts K r, subEvent (newEnd r y (level u j)) Δ v := by
  obtain ⟨hp,hf,X,Z,hx,hc,he,hg,hb⟩ := h
  have hu := (pinned_split hp).1
  have hz : 0 ≤ level u j := by simpa [level] using hu j le_rfl
  rw [Nat.add_sub_cancel_left] at hc
  have hz' : level (bits X (j+(d+r))) j = level u j := by rw [hx,level_left _ _ le_rfl]
  rw [← hx,hz'] at hg
  rw [← hx] at hf hb
  have hlen := (length_test hc hz' hz hg).2
  rw [Nat.cast_add,add_sub_cancel_left] at hlen
  obtain ⟨hl,hw⟩ := shift_range hlen
  refine ⟨⟨hu,hl⟩,(N r:ℤ)*Z-T^[j] X,?_,bits Z d,?_,?_⟩
  · have hΔ := shift_displacement hK hc he hz' hw hf hb
    simpa [shifts,offsets,abs_le] using hΔ
  · constructor
    · apply shift_floor hc hz' _ hl hb
      rw [hx]
      simpa [level] using hp.1 _ le_rfl
    rw [relative_level hc,hz',hx,hp.2,Nat.cast_add,add_sub_cancel_left]
    rfl
  rw [append_bits] at hx
  have hv := (Prod.mk.inj ((Fin.appendEquiv j (d+r)).injective
    (show Fin.appendEquiv j (d+r) (bits X j,bits (T^[j] X) (d+r)) =
      Fin.appendEquiv j (d+r) (u,v) from hx))).2
  rw [iterate_split] at he
  rw [← hv]
  exact ⟨by rw [count_bits,count_bits,hc], by
    rw [depth_identity hc rfl he.symm,count_bits]⟩

end Band

end
end Collatz.B2
