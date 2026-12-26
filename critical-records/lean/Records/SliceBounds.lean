module

public import Records.SliceLaws
public import Records.TileFee

/-! A slice below the precision threshold is enlarged on the right, with no change of its left endpoint and no condition on its location. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {A : Request} {D α c C δ H t z : ℝ} {S n p b j : ℕ}

structure Slice (A : Request) (α D c C δ : ℝ) (n S p : ℕ) : Prop where
  base : A.Valid α D n
  ha : 0 < α
  hu : α ≤ 1
  hc : 0 < C
  hn : 0 < n
  he : err n ≤ 1
  slot : S ∈ Band.slots D n
  laws : Laws α D c C δ n
  hp : p ≤ n
  hh : A.h ≤ n
  price_bound : Starts.fee c n * A.price p ≤ 1
  total : A.price p * ((A.parts S).card * Starts.fee c n) ≤ losses D * (A.Y/N S) * err n

lemma Slice.window (h : Slice A α D c C δ n S p) (b j : ℕ) (hz : fee c n ≤ z)
    (hz' : z*A.price p ≤ 1) : Windows α 4 n S (A.enlarge n S p b j z) :=
  h.base.spaced h.ha h.hu h.slot (h.laws.size _ h.slot).1 (h.laws.size _ h.slot).2
    h.hp h.hh b j ((fee_pos _ _).trans_le hz) hz'

lemma Slice.regular (h : Slice A α D c C δ n S p) (b j : ℕ)
    (hz : fee c n ≤ z) (hz' : z*A.price p ≤ 1) (ht : 0 ≤ t) :
    |selectedCount (S := S) (A.enlarge n S p b j z) n (actual n t) -
      z * Band.number n S t| ≤ C*z*Band.size n*err n := by
  have he := volume_enlarge A n S p b j z
  have hp := h.laws.tested S h.slot _ (h.window b j hz hz') (hz.trans he.ge) t ht
  rwa [he] at hp

lemma selected_eq (P : Bits S → Prop) :
    ((selected A n S p b j P).card:ℝ) = selectedCount (A.cuts n S p b j) n P := by
  unfold selectedCount multiplicity
  congr 2
  ext x
  have hm (Q : Bits S → Prop) : x ∈ univ.filter Q ↔ Q x := by simp
  exact (mem_selected).trans (hm (fun u => P u ∧ tests half (A.cuts n S p b j) n u)).symm

lemma enlarge_count (P : Bits S → Prop) (h : A.weight S p j ≤ z) (n b : ℕ) :
    ((selected A n S p b j P).card:ℝ) ≤ selectedCount (A.enlarge n S p b j z) n P := by
  rw [selected_eq,← exact_cut]
  exact subcount fun _ hx => ⟨hx.1,larger h p b j hx.2⟩

lemma Slice.count (h : Slice A α D c C δ n S p) (b j : ℕ) (ht : 0 ≤ t) :
    |((selected A n S p b j (actual n t)).card:ℝ) - A.weight S p j*Band.number n S t| ≤
      C*(A.weight S p j*err n+2*fee c n)*Band.size n := by
  have hw := h.base.weight_nn S p j
  have hf := fee_pos c n
  have hc := h.hc
  have he := err_nonneg n
  have hs := Band.size_pos n
  rcases le_total (fee c n) (A.weight S p j) with hz|hz
  · have hp := h.regular b j hz (A.weight_le S p j) ht
    rw [exact_cut] at hp
    rw [selected_eq]
    apply hp.trans
    linarith only [show 0 ≤ C*fee c n*Band.size n by positivity]
  have hp := (abs_le.mp (h.regular b j le_rfl h.price_bound ht)).2
  have hu := enlarge_count (actual n t) hz n b
  have hm := h.laws.per S h.slot t
  have hh := Band.number_nn n S t
  have hu' := mul_le_mul_of_nonneg_left hm hf.le
  have hl := mul_le_mul hz hm hh hf.le
  have hr := mul_le_mul_of_nonneg_left h.he
    (by positivity : 0 ≤ C*fee c n*Band.size n)
  have hv : 0 ≤ C*A.weight S p j*err n*Band.size n := by positivity
  rw [abs_le]
  constructor
  · linarith only [hl,hv,show 0 ≤ C*fee c n*Band.size n by positivity,
      Nat.cast_nonneg (α := ℝ) (selected A n S p b j (actual n t)).card]
  linarith only [hp,hu,hu',hr,hv,mul_nonneg hw hh]

lemma Slice.tail (h : Slice A α D c C δ n S p) (b j : ℕ) (ht : 0 ≤ t) (hH : 1 ≤ H) :
    ((selected A n S p b j (highRecord n t H)).card:ℝ) ≤
      C*(A.weight S p j+fee c n)*Band.size n*H^(-δ) := by
  let v := max (A.weight S p j) (fee c n)
  have hv : v * A.price p ≤ 1 := by
    unfold v
    rw [max_mul_of_nonneg _ _ (A.price_pos p).le]
    exact max_le (A.weight_le S p j) h.price_bound
  have hv' : fee c n ≤ v := le_max_right _ _
  have ht' := h.laws.tail S h.slot _ (h.window b j hv' hv)
    (hv'.trans (volume_enlarge _ _ _ _ _ _ _).ge) t H ht hH
  rw [volume_enlarge] at ht'
  apply ((enlarge_count _ (le_max_left _ _) n b).trans ht').trans
  have hp : v ≤ A.weight S p j + fee c n :=
    max_le (le_add_of_nonneg_right (fee_pos _ _).le)
      (le_add_of_nonneg_left (h.base.weight_nn _ _ _))
  have hc := h.hc
  have hs := Band.size_pos n
  have hH' := one_pos.trans_le hH
  gcongr

end Starts

end
end Collatz.B2
