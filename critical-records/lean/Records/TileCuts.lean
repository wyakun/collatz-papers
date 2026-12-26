module

public import Records.IntervalBudget
public import Records.RelativeRate

/-! Changing the width of the final cut keeps the other tests and all clip locations fixed. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open IntegerWindow
variable {A : Request} {D α c w z : ℝ} {S n p b j : ℕ}

def Request.weight (A : Request) (S p j : ℕ) := A.part S j/A.price p

def Request.enlarge (A : Request) (n S p b j : ℕ) (w : ℝ) :=
  {A.last n S p b j with width := w*N (width A.ds)} :: A.ds.map Digit.cut

lemma exact_cut (A : Request) (n S p b j : ℕ) :
    A.enlarge n S p b j (A.weight S p j) = A.cuts n S p b j := by
  have hp := K_real A.h p
  have hq := N_real (width A.ds)
  have he : A.weight S p j*N (width A.ds) = A.part S j/K A.h p := by
    unfold Request.weight Request.price
    field_simp
  rw [Request.enlarge,he,Request.cuts]
  rfl

lemma larger {u : Bits S} (h : w ≤ z) (p b j : ℕ)
    (ht : tests half (A.enlarge n S p b j w) n u) :
    tests half (A.enlarge n S p b j z) n u := by
  rw [tests,Request.enlarge,List.forall_mem_cons] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 (mul_le_mul_of_nonneg_right h (N_real _).le),ht.2⟩

lemma volume_enlarge (A : Request) (n S p b j : ℕ) (w : ℝ) :
    volume (A.enlarge n S p b j w) = w := by
  have he (i : Cut) (ds : List Cut) : volume (i::ds) = i.width*volume ds := by simp [volume]
  rw [Request.enlarge,he,digit_volume]
  change w*N (width A.ds) * _ = _
  have := N_real (width A.ds)
  field_simp

lemma Request.Valid.ordered (h : A.Valid α D n) (S : ℕ) : A.left S ≤ A.right S :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_right h.hy.le) (N_real _).le

lemma Request.Valid.weight_nn (h : A.Valid α D n) (S p j : ℕ) : 0 ≤ A.weight S p j :=
  div_nonneg (span_nn (h.ordered S) _) (A.price_pos _).le

lemma Request.weight_le (A : Request) (S p j : ℕ) :
    A.weight S p j * A.price p ≤ 1 := by
  rw [Request.weight,div_mul_cancel₀ _ (A.price_pos _).ne']
  exact (sub_le_self _ (clip_nn _ _)).trans (clip_le _ _)

lemma Request.Valid.spaced (h : A.Valid α D n) (hα : 0 < α) (hu : α ≤ 1)
    (hs : S ∈ Band.slots D n) (hs' : n ≤ S) (he : (S:ℝ) ≤ 3*n)
    (hp : p ≤ n) (hh : A.h ≤ n) (b j : ℕ) (hw : 0 < w) (hw' : w*A.price p ≤ 1) :
    Windows α 4 n S (A.enlarge n S p b j w) := by
  have h₀ : 0 ≤ α*n := by positivity
  have h₁ : α*n ≤ S := (mul_le_of_le_one_left (Nat.cast_nonneg _) hu).trans (by exact_mod_cast hs')
  have h₂ : w * (N (width A.ds):ℝ) ≤ 1 := by
    apply le_trans _ hw'
    apply mul_le_mul_of_nonneg_left _ hw.le
    exact le_mul_of_one_le_left (N_real _).le (by exact_mod_cast K_pos A.h p)
  have hf := h.before hα hs
  rw [Windows,Request.enlarge,List.forall_mem_cons,List.pairwise_cons]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp only [Request.last,min_eq_right (show S ≤ S+p by omega),Nat.cast_add]
    have h₃ : (p:ℝ) ≤ n := by exact_mod_cast hp
    have h₄ : (A.h:ℝ) ≤ n := by exact_mod_cast hh
    exact ⟨h₁,by linarith,by linarith,mul_pos hw (N_real _),h₂⟩
  · rw [List.forall_mem_map]
    intro i hi
    have hv : (i.b:ℝ) ≤ S := by exact_mod_cast hf i hi
    have hk : 1 ≤ (N i.q:ℝ) := by exact_mod_cast N_pos i.q
    simp only [Digit.cut,min_eq_left (hf i hi),Nat.cast_zero]
    exact ⟨h.low i hi,by linarith,by positivity,div_pos one_pos (N_real _),
      (div_le_one (N_real _)).mpr hk⟩
  · rw [List.forall_mem_map]
    intro i hi
    simp only [Digit.cut,Request.last,min_eq_left (hf i hi),min_eq_right (show S ≤ S+p by omega)]
    exact h.high S hs i hi
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ h.gap
  intro i k hi hk hik
  simpa only [Digit.cut,min_eq_left (hf i hi),min_eq_left (hf k hk)] using hik

end Starts

end
end Collatz.B2
