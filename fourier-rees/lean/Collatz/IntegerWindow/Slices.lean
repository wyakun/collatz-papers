module

public import Collatz.IntegerWindow.Lifts

/-!
# Adding translated intervals with a single Fourier error

A short end piece incurs one additive error. No lower bound on the
length of any individual piece is imposed.
-/

@[expose] public section

namespace Collatz.IntegerWindow

open Function Filter Topology Finset Rees Matching Fourier GapLaw Precision JointWindow Classical

noncomputable section

variable {s n h p F : ℕ} {X L A C R ε u v : ℝ}

lemma fraction (hs : 0 < s) (n h p a b : ℕ) (X L : ℝ) :
    ((starts s (s+n) h p a b X L).card:ℝ)/(words s (s+n)).card =
      ∑ j ∈ tiles (X/N (s+n)) ((X+L)/N (s+n)),
        value hs n (localTest s (s+n) h p a b X L j) := by
  rw [count hs (Nat.le_add_right s n),Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro j _
  unfold value GapLaw.uniform sample Sample.prob Sample.mean Sample.uniform choices
  dsimp only
  rw [← mul_sum,mul_comm,div_eq_mul_inv,sum_boole]

lemma add_slices {a b E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 ≤ E)
    (f : ℕ → ℝ) (hf : ∀ j, |f j-span a b j| ≤ span a b j * C + E) :
    |(∑ j ∈ tiles a b, f j) - (b-a)| ≤ (b-a)*C + (b-a+2)*E := by
  calc
    _ = |∑ j ∈ tiles a b, (f j-span a b j)| := by
      rw [sum_sub_distrib,span_sum ha hab]
    _ ≤ ∑ j ∈ tiles a b, (span a b j * C + E) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hf j)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,span_sum ha hab,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pieces ha hab) he)

def boundary (s h p : ℕ) (R : ℝ) := 4 * (1/(N s:ℝ)) + 7 * ((K h p:ℝ)/R)

lemma local_bound (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : Fits v s h p) (a b j : ℕ) (X L : ℝ) (hl : 0 ≤ L) :
    |(K h p:ℝ)*value hs n (localTest s (s+n) h p a b X L j) -
      span (X/N (s+n)) ((X+L)/N (s+n)) j| ≤
      span (X/N (s+n)) ((X+L)/N (s+n)) j * (C*loss A s) + boundary s h p R := by
  let lo := X/N (s+n)
  let hi := (X+L)/N (s+n)
  have hle : lo ≤ hi := div_le_div_of_nonneg_right (by linarith) (N_real _).le
  have hw := span_nn hle j
  have he : clip lo j + span lo hi j = clip hi j := by unfold span; ring
  have ht := slice (GapLaw.uniform s hs n) (schedule (s+n)) hs
    (S := s+n) (fun _ hw => terminal hw) t.smooth t.cubeFits (t.one hs hn hk)
    (back a (N (s+n)*j) (M h)) (back b (M s*j) (N p)) .left
    (clip_nn lo j) hw (he.le.trans (clip_le hi j)) (segment lo hi j)
    (fun _ h₁ h₂ => ⟨h₁.le,h₂.trans_eq he⟩)
    (fun _ hz => ⟨hz.1,hz.2.le.trans he.ge⟩)
  have hp := K_real h p
  have hm := mul_le_mul_of_nonneg_left ht hp.le
  rw [← show ∀ y, |(K h p:ℝ)*y| = (K h p:ℝ)*|y| from
    fun y => by rw [abs_mul,abs_of_pos hp],mul_sub,mul_div_cancel₀ _ hp.ne'] at hm
  refine hm.trans ?_
  have hb := mul_le_mul_of_nonneg_left (t.band hs n hn h p hk) hw
  unfold FourierError at hb
  unfold boundary
  rw [mul_add,mul_add,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  refine le_trans (add_le_add (add_le_add hb le_rfl) le_rfl) ?_
  have hh := N_real s
  have hr := zero_lt_one.trans_le t.smooth
  apply le_of_eq
  dsimp [hi,lo]
  field_simp
  ring

theorem sum_bound (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : Fits v s h p) (a b : ℕ) (hx : 0 ≤ X) (hl : 0 ≤ L) :
    |(K h p:ℝ)*(((starts s (s+n) h p a b X L).card:ℝ)/(words s (s+n)).card)
      - L/N (s+n)| ≤
    L/N (s+n) * (C*loss A s) + (L/N (s+n)+2) * boundary s h p R := by
  have hlo : 0 ≤ X/N (s+n) := by positivity
  have hle : X/N (s+n) ≤ (X+L)/N (s+n) :=
    div_le_div_of_nonneg_right (by linarith) (N_real _).le
  have he : 0 ≤ boundary s h p R := by
    have hr := zero_lt_one.trans_le t.smooth
    unfold boundary
    positivity
  have ha := add_slices hlo hle he
    (fun j => (K h p:ℝ)*value hs n (localTest s (s+n) h p a b X L j))
    (fun j => local_bound t hs hn hk a b j X L hl)
  rw [← sub_div,add_sub_cancel_left] at ha
  rw [fraction hs,mul_sum]
  exact ha

end

end Collatz.IntegerWindow
