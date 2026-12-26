module

public import Records.PrefixMass
public import Records.LogSteps

/-! The second layer-cake step uses prefixes of a shell. Differencing two long intervals also covers very short prefixes. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

structure Strip (D v : ℝ) (n S L : ℕ) : Prop where
  time : S ∈ Band.slots D n
  pos : 0 < L
  limit : 2*L ≤ N (S+1)
  need : (blank 0 L).need n 1 ≤ v*n
  small : 1/(L:ℝ) ≤ err n

lemma Strip.pay (s : Strip D v n S L) (h : L ≤ X) :
    (blank 0 X).need n 1 ≤ v*n := by
  apply le_trans _ s.need
  rw [blank_need,blank_need]
  have := s.pos
  have := log2
  gcongr

lemma Strip.initial (s : Strip D v n S L) (h : Ready α D v δ u c B C n)
    (hx : L ≤ X) (hy : X ≤ 2*L) :
    |∑ i ∈ Ico L X, discrepancy n S i| ≤ 3*L*errorUnit C n S := by
  have hl := s.pos
  have hc := s.limit
  have he := error_nn h.hC.le n S
  have ha := prefix_mass h s.time (hl.trans_le hx) (hy.trans hc) (s.pay hx)
  have hb := prefix_mass h s.time hl (show L ≤ N (S+1) by omega) s.need
  rw [← sum_range_add_sum_Ico _ hx] at ha
  have hxy : (X:ℝ) ≤ 2*L := by exact_mod_cast hy
  have := mul_le_mul_of_nonneg_right hxy he
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

lemma step_prefix (hl : 0 < L) (t : ℝ) : ∃ X, L ≤ X ∧ X ≤ 2*L ∧
    (Ico L (2*L)).filter (fun i => t ≤ step i) = Ico L X := by
  let s := (Ico L (2*L)).filter (fun i => t ≤ step i)
  rcases s.eq_empty_or_nonempty with he|hs
  · exact ⟨L,le_rfl,by omega,he.trans (Ico_self _).symm⟩
  let y := s.max' hs
  obtain ⟨hy,hf⟩ := mem_filter.mp (s.max'_mem hs)
  have hy' : L ≤ y ∧ y < 2*L := mem_Ico.mp hy
  refine ⟨y+1,by omega,by omega,?_⟩
  ext i
  constructor
  · intro hi
    exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1,
      Nat.lt_succ_of_le (s.le_max' _ hi)⟩
  intro hi
  obtain ⟨hi',hi''⟩ := mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hi',by omega⟩,
    hf.trans (step_anti (hl.trans_le hi') (Nat.le_of_lt_succ hi''))⟩

def weighted (n S L : ℕ) := ∑ X ∈ Ico L (2*L), score n S X * step X

lemma Strip.weighted (s : Strip D v n S L) (h : Ready α D v δ u c B C n) :
    |Energy.weighted n S L-log 2*mean n S| ≤ 3 * errorUnit C n S := by
  have hl := s.pos
  have he := error_nn h.hC.le n S
  have hh : |∑ i ∈ Ico L (2*L), discrepancy n S i * step i| ≤
      1/(L:ℝ)*(3*L*errorUnit C n S) := by
    apply layers (by positivity) (by positivity) (fun _ hi => step_range hl (mem_Ico.mp hi).1)
    intro t _ _
    obtain ⟨X,hx,hy,hf⟩ := step_prefix hl t
    rw [hf]
    exact s.initial h hx hy
  simp only [discrepancy,sub_mul,sum_sub_distrib,← mul_sum,step_sum hl] at hh
  rw [Energy.weighted,mul_comm (log 2)]
  exact hh.trans (le_of_eq (by field_simp))

def stripValue (n S L : ℕ) :=
  ∑ X ∈ Ico L (2*L), log (1 + score n S X/X)

lemma score_bounds (hn : 0 < n) (S X : ℕ) : 0 ≤ score n S X ∧ score n S X ≤ 1 := by
  unfold score
  split
  · exact ⟨margin_nn _ _,(margin_le_third hn X).trans (by norm_num)⟩
  exact ⟨le_rfl,zero_le_one⟩

lemma strip_error (hn : 0 < n) (hl : 0 < L) (S : ℕ) :
    |stripValue n S L-weighted n S L| ≤ 1/(L:ℝ)*weighted n S L := by
  rw [stripValue,weighted,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun X hx => step_error hl (mem_Ico.mp hx).1
    (score_bounds hn S X).1 (score_bounds hn S X).2

end Energy

end
end Collatz.B2
