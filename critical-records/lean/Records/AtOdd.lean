module

public import Records.Truncate
public import Records.Cover

/-! Reading a prescribed odd realization, including both endpoints. We split in shortcut time, keeping the actual start of the shorter history. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Rees Exchange Exchange.FreeWord
variable {S m n X Z a d : ℕ} {x : Bits S} {t : ℝ}

lemma iterate_split (X a d : ℕ) : T^[a+d] X = T^[d] (T^[a] X) := by
  rw [Nat.add_comm,iterate_add_apply]

lemma odd_read (hs : X%2=1) (ho : T^[S] X%2=1) (hx : bits X S = x) : reads x X := by
  by_cases hi : 0 < S
  · let F := localWord S (pad x)
    have hf : F.E (count x) = S := local_end (pad_mem x)
    have hu (j : ℕ) (hj : j < S) : T^[j] X % 2 = 1 ↔ ∃ i < count x, F.E i = j := by
      rw [← local_bits (pad_mem x) j,pad_bit x ⟨j,hj⟩,← hx]
      simp [bits]
    have h : F.Follows (count x) X := by
      funext j
      apply decide_eq_decide.mpr
      rw [hu j.val (j.isLt.trans_eq hf)]
      exact ⟨fun ⟨i,hj,e'⟩ => ⟨⟨i,hj⟩,e'⟩,fun ⟨i,e'⟩ => ⟨i,i.isLt,e'⟩⟩
    obtain ⟨j,_,hj⟩ := (hu 0 hi).mp (by simpa using hs)
    have hz : F.E 0 = 0 := Nat.eq_zero_of_le_zero ((F.inc.monotone (Nat.zero_le j)).trans_eq hj)
    have hh := schedule_path h hz hs (by rw [hf]; exact ho) le_rfl
    rw [hf] at hh
    exact ⟨hx,by rw [flow_num]; exact hh⟩
  have : S = 0 := by omega
  subst S
  subst x
  refine ⟨rfl,?_⟩
  simpa [gain,flow,count] using Path.nil X hs

def rate (X d : ℕ) := gain (bits X d)
def biasTerm (X d : ℕ) := flow 0 (bits X d) d

lemma rate_eq (X d : ℕ) : rate X d = 3^oddCount X d/(2:ℝ)^d := by
  rw [rate,gain,count_bits]

lemma rate_pos (X d : ℕ) : 0 < rate X d := gain_pos _

lemma rate_split (X a d : ℕ) :
    rate X (a+d) = rate X a * rate (T^[a] X) d := by
  rw [rate_eq,rate_eq,rate_eq,oddCount_add,pow_add,pow_add]
  ring

lemma bits_affine (X d : ℕ) : (T^[d] X:ℝ) = rate X d*X + biasTerm X d := by
  rw [rate_eq,biasTerm,flow_num,num_bits]
  have he : (2:ℝ)^d*T^[d] X = 3^oddCount X d*X + offset X d := by exact_mod_cast affine X d
  field_simp
  linarith only [he]

lemma bias_nn (X d : ℕ) : 0 ≤ biasTerm X d := flow_nn le_rfl _ _

lemma bias_split (X a d : ℕ) :
    biasTerm X (a+d) = biasTerm X a * rate (T^[a] X) d + biasTerm (T^[a] X) d := by
  have ht := bits_affine X (a+d)
  rw [iterate_split,bits_affine (T^[a] X),bits_affine X a,rate_split] at ht
  linarith only [ht]

lemma odd_segment (hx : X%2=1) (hy : T^[d] X%2=1) :
    Path X (T^[d] X) (oddCount X d) (rate X d) (biasTerm X d) := by
  rw [← count_bits]
  exact (odd_read hx hy rfl).2

lemma lift_record (hx : bits X S = x) (ho : T^[S] X%2=1)
    (hh : X%2=1) (hm : 0 < m) (h : actual m t x) :
    oddCount X S = m ∧ Wins (T^[S] X) m (rate X S) (biasTerm X S) t := by
  obtain ⟨hc,Z,hz,hr⟩ := h
  have ht (k : ℕ) (hk : k ≤ m) : table k (T^[S] Z) = table k (T^[S] X) := by
    apply shared_table (x := x) (y := x) le_rfl rfl _ hz.1 hx
    have he : ending S x=x := by
      funext i
      rw [ending,dite_eq_left le_rfl]
      congr 1
      ext
      simp
    rw [he,hc]
    exact hk
  unfold Record at hr
  rw [ht m le_rfl,ht (m-1) (Nat.sub_le _ _)] at hr
  have hp := (odd_read hh ho hx).2
  rw [hc] at hp
  rw [← count_bits,rate,biasTerm,hx,hc]
  cases m with
  | zero => omega
  | succ m => exact ⟨rfl,(record_iff hp).mp hr⟩

end
end Collatz.B2
