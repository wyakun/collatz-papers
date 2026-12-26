module

public import Records.Clean

/-! At an endpoint of a clean bridge, the shorter Bellman table is at most one quarter of the bridge gain. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {S n k j L X Z : ℕ} {g b y K : ℝ} {x : Bits S}

def times (L k : ℕ) (x : Bits S) :=
  (interior L S).filter fun i => count x ≤ ones x i + k

def account (L k : ℕ) (x : Bits S) :=
  (3/2:ℝ)^L + gain x/3 * pot 0 tau (times L k x) x

lemma account_upper (h : clean K y L x) (hc : (3/2:ℝ)^L ≤ gain x/6) (k : ℕ) :
    account L k x ≤ gain x/4 := by
  have hsub : times L k x ⊆ interior L S := filter_subset _ _
  have hv := (pot_mono 0 tau hsub x).trans h.2.2.1
  unfold account
  linarith only [hc,mul_le_mul_of_nonneg_left hv (gain_pos x).le]

lemma account_step (hj : j ∈ interior L S) (hi : ones x j+(k+1) = count x) :
    account L k x + gain x * exp (-tau*level x j)/3 ≤ account L (k+1) x := by
  have he : j ∉ times L k x := fun h => by have := (mem_filter.mp h).2; omega
  have hh : insert j (times L k x) ⊆ times L (k+1) x := by
    intro i h
    rcases mem_insert.mp h with rfl|h
    · exact mem_filter.mpr ⟨hj,by omega⟩
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h₁,by omega⟩
  have ht := pot_mono 0 tau hh x
  unfold pot at ht
  rw [sum_insert he,zero_add] at ht
  unfold account pot
  linarith only [mul_le_mul_of_nonneg_left ht (gain_pos x).le]

lemma pick_time (hx : reads x X) (hn : count x=n+L) (hk : k+1 ≤ n) (hl : L < k+1) :
    ∃ j ∈ interior L S, ones x j+(k+1) = count x ∧ oddCount (T^[j] X) (S-j) = k+1 := by
  have ho : oddCount X S = count x := by rw [← count_bits,hx.1]
  obtain ⟨j,hj,hi,_⟩ := gap_position X S (count x-(k+1)) (by omega)
  have hu := tail_count X j S hj.le
  have h₁ := oddCount_le X j
  have h₂ := oddCount_le (T^[j] X) (S-j)
  refine ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩,?_,by omega⟩
  rw [← hx.1,ones_bits X hj.le,hx.1]
  omega

lemma rival_free (h : clean K y L x) (hx : reads x X)
    (hp : Path Z (T^[S] X) k g b) (hj : j ∈ interior L S)
    (he : oddCount (T^[j] X) (S-j) = k) (hb : b-g/3 ≤ gain x/4) :
    g ≤ gain x * exp (-tau*level x j) := by
  by_contra! hg
  obtain ⟨d,ht,hc,hg',hb'⟩ := hp.encode
  have hr : rate Z d = g := by rw [rate,gain,hc,hg']
  have hm : biasTerm Z d = b := by rw [biasTerm,flow_num,hb']
  exact h.2.2.2 ⟨j,hj,d,h.1,h.cost,X,Z,hx.1,by rw [he,← count_bits Z,hc],
    ht,by rw [hr]; exact hg.le,by rw [hm,hr]; linarith⟩

theorem path_budget (h : clean K y L x) (hx : reads x X)
    (hn : count x = n+L) (hc : (3/2:ℝ)^L ≤ gain x/6)
    (hp : Path Z (T^[S] X) k g b) (hk : k ≤ n) : b ≤ account L k x := by
  induction k generalizing Z g b with
  | zero =>
    apply hp.intercept.2.trans
    have ha := mul_nonneg (div_nonneg (gain_pos x).le (by norm_num : (0:ℝ) ≤ 3))
      (pot_nn 0 tau (times L 0 x) x)
    unfold account
    rw [pow_zero,sub_self]
    exact add_nonneg (by positivity) ha
  | succ k ih =>
    by_cases hl : k+1 ≤ L
    · apply hp.intercept.2.trans
      apply le_trans (b := (3/2:ℝ)^L)
      · exact (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) hl)
      exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (gain_pos x).le (by norm_num))
        (pot_nn _ _ _ _))
    obtain ⟨j,hj,hi,he⟩ := pick_time hx hn hk (by omega)
    obtain ⟨z,f,hf⟩ := hp.drop_first
    have ht := ih hf (by omega)
    have hu := rival_free h hx hp hj he (ht.trans (account_upper h hc _))
    linarith only [ht,hu,account_step hj hi]

theorem table_budget (h : clean K y L x) (hx : reads x X)
    (hn : count x=n+L) (hc : (3/2:ℝ)^L ≤ gain x/6) :
    table n (T^[S] X) ≤ gain x/4 := by
  obtain ⟨z,k,g,hk,hp⟩ := table_attains hx.2.end_odd n
  exact (path_budget h hx hn hc hp hk).trans (account_upper h hc _)

end Band

end
end Collatz.B2
