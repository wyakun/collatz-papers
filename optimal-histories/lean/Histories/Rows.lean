module

public import Histories.Core

/-! The inverse table maximizes energy, including the empty history. Positive increments have unique starts. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def value (n y : ℕ) := log y - log ((y:ℝ) - table n y)
def inc (n y : ℕ) := value n y - value (n-1) y
def jump (n y : ℕ) := table n y - table (n-1) y

/-- The strict comparison against shorter histories includes ties. -/
def Win (n x : ℕ) : Prop :=
  x%2 = 1 ∧ bias n x = table n (U^[n] x) ∧ table (n-1) (U^[n] x) < bias n x

def signed (n x : ℕ) := cost n x - value (n-1) (U^[n] x)
def score (n x : ℕ) := if Win n x then signed n x else 0

@[simp] lemma value_zero (y : ℕ) : value 0 y = 0 := by simp [value, table]
@[simp] lemma inc_zero (y : ℕ) : inc 0 y = 0 := by simp [inc]

lemma table_best (hy : y%2 = 1) (n : ℕ) :
    ∃ z k, z%2 = 1 ∧ k ≤ n ∧ U^[k] z = y ∧ bias k z = table n y := by
  obtain ⟨z,k,g,hk,h⟩ := table_attains hy n
  exact ⟨z,k,h.start_odd,hk,(identify h).1,(identify h).2.2⟩

lemma table_mono (hy : y%2 = 1) : Monotone fun n => table n y := by
  intro n k h
  obtain ⟨z,j,g,hj,hp⟩ := table_attains hy n
  exact hp.le_table (hj.trans h)

lemma table_lt (hy : y%2 = 1) (n : ℕ) : table n y < y := by
  obtain ⟨z,k,g,_,h⟩ := table_attains hy n
  linarith only [h.affine, mul_pos h.gain_pos (real_pos h.start_odd)]

lemma jump_nn (hy : y%2 = 1) (n : ℕ) : 0 ≤ jump n y :=
  sub_nonneg.mpr (table_mono hy (Nat.sub_le _ _))

lemma inc_eq (hy : y%2 = 1) (n : ℕ) :
    inc n y = log (((y:ℝ) - table (n-1) y) / (y - table n y)) := by
  rw [inc, value, value, log_div (sub_pos.mpr (table_lt hy _)).ne'
    (sub_pos.mpr (table_lt hy _)).ne']
  ring

lemma val_le_iff (hy : y%2 = 1) :
    value k y ≤ value n y ↔ table k y ≤ table n y := by
  rw [value, value, sub_le_sub_iff_left,
    log_le_log_iff (sub_pos.mpr (table_lt hy _)) (sub_pos.mpr (table_lt hy _)),
    sub_le_sub_iff_left]

lemma value_mono (hy : y%2 = 1) : Monotone fun n => value n y :=
  fun _ _ h => (val_le_iff hy).mpr (table_mono hy h)

lemma value_nn (hy : y%2 = 1) (n : ℕ) : 0 ≤ value n y := by
  simpa only [value_zero] using value_mono hy (Nat.zero_le n)

lemma inc_nn (hy : y%2 = 1) (n : ℕ) : 0 ≤ inc n y :=
  sub_nonneg.mpr (value_mono hy (Nat.sub_le _ _))

lemma inc_pos_iff (hy : y%2 = 1) : 0 < inc n y ↔ 0 < jump n y := by
  rw [inc, jump, sub_pos, sub_pos, ← not_le, ← not_le (a := table n y), val_le_iff hy]

lemma cost_le (hx : x%2 = 1) (hk : k ≤ n) : cost k x ≤ value n (U^[k] x) := by
  have h := (actual hx k).le_table hk
  rw [energy_gain hx, value, sub_le_sub_iff_left,
    log_le_log_iff (sub_pos.mpr (table_lt (odd_iter hx k) n))
    (mul_pos (gain_pos k x) (real_pos hx))]
  unfold bias at h
  linarith only [h]

lemma cost_eq_iff (hx : x%2 = 1) :
    cost k x = value n (U^[k] x) ↔ bias k x = table n (U^[k] x) := by
  rw [energy_gain hx, value, sub_right_inj,
    log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (mul_pos (gain_pos k x) (real_pos hx)))
      (Set.mem_Ioi.mpr (sub_pos.mpr (table_lt (odd_iter hx k) n))), bias]
  exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

theorem value_best (hy : y%2 = 1) (n : ℕ) :
    ∃ z k, z%2 = 1 ∧ k ≤ n ∧ U^[k] z = y ∧ cost k z = value n y := by
  obtain ⟨z,k,hz,hk,rfl,h⟩ := table_best hy n
  exact ⟨z,k,hz,hk,rfl,(cost_eq_iff hz).mpr h⟩

lemma it_add (n k x : ℕ) : U^[n+k] x = U^[k] (U^[n] x) := by
  rw [Nat.add_comm, iterate_add_apply]

lemma extend (hx : x%2 = 1) (n k : ℕ) :
    value n x + cost k x ≤ value (n+k) (U^[k] x) := by
  obtain ⟨z,j,hz,hj,rfl,h⟩ := value_best hx n
  rw [← h, ← cost_add, ← it_add]
  exact cost_le hz (Nat.add_le_add_right hj _)

lemma win_iff :
    Win n x ↔ x%2 = 1 ∧ cost n x = value n (U^[n] x) ∧ 0 < inc n (U^[n] x) := by
  unfold Win
  refine and_congr_right fun hx => ?_
  rw [cost_eq_iff hx, inc_pos_iff (odd_iter hx n), jump, sub_pos]
  exact and_congr_right fun h => by rw [h]

lemma Win.cost_eq (h : Win n x) : cost n x = value n (U^[n] x) := (win_iff.mp h).2.1

lemma Win.pos (h : Win n x) : 0 < inc n (U^[n] x) := (win_iff.mp h).2.2

lemma Win.depth (h : Win n x) : 0 < n := by
  by_contra! hn
  have hh := h.pos
  simp [Nat.eq_zero_of_le_zero hn] at hh

lemma Win.score_eq (h : Win n x) : score n x = inc n (U^[n] x) := by
  rw [score, ite_eq_left h, signed, h.cost_eq, inc]

lemma score_pos : 0 < score n x ↔ Win n x := by
  by_cases h : Win n x
  · rw [h.score_eq]; exact iff_of_true h.pos h
  simp [score,h]

lemma score_nn (n x : ℕ) : 0 ≤ score n x := by
  by_cases h : Win n x
  · exact (score_pos.mpr h).le
  simp [score,h]

theorem row_exists (hy : y%2 = 1) (hp : 0 < inc n y) :
    ∃ x, Win n x ∧ U^[n] x = y := by
  obtain ⟨z,k,hz,hk,rfl,he⟩ := value_best hy n
  have hkn : k = n := by
    by_contra h
    have hh := cost_le hz (show k ≤ n-1 by omega)
    rw [inc] at hp
    linarith
  subst k
  exact ⟨z, win_iff.mpr ⟨hz,he,hp⟩, rfl⟩

theorem row_unique (hx : Win n x) (hz : Win n z) (he : U^[n] x = U^[n] z) :
    x = z := by
  apply price_unique (n := n) hx.1 hz.1
  have h := hx.2.1
  rw [bias,he,← hz.2.1,bias] at h
  linarith only [h]

lemma signed_anti (hx : x%2 = 1) (hn : 0 < n) (k : ℕ) :
    signed (n+k) x ≤ signed n x := by
  rw [signed, signed, cost_add, it_add, show n+k-1 = n-1+k by omega]
  linarith only [extend (odd_iter hx n) (n-1) k]

lemma Win.prefix (h : Win (n+k) x) (hn : 0 < n) : Win n x := by
  have hh := extend (odd_iter h.1 n) n k
  rw [← it_add, ← h.cost_eq, cost_add] at hh
  have he := le_antisymm (cost_le h.1 le_rfl) (le_of_add_le_add_right hh)
  refine win_iff.mpr ⟨h.1,he,?_⟩
  have ha := signed_anti h.1 hn k
  rw [signed, signed, h.cost_eq, he] at ha
  exact h.pos.trans_le ha

lemma score_anti (hn : 0 < n) (k x : ℕ) : score (n+k) x ≤ score n x := by
  by_cases h : Win (n+k) x
  · rw [score, score, ite_eq_left h, ite_eq_left (h.prefix hn)]
    exact signed_anti h.1 hn k
  simpa only [score, ite_eq_right h] using score_nn n x

lemma score_le (n x : ℕ) : score n x ≤ toll x := by
  by_cases h : Win n x
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.depth.ne'
    rw [score, ite_eq_left h, signed, cost_cons, iterate_succ_apply, Nat.succ_sub_one]
    linarith only [cost_le (odd_part x) (le_refl k)]
  simpa [score,h] using toll_nn x

end
end Collatz.Histories
