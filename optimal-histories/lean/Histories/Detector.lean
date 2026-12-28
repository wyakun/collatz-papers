module

public import Histories.Names

/-! A rational one-sided certificate for periodic endpoints. The cutoff is the product of the first n factors at consecutive odd inputs. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def cutoffSum (n : ℕ) := ∑ j ∈ range n, toll (2*j+1)
def cutoffProduct (n : ℕ) := ∏ j ∈ range n, (1 + 1/(3*((2*j+1:ℕ):ℝ)))
def Detected (n y : ℕ) := cutoffProduct n * ((y:ℝ) - table n y) < y

lemma product_pos (n : ℕ) : 0 < cutoffProduct n :=
  prod_pos fun _ _ => by positivity

lemma product_log (n : ℕ) : log (cutoffProduct n) = cutoffSum n :=
  log_prod (fun _ _ => by positivity)

theorem detected_iff (hy : y%2 = 1) : Detected n y ↔ cutoffSum n < value n y := by
  rw [Detected,← log_lt_log_iff (mul_pos (product_pos n) (sub_pos.mpr (table_lt hy n)))
    (real_pos hy),log_mul (product_pos n).ne' (sub_pos.mpr (table_lt hy n)).ne',
    product_log, value,lt_sub_iff_add_lt]

lemma cutoff_step (n : ℕ) : cutoffSum (n+1) = cutoffSum n + toll (2*n+1) :=
  sum_range_succ _ _

lemma cutoff_monotone : Monotone cutoffSum :=
  monotone_nat_of_le_succ fun n => by
    rw [cutoff_step]; exact le_add_of_nonneg_right (toll_nn _)

lemma odd_sum_bound (S : Finset ℕ) (hs : ∀ x ∈ S, x%2=1) :
    ∑ x ∈ S, toll x ≤ cutoffSum S.card := by
  suffices h : ∀ d : ℕ, ∀ A : Finset ℕ, A ⊆ S → A.card = d →
      ∑ x ∈ A, toll x ≤ cutoffSum d from h _ S (Subset.refl _) rfl
  intro d
  induction d with
  | zero =>
    intro A _ h
    simp [card_eq_zero.mp h,cutoffSum]
  | succ d ih =>
    intro A hA hd
    have ha : A.Nonempty := card_pos.mp (by omega)
    let x := A.max' ha
    have hx : x ∈ A := max'_mem _ _
    have hb : 2*d+1 ≤ x := by
      have hc : A.card ≤ x/2+1 := by
        conv_rhs => rw [← card_range (x/2+1)]
        apply card_le_card_of_injOn fun u => u / 2
        · intro u hu
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_max' _ _ hu)))
        intro u hu v hv e
        have := hs _ (hA hu)
        have := hs _ (hA hv)
        change u/2 = v/2 at e
        omega
      have := hs _ (hA hx)
      omega
    rw [← sum_erase_add _ _ hx,cutoff_step]
    exact add_le_add (ih (A.erase x) ((erase_subset _ _).trans hA)
      (by rw [card_erase_of_mem hx,hd]; omega)) (toll_anti (by omega) hb)

theorem simple_cutoff (hx : x%2 = 1) (hs : Simple n x) : cost n x ≤ cutoffSum n := by
  have hi : Set.InjOn (fun i => U^[i] x) (range n : Finset ℕ) :=
    fun i hi j hj => hs (mem_range.mp hi) (mem_range.mp hj)
  have h := odd_sum_bound ((range n).image (fun i => U^[i] x)) (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact odd_iter hx i)
  rw [card_image_of_injOn hi,card_range,sum_image hi] at h
  exact h

lemma not_simple (h : ¬ Simple k x) : ∃ a r, a+r < k ∧ Returns x a r := by
  by_contra! hn
  apply h
  intro i j hi hj he
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (hn i (j-i) (by omega) (return_at h' he)).elim
  · exact h'
  exact (hn j (i-j) (by omega) (return_at h' he.symm)).elim

theorem detected_sound (hy : y%2 = 1) (h : Detected n y) : y ∈ periodicPts U := by
  obtain ⟨x,k,hx,hk,rfl,he⟩ := value_best hy n
  have hc := (detected_iff hy).mp h
  rw [← he] at hc
  obtain ⟨a,r,hk',hr⟩ := not_simple (x := x) (k := k)
    fun hs => hc.not_ge ((simple_cutoff hx hs).trans (cutoff_monotone hk))
  exact mk_mem_periodicPts hr.1 (hr.later (by omega : a ≤ k)).2

lemma Cyclic.toll_lower (hc : Cyclic x) (hx : x%2 = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ toll (U^[n] x) := by
  obtain ⟨m,h⟩ := hc.returns
  let M := (range (period x)).sup fun j => U^[j] (U^[m] x)
  refine ⟨toll (2*M+1),toll_pos (by omega),?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [it_add]
  apply toll_anti (nat_pos (odd_iter (odd_iter hx _) _))
  rw [← h.2.iterate_mod_apply d]
  have hM : U^[d%period x] (U^[m] x) ≤ M :=
    le_sup (f := fun j => U^[j] (U^[m] x)) (mem_range.mpr (Nat.mod_lt d h.1))
  omega

lemma Cyclic.eventually_above (hc : Cyclic x) (hx : x%2 = 1) :
    ∀ᶠ n : ℕ in atTop, cutoffSum n < cost n x := by
  obtain ⟨ε,hε,h⟩ := hc.toll_lower hx
  obtain ⟨M,hM⟩ := toll_small (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop M))
  have lower (j : ℕ) : (cost N x - cutoffSum N) + j*(ε/2) ≤
      cost (N+j) x - cutoffSum (N+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨ha,hb⟩ := hN (N+j) (by omega)
      have hh := hM (2*(N+j)+1) (by omega)
      rw [← Nat.add_assoc,cost_succ,cutoff_step,Nat.cast_succ]
      linarith only [ha,hh,ih]
  obtain ⟨j,hj⟩ := exists_nat_gt ((cutoffSum N - cost N x)/(ε/2))
  filter_upwards [eventually_ge_atTop (N+j)] with n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have h' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (show j ≤ d by omega)) (half_pos hε).le
  linarith only [lower d,h',(div_lt_iff₀ (half_pos hε)).mp hj]

theorem test_correct (hx : x%2 = 1) :
    ∀ᶠ n : ℕ in atTop, Detected n (U^[n] x) ↔ Cyclic x := by
  by_cases hc : Cyclic x
  · filter_upwards [hc.eventually_above hx] with n hn
    exact iff_of_true ((detected_iff (odd_iter hx _)).mpr (hn.trans_le
      (cost_le hx le_rfl))) hc
  apply Eventually.of_forall
  intro n
  exact ⟨fun h => ⟨n,detected_sound (odd_iter hx n) h⟩,fun h => (hc h).elim⟩

end
end Collatz.Histories
