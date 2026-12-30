module

public import Energy.Shift.Graph

@[expose] public section

/-! A one-step potential on nonidentity affine constraints. The extra
term for a nonunit slope depends on the next odd-odd congruence. -/

namespace Energy.Binary
noncomputable section
open Real

def Allows (s : State) : Prop := (2*s.c + 3^s.a - 3^s.b) % 3 = 0

instance (s : State) : Decidable (Allows s) := inferInstanceAs (Decidable (_ % (3:ℤ) = 0))

def size (s : State) : ℝ := 3^s.a + 3^s.b
def extra (s : State) : ℝ := if s.a = s.b then 0 else size s
def rootC (s : State) : ℝ := √|(s.c : ℝ)|
def pot (s : State) : ℝ := rootC s + (if Allows s then 32 else 16) * extra s

def evenCost (s : State) : ℝ :=
  71/50 * rootC s + (if Allows s then 16 else 32) * extra s

def oddCost (s : State) : ℝ :=
  if Allows s then 41/50 * rootC s + 33 * extra s else 0

lemma rootC_nn (s : State) : 0 ≤ rootC s := sqrt_nonneg _

lemma size_ge (s : State) : 2 ≤ size s := by
  unfold size
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := s.a),
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := s.b)]

lemma extra_nn (s : State) : 0 ≤ extra s := by
  unfold extra
  split <;> linarith [size_ge s]

lemma rootC_le (s : State) : rootC s ≤ pot s := by
  unfold pot
  split <;> linarith [extra_nn s]

lemma evenCost_nn (s : State) : 0 ≤ evenCost s := by
  unfold evenCost
  split <;> linarith [extra_nn s, rootC_nn s]

lemma oddCost_nn (s : State) : 0 ≤ oddCost s := by
  unfold oddCost
  split <;> linarith [extra_nn s, rootC_nn s]

lemma matched_cost (s : State) :
    (1/4)*evenCost s + (3/4)*oddCost s ≤ (98/100)*pot s := by
  unfold evenCost oddCost pot
  split <;> linarith [rootC_nn s,extra_nn s]

variable {s r : State}

lemma pot_ge (hs : Safe s) : 1 ≤ pot s := by
  by_cases h : s.a = s.b
  · have := s.prim
    have hc := hs (by omega) (by omega)
    have h1 : (1:ℤ) ≤ |s.c| := Int.add_one_le_of_lt (abs_pos.mpr hc)
    have ht : (1:ℝ) ≤ |(s.c : ℝ)| := by exact_mod_cast h1
    exact (Real.one_le_sqrt.mpr ht).trans (rootC_le s)
  unfold pot extra
  rw [ite_eq_right h]
  split <;> linarith [rootC_nn s,size_ge s]

lemma size_le_pot (hs : Safe s) : size s ≤ 2 * pot s := by
  by_cases h : s.a = s.b
  · have := s.prim
    rw [size, show s.a = 0 by omega, show s.b = 0 by omega,pow_zero]
    linarith [pot_ge hs]
  unfold pot extra
  rw [ite_eq_right h]
  split <;> linarith [rootC_nn s,size_ge s]

lemma even_blocks (h : Edge s false false r) (ha : Allows s) (hne : s.a ≠ s.b) :
    ¬ Allows r := by
  obtain ⟨ea,eb,ec⟩ := h.matching
  simp only [Bool.toNat_false,Nat.cast_zero,pow_zero,mul_zero,one_mul,add_zero,sub_zero] at ec
  unfold Allows at *
  rw [ea,eb,ec]
  intro hh
  have hdiv : (3:ℤ) ∣ 3^s.a - 3^s.b := by
    obtain ⟨x,hx⟩ := Int.dvd_of_emod_eq_zero ha
    obtain ⟨y,hy⟩ := Int.dvd_of_emod_eq_zero hh
    exact ⟨2*x-y,by linarith⟩
  obtain ⟨u,hu⟩ := hdiv
  rcases s.prim with h|h
  · have hp : (3:ℤ)^s.b % 3 = 0 := by
      exact Int.emod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
    rw [h,pow_zero] at hu
    omega
  have hp : (3:ℤ)^s.a % 3 = 0 := by
    exact Int.emod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  rw [h,pow_zero] at hu
  omega

lemma edge_even (h : Edge s false false r) : pot r ≤ evenCost s := by
  obtain ⟨ea,eb,ec⟩ := h.matching
  have hc : r.c = 2*s.c := by simpa using ec
  have hr : rootC r ≤ 71/50 * rootC s := by
    unfold rootC
    rw [hc,Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by
      rw [Real.sqrt_le_iff]; norm_num) (sqrt_nonneg _)
  have he : extra r = extra s := by simp only [extra,size,ea,eb]
  rw [pot,he,evenCost]
  by_cases hx : s.a = s.b
  · simpa only [extra,ite_eq_left hx,mul_zero,add_zero] using hr
  by_cases ha : Allows s
  · rw [ite_eq_left ha,ite_eq_right (even_blocks h ha hx)]
    linarith
  rw [ite_eq_right ha]
  split <;> linarith [extra_nn s]

end
end Energy.Binary

/-! The two matched transitions and a uniform cost for either mismatch. -/

namespace Energy.Binary
noncomputable section
open Real

variable {s r : State}

lemma delta_extra (s : State) :
    |(3:ℝ)^s.a - 3^s.b| ≤ extra s := by
  rw [extra]
  split
  · rename_i h
    rw [h,sub_self,abs_zero]
  rw [size,abs_le]
  constructor <;> linarith [show 0 ≤ (3:ℝ)^s.a by positivity,show 0 ≤ (3:ℝ)^s.b by positivity]

lemma extra_square (s : State) : extra s ≤ extra s ^ 2 := by
  rw [extra]
  split
  · norm_num
  nlinarith [size_ge s]

lemma edge_odd (h : Edge s true true r) : pot r ≤ oddCost s := by
  obtain ⟨ea,eb,ec⟩ := h.matching
  have hc : 3*r.c = 2*s.c + 3^s.a - 3^s.b := by simpa using ec
  have ha : Allows s := by
    rw [Allows,← hc]; omega
  have he : extra r = extra s := by simp only [extra,size,ea,eb]
  have hp : 3*(r.c:ℝ) = 2*s.c + ((3:ℝ)^s.a-3^s.b) := by
    rw [← add_sub_assoc]; exact_mod_cast hc
  have hu := abs_add_le (2*(s.c:ℝ)) ((3:ℝ)^s.a-3^s.b)
  rw [← hp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  have hr : rootC r ≤ 41/50*rootC s + extra s := by
    rw [rootC,Real.sqrt_le_iff]
    constructor
    · linarith [rootC_nn s, extra_nn s]
    have ht : rootC s ^ 2 = |(s.c : ℝ)| := Real.sq_sqrt (abs_nonneg _)
    nlinarith only [hu,delta_extra s,extra_square s,ht,
      mul_nonneg (rootC_nn s) (extra_nn s),abs_nonneg (s.c:ℝ)]
  rw [pot,he,oddCost,ite_eq_left ha]
  split <;> linarith [extra_nn s]

lemma pow_step {a b : ℕ} (h : a ≤ b+1) : (3:ℝ)^a ≤ 3*3^b := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) h

lemma offset_change {i j : Bool} (h : Edge s i j r) :
    |(r.c : ℝ)| ≤ 2*|(s.c : ℝ)|+size s := by
  obtain ⟨m,_,_,hc⟩ := h
  have ht : (3:ℝ)^m*r.c = 2*(s.c:ℝ) + 3^s.a*i.toNat - 3^s.b*j.toNat := by
    exact_mod_cast hc
  calc
    _ ≤ 3^m * |(r.c : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
    _ = |(3:ℝ)^m*r.c| := by rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<3^m)]
    _ ≤ _ := by
      rw [ht]
      apply (abs_sub _ _).trans
      apply (add_le_add_left (abs_add_le _ _) _).trans
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      cases i <;> cases j <;> simp [size,abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^s.a),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^s.b)] <;>
        linarith [show 0 ≤ (3:ℝ)^s.a by positivity,show 0 ≤ (3:ℝ)^s.b by positivity]

lemma edge_cost {i j : Bool} (h : Edge s i j r) (hs : Safe s) :
    pot r ≤ 210 * pot s := by
  have hu := offset_change h
  obtain ⟨m,ha,hb,_⟩ := h
  have hi : i.toNat ≤ 1 := by cases i <;> decide
  have hj : j.toNat ≤ 1 := by cases j <;> decide
  have hsize : size r ≤ 3 * size s := by
    rw [size,size]
    linarith [pow_step (a:=r.a) (b:=s.a) (by omega), pow_step (a:=r.b) (b:=s.b) (by omega)]
  have hx : extra r ≤ 6 * pot s := by
    rw [extra]
    split <;> linarith [pot_ge hs, size_le_pot hs]
  have hr : rootC r ≤ 3 * pot s := by
    rw [rootC,Real.sqrt_le_iff]
    have he : rootC s ^ 2 = |(s.c:ℝ)| := Real.sq_sqrt (abs_nonneg _)
    constructor
    · linarith [pot_ge hs]
    have ht := pow_le_pow_left₀ (rootC_nn s) (rootC_le s) 2
    nlinarith [pot_ge hs,size_le_pot hs]
  rw [pot]
  split <;> linarith [pot_ge hs]

end
end Energy.Binary

/-! The row bound counts every possible endpoint. -/

namespace Energy.Binary
noncomputable section
open Finset
open scoped Classical

def small : ℝ := 1/100000
def large : ℝ := 9/8
def decay : ℝ := 99/100

lemma small_nn : 0 ≤ small := by norm_num [small]
lemma large_nn : 0 ≤ large := by norm_num [large]
lemma decay_nn : 0 ≤ decay := by norm_num [decay]

def row (s : State) (w v : Word) :=
  if ∃ r, Track s w v r then score small w v else 0

def col (s r : State) (w v : Word) :=
  if Track s w v r then score large w v else 0

lemma row_nn (s : State) (w v : Word) : 0 ≤ row s w v := by
  rw [row]; split
  · exact score_nn small_nn _ _
  exact le_rfl

lemma col_nn (s r : State) (w v : Word) : 0 ≤ col s r w v := by
  rw [col]; split
  · exact score_nn large_nn _ _
  exact le_rfl

theorem row_bit (n : ℕ) (ih : ∀ s : State, Safe s →
    ∑ w ∈ words n, ∑ v ∈ words n, row s w v ≤ decay^n * pot s)
    (s : State) (hs : Safe s) (i j : Bool) (B : ℝ) (hb : 0 ≤ B)
    (hbound : ∀ r, Edge s i j r → pot r ≤ B) :
    ∑ w ∈ words n, ∑ v ∈ words n, row s (i::w) (j::v) ≤
      rate small i j * (decay^n * B) := by
  have hp := rate_nn small_nn i j
  have hq := pow_nonneg decay_nn n
  by_cases he : ∃ r, Edge s i j r
  · obtain ⟨r,hr⟩ := he
    apply le_trans _ (mul_le_mul_of_nonneg_left ((ih r (hr.safe hs)).trans
      (mul_le_mul_of_nonneg_left (hbound r hr) hq)) hp)
    simp only [mul_sum]
    refine sum_le_sum fun w _ => sum_le_sum fun v _ => ?_
    by_cases hw : ∃ u, Track s (i::w) (j::v) u
    · have hv : ∃ u, Track r w v u := by
        obtain ⟨u,hu⟩ := hw
        obtain ⟨t,ht,hg⟩ := hu.head
        exact ⟨u,(hr.unique ht).symm ▸ hg⟩
      rw [row,ite_eq_left hw,row,ite_eq_left hv,score]
    rw [row,ite_eq_right hw]
    exact mul_nonneg hp (row_nn r w v)
  apply le_trans _ (mul_nonneg hp (mul_nonneg hq hb))
  apply sum_nonpos
  intro w _
  apply sum_nonpos
  intro v _
  have hw : ¬∃ u, Track s (i::w) (j::v) u := by
    rintro ⟨u,hu⟩
    obtain ⟨r,hr,_⟩ := hu.head
    exact he ⟨r,hr⟩
  rw [row,ite_eq_right hw]

theorem row_bound (n : ℕ) (s : State) (hs : Safe s) :
    ∑ w ∈ words n, ∑ v ∈ words n, row s w v ≤ decay^n * pot s := by
  induction n generalizing s with
  | zero =>
    simp only [words,sum_singleton,row,score,pow_zero,one_mul]
    split <;> linarith [pot_ge hs]
  | succ n ih =>
    rw [paired n first (words_head n)]
    have hp : 0 ≤ 210*pot s := by linarith [pot_ge hs]
    have h := add_le_add
      (add_le_add (row_bit n ih s hs false false _ (evenCost_nn s) fun _ => edge_even)
        (row_bit n ih s hs true true _ (oddCost_nn s) fun _ => edge_odd))
      (add_le_add (row_bit n ih s hs false true _ hp fun _ he => edge_cost he hs)
        (row_bit n ih s hs true false _ hp fun _ he => edge_cost he hs))
    apply h.trans
    have he := mul_le_mul_of_nonneg_left (matched_cost s) (pow_nonneg decay_nn n)
    have ht := mul_nonneg (pow_nonneg decay_nn n) (show 0 ≤ pot s by linarith [pot_ge hs])
    simp only [rate,piBit,small, Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,pow_succ]
    unfold decay at *
    linarith

end
end Energy.Binary
