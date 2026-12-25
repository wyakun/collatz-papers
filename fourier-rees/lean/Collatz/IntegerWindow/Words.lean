module

public import Collatz.Precision.Uniform

/-!
# Fixed parity words before and after a free block

These facts hold for all words, including the empty word and arbitrary
initial zeros. The source has slope 2^D and the image has slope 3^a,
where a counts the ones in the prescribed word of length D.
-/

@[expose] public section

namespace Collatz.IntegerWindow

open Function Rees

variable {D S t h p a b x y k m n u : ℕ}

theorem along (x D k : ℕ) :
    T^[D] (x + N D * k) = T^[D] x + M (oddCount x D) * k := by
  induction D generalizing k with
  | zero => simp [N,M]
  | succ D ih =>
    rw [N_succ,Nat.mul_assoc,iterate_succ_apply',iterate_succ_apply',ih,oddCount]
    have hp : (T^[D] x + M (oddCount x D) * (2*k)) % 2 = T^[D] x % 2 := by
      rw [mul_left_comm,Nat.add_mul_mod_self_left]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    rcases Nat.mod_two_eq_zero_or_one (T^[D] x) with ho|ho
    · rw [double_T_even (hp.trans ho),mul_add,double_T_even ho,ho,Nat.add_zero]
      ring
    rw [double_T_odd (hp.trans ho),mul_add 2,double_T_odd ho,ho,M_succ]
    ring

lemma image_lt (D : ℕ) (c : ℕ) (hx : x < N D * c) :
    T^[D] x < M (oddCount x D) * c := by
  induction D generalizing c with
  | zero => simpa [N,M] using hx
  | succ D ih =>
    rw [N_succ,Nat.mul_assoc] at hx
    have ht := ih _ hx
    rw [mul_left_comm] at ht
    rw [iterate_succ_apply',oddCount]
    rcases Nat.mod_two_eq_zero_or_one (T^[D] x) with ho|ho
    · rw [ho,Nat.add_zero]
      have := double_T_even ho
      omega
    rw [ho,M_succ,mul_right_comm]
    have := double_T_odd ho
    omega

lemma output_lt (hx : x < N D) : T^[D] x < M (oddCount x D) := by
  simpa using image_lt D 1 (x := x) (by simpa using hx)

lemma congr_lifts (hu : u < m) (x : ℕ) :
    x ≡ u [MOD m] ↔ ∃ k : ℕ, x = u + m*k := by
  constructor
  · intro hx
    have he : x%m = u := Eq.trans hx (Nat.mod_eq_of_lt hu)
    exact ⟨x/m,by rw [← he,Nat.mod_add_div]⟩
  rintro ⟨k,rfl⟩
  simp [Nat.ModEq]

lemma block_mod (hu : u < m) (x c n : ℕ) :
    x ≡ u+m*c [MOD m*n] ↔ ∃ k : ℕ, x = u+m*k ∧ k ≡ c [MOD n] := by
  have hm : m ≠ 0 := (Nat.zero_lt_of_lt hu).ne'
  constructor
  · intro he
    have hx : x ≡ u [MOD m] :=
      (he.of_dvd (dvd_mul_right _ n)).trans (by simp [Nat.ModEq])
    obtain ⟨k,rfl⟩ := (congr_lifts hu x).mp hx
    exact ⟨k,rfl,(Nat.ModEq.mul_left_cancel_iff' hm).mp (he.add_left_cancel' u)⟩
  rintro ⟨k,rfl,hk⟩
  exact ((Nat.ModEq.mul_left_cancel_iff' hm).mpr hk).add_left _

lemma select_class (co : m.Coprime n) (hu : u < m) (a : ℕ) :
    ∃ c : ℕ, ∀ k : ℕ, u + m*k ≡ a [MOD n] ↔ k ≡ c [MOD n] := by
  obtain ⟨x,hx,ha⟩ := Nat.chineseRemainder co u a
  obtain ⟨c,rfl⟩ := (congr_lifts hu x).mp hx
  refine ⟨c,fun k => ⟨fun h => ?_,fun h => ((h.mul_left _).add_left _).trans ha⟩⟩
  exact Nat.ModEq.cancel_left_of_coprime co.symm ((h.trans ha.symm).add_left_cancel' _)

theorem suffix (ω : Bits t) (p b : ℕ) :
    ∃ b' : ℕ, ∀ y : ℕ,
      bits y t = ω ∧ T^[t] y ≡ b [MOD N p] ↔ y ≡ b' [MOD N (t+p)] := by
  obtain ⟨x,hx⟩ := (parity_bijective t).surjective ω
  change bits x.val t = ω at hx
  have ht : x.val < N t := x.isLt
  obtain ⟨c,hc⟩ := select_class (coprime p _).symm (output_lt ht) b
  refine ⟨x.val + N t * c,fun y => ?_⟩
  have hy : bits y t = ω ↔ ∃ k, y = x.val + N t*k := by
    rw [← hx,bits_iff]
    exact congr_lifts ht _
  rw [N_add,block_mod ht,hy]
  constructor
  · rintro ⟨⟨k,rfl⟩,hk⟩
    exact ⟨k,rfl,(hc _).mp (by rwa [along] at hk)⟩
  rintro ⟨k,rfl,hk⟩
  exact ⟨⟨k,rfl⟩,by rw [along]; exact (hc _).mpr hk⟩

lemma same_input {w : Bits D} (hx : bits x D = w) (hy : bits y D = w)
    (he : T^[D] x = T^[D] y) : x = y := by
  obtain ⟨r,hr⟩ := (parity_bijective D).surjective w
  have hl (z : ℕ) (hz : bits z D = w) : ∃ j, z = r.val + N D*j :=
    (congr_lifts (show r.val < N D from r.isLt) _).mp ((bits_iff _ _ _).mp (hz.trans hr.symm))
  obtain ⟨j,rfl⟩ := hl x hx
  obtain ⟨k,rfl⟩ := hl y hy
  rw [along,along] at he
  rw [Nat.eq_of_mul_eq_mul_left (M_pos _) (Nat.add_left_cancel he)]

lemma preserve_interval (r D k : ℕ) (X L : ℝ) :
    let j := oddCount r D
    let Y := ((M j:ℝ)*X + offset r D) / N D
    let l := (M j:ℝ)*L / N D
    let x := r + N D*k
    X ≤ x ∧ (x:ℝ) < X+L ↔ Y ≤ T^[D] x ∧ (T^[D] x:ℝ) < Y+l := by
  dsimp only
  have ha : (N D:ℝ)*T^[D] r = (M (oddCount r D):ℝ)*r + offset r D := by
    exact_mod_cast affine r D
  have hm := M_real (oddCount r D)
  rw [along,div_le_iff₀ (N_real _),← add_div,lt_div_iff₀ (N_real _)]
  push_cast at ha hm ⊢
  constructor
  · intro h
    constructor
    · linarith only [ha,mul_le_mul_of_nonneg_left h.1 hm.le]
    linarith only [ha,mul_lt_mul_of_pos_left h.2 hm]
  intro h
  constructor
  · apply le_of_mul_le_mul_left _ hm
    linarith only [ha,h.1]
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [ha,h.2]

/-- The class at the entrance to the free word encodes both the fixed
initial word and the class of the original integer. -/
theorem prefix_map (ω : Bits D) (h a : ℕ) (X L : ℝ) (hx : 0 ≤ X) :
    let j := ones ω D
    let l := (M j:ℝ)*L / N D
    ∃ (a' : ℕ) (Y : ℝ), 0 ≤ Y ∧
      (∀ x, bits x D = ω →
        ((X ≤ x ∧ (x:ℝ) < X+L) ∧ x ≡ a [MOD M h] ↔
         (Y ≤ T^[D] x ∧ (T^[D] x:ℝ) < Y+l) ∧ T^[D] x ≡ a' [MOD M (j+h)])) ∧
      ∀ z, z ≡ a' [MOD M (j+h)] → ∃ x, bits x D = ω ∧ T^[D] x = z := by
  obtain ⟨r,hr⟩ := (parity_bijective D).surjective ω
  change bits r.val D = ω at hr
  dsimp only
  rw [← hr,ones_bits r.val le_rfl]
  have ht : r.val < N D := r.isLt
  obtain ⟨c,hc⟩ := select_class (coprime D h) ht a
  refine ⟨T^[D] r.val + M (oddCount r.val D)*c,
    ((M (oddCount r.val D):ℝ)*X + offset r.val D) / N D,by positivity,?_,?_⟩
  · intro x hw
    obtain ⟨k,rfl⟩ := (congr_lifts ht x).mp ((bits_iff _ _ _).mp hw)
    apply and_congr (preserve_interval r.val D k X L)
    rw [along,hc,M_add]
    constructor
    · exact fun hk => ((Nat.ModEq.mul_left_cancel_iff' (M_pos _).ne').mpr hk).add_left _
    intro hk
    exact (Nat.ModEq.mul_left_cancel_iff' (M_pos _).ne').mp (hk.add_left_cancel' _)
  intro z hz
  rw [M_add,block_mod (output_lt ht)] at hz
  obtain ⟨k,rfl,_⟩ := hz
  exact ⟨r.val + N D*k,(bits_iff _ _ _).mpr
    ((congr_lifts ht _).mpr ⟨k,rfl⟩),along _ _ _⟩

end Collatz.IntegerWindow
