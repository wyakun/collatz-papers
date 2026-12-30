module

public import Energy.Increment.Rows

@[expose] public section

/-! The leading coefficient at a finite starting level. The first
variable is the residue class of the cut and the second its scaled
normal coordinate. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
noncomputable section

def phaseMean (p : ℕ → Row) (k : ℕ) (u : ℝ) :=
  integrate p k (fun v => phaseSum k u (value k v))

def profileAt (p : ℕ → Row) (k : ℕ) (u z : ℝ) := lead (phaseMean p k u) z

def peak (p : ℕ → Row) (k : ℕ) :=
  ⨆ q : ℝ × ℝ, |profileAt p k q.1 q.2|

variable {p : ℕ → Row}

lemma phaseMean_bound (hp : Family p) (k : ℕ) (u : ℝ) :
    |phaseMean p k u| ≤ (rangeSlope+2)*scale k :=
  abs_int hp k fun v => phaseSum_bound k v u

lemma profile_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ k u z,
    |profileAt p k u z| ≤ C*scale k := by
  obtain ⟨A,hA,ha⟩ := corr_decay.bound
  obtain ⟨B,hB,hb⟩ := pdf_decay.bound
  have hr := rangeSlope_pos
  refine ⟨A/2+B*(rangeSlope+2),by positivity,fun p hp k u z => ?_⟩
  unfold profileAt lead
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,add_mul,mul_assoc B]
  exact add_le_add ((div_le_div_of_nonneg_right (ha z) (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_right (by positivity) (scale_one k)))
    (mul_le_mul (hb z) (phaseMean_bound hp k u) (abs_nonneg _) hB)

lemma peak_le {k : ℕ} {R : ℝ} (h : ∀ u z, |profileAt p k u z| ≤ R) :
    peak p k ≤ R := ciSup_le fun q : ℝ × ℝ => h q.1 q.2

lemma peak_ge (hp : Family p) (k : ℕ) (u z : ℝ) : |profileAt p k u z| ≤ peak p k := by
  obtain ⟨C,_,hc⟩ := profile_bound
  exact le_ciSup (f := fun q : ℝ × ℝ => |profileAt p k q.1 q.2|)
    ⟨C*scale k,by rintro _ ⟨q,rfl⟩; exact hc p hp k q.1 q.2⟩ (u,z)

def floorConstant := 5*pdf 0/(6*(1+exp 1))

lemma floor_pos : 0 < floorConstant := by
  have h := pdf_pos 0
  unfold floorConstant
  positivity

lemma lead_eq (v z : ℝ) : lead v z = pdf z * (v - 1/3 - (5/12)*z^2) := by
  unfold lead corr h₁ hermite
  ring

lemma floor_le (hp : Family p) (k : ℕ) : floorConstant ≤ peak p k := by
  have he : exp 1 * pdf (√2) = pdf 0 := by
    rw [pdf,pdf,bell,bell,← mul_div_assoc,← Real.exp_add,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    congr 2; ring
  have hL := (abs_le.mp (peak_ge hp k 0 0)).2
  have hR := mul_le_mul_of_nonneg_left (abs_le.mp (peak_ge hp k 0 (√2))).1 (exp_pos 1).le
  rw [profileAt,lead_eq] at hL
  rw [profileAt,lead_eq,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← mul_assoc,he] at hR
  rw [floorConstant,div_le_iff₀ (by positivity : (0:ℝ)<6*(1+exp 1))]
  linarith

def sidePeak (p : ℕ → Row) (k : ℕ) (s : ℝ) :=
  ⨆ q : ℝ × ℝ, max 0 (s*profileAt p k q.1 q.2)

variable {k : ℕ} {s : ℝ}

lemma signed_le (hs : |s| = 1) (x : ℝ) : s*x ≤ |x| :=
  (le_abs_self _).trans_eq (by rw [abs_mul,hs,one_mul])

lemma sidePeak_le {R : ℝ} (hr : 0 ≤ R) (h : ∀ u z, s*profileAt p k u z ≤ R) :
    sidePeak p k s ≤ R := ciSup_le fun q : ℝ × ℝ => max_le hr (h q.1 q.2)

lemma sidePeak_bounds (hp : Family p) (k : ℕ) (hs : |s| = 1) (u z : ℝ) :
    0 ≤ sidePeak p k s ∧ s*profileAt p k u z ≤ sidePeak p k s := by
  have hh : max 0 (s*profileAt p k u z) ≤ sidePeak p k s := by
    apply le_ciSup (f := fun q : ℝ × ℝ => max 0 (s*profileAt p k q.1 q.2)) _ (u,z)
    refine ⟨peak p k,?_⟩
    rintro _ ⟨q,rfl⟩
    exact max_le ((abs_nonneg _).trans (peak_ge hp k q.1 q.2))
      ((signed_le hs _).trans (peak_ge hp k q.1 q.2))
  exact max_le_iff.mp hh

lemma peak_max (hp : Family p) (k : ℕ) :
    peak p k = max (sidePeak p k 1) (sidePeak p k (-1)) := by
  have h0 := (abs_nonneg _).trans (peak_ge hp k 0 0)
  have h1 : |(-1:ℝ)| = 1 := by norm_num
  apply le_antisymm
  · apply peak_le
    intro u z
    rw [abs_le]
    constructor
    · have h := (sidePeak_bounds hp k h1 u z).2.trans
        (le_max_right (sidePeak p k 1) _)
      linarith
    simpa only [one_mul] using ((sidePeak_bounds hp k abs_one u z).2.trans
      (le_max_left _ (sidePeak p k (-1))))
  exact max_le (sidePeak_le h0 fun u z => (signed_le abs_one _).trans (peak_ge hp k u z))
    (sidePeak_le h0 fun u z => (signed_le h1 _).trans (peak_ge hp k u z))

lemma side_comparison {q : ℕ → Row} {R : ℝ} (hp : Family p) (hq : Family q) (hs : |s| = 1)
    (h : ∀ u z, |profileAt p k u z - profileAt q k u z| ≤ R) :
    |sidePeak p k s - sidePeak q k s| ≤ R := by
  have h0 := (abs_nonneg _).trans (h 0 0)
  have hl : sidePeak p k s ≤ sidePeak q k s + R := by
    apply sidePeak_le (add_nonneg (sidePeak_bounds hq k hs 0 0).1 h0)
    intro u z
    linarith only [(signed_le hs _).trans (h u z),(sidePeak_bounds hq k hs u z).2]
  have hr : sidePeak q k s ≤ sidePeak p k s + R := by
    apply sidePeak_le (add_nonneg (sidePeak_bounds hp k hs 0 0).1 h0)
    intro u z
    have hx := h u z
    rw [abs_sub_comm] at hx
    linarith only [(signed_le hs _).trans hx,(sidePeak_bounds hp k hs u z).2]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma diagonal (hm : Mixing) (hP : PairMoment) (hsig : |s| = 1) :
    Rapid (fun k => sidePeak (weight k) k s - sidePeak tilt k s) := by
  obtain ⟨K,hK⟩ := uniform hm hP
  obtain ⟨A,hA,ha⟩ := pdf_decay.bound
  have hr := rangeSlope_pos
  have hc : Rapid (fun k => A*(2*K*projectionError k*((rangeSlope+2)*scale k))) := by
    intro j
    obtain ⟨C,hC,hc⟩ := ((projection_rapid hm hP).mul_left (A*(2*K*(rangeSlope+2)))) (j+1)
    refine ⟨C,hC,fun k => ?_⟩
    dsimp only
    rw [show A*(2*K*projectionError k*((rangeSlope+2)*scale k)) =
      A*(2*K*(rangeSlope+2))*projectionError k*scale k by ring,
      abs_mul,abs_of_pos (scale_pos k),mul_assoc,← pow_succ']
    exact hc k
  apply hc.of_le
  intro k
  have hs := scale_pos k
  apply side_comparison (Or.inr ⟨k,rfl⟩) (Or.inl rfl) hsig
  intro u z
  unfold profileAt lead
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  apply le_trans _ (le_abs_self _)
  apply mul_le_mul (ha z) _ (abs_nonneg _) hA
  exact (int_gap k k (fun v => phaseSum_bound k v u)).trans
    (mul_le_mul_of_nonneg_right (weight_error hm hP hK k k) (by positivity))

end
end Energy.Increment.Grid
