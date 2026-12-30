module

public import Energy.Increment.Restart
public import Energy.Increment.Peak

@[expose] public section

/-! Passage through the two translated inequalities costs the modulus of
continuity of the normal law alone. No continuity is required of either
discrete distribution. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real Filter Topology
noncomputable section

def distance (m : ℕ) (p : ℝ → ℝ) := ⨆ x : ℝ, |p x - upper (coord m x)|

lemma distance_le {m : ℕ} {p : ℝ → ℝ} {R : ℝ}
    (h : ∀ x, |p x - upper (coord m x)| ≤ R) : distance m p ≤ R :=
  ciSup_le h

lemma distance_ge {m : ℕ} {p : ℝ → ℝ} {R : ℝ}
    (h : ∀ x, |p x - upper (coord m x)| ≤ R) (x : ℝ) :
    |p x - upper (coord m x)| ≤ distance m p :=
  le_ciSup (f := fun x => |p x - upper (coord m x)|)
    ⟨R,by rintro _ ⟨y,rfl⟩; exact h y⟩ x

lemma height_wave {K : ℝ} (hK : Uniform K) (d m : ℕ) :
    height (weight d) m = waveTail d m := by
  funext x
  rw [height,observe,integrate,tail_eq]
  congr 1
  funext v
  rcases (rho_nonneg m v).eq_or_lt with he|hv
  · have hw := weight_bound hK d m v
    rw [← he] at hw
    have hz : weight d m v = 0 := le_antisymm (by simpa using hw) (weight_nn _ _ _)
    simp [hz]
  rw [mul_comm]
  simp only [flag,cut,lt_log_iff_exp_lt hv]

lemma height_tilt (m : ℕ) : height tilt m = tiltedTail m := by
  funext x
  rw [height,observe,integrate,tiltedTail,cut_mul]
  congr 1
  funext v
  rcases (rho_nonneg m v).eq_or_lt with he|hv
  · have ht := root_le_rho m v
    rw [← he] at ht
    have hh := ht.antisymm (sqrt_nonneg _)
    have hz : tilt m v = 0 := (sqrt_eq_zero (tilt_nonneg _ _)).mp hh
    simp [hz]
  rw [mul_comm]
  simp only [flag,cut,lt_log_iff_exp_lt hv]

def directed (m : ℕ) (p : ℝ → ℝ) (s : ℝ) :=
  ⨆ x : ℝ, max 0 (s*(p x-upper (coord m x)))

variable {m : ℕ} {s : ℝ} {f : ℝ → ℝ}

lemma directed_le {R : ℝ} (hr : 0 ≤ R) (h : ∀ x, s*(f x-upper (coord m x)) ≤ R) :
    directed m f s ≤ R := ciSup_le fun x => max_le hr (h x)

lemma directed_bounds (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hs : |s| = 1) (x : ℝ) :
    0 ≤ directed m f s ∧ s*(f x-upper (coord m x)) ≤ directed m f s := by
  apply max_le_iff.mp
  apply le_ciSup (f := fun x => max 0 (s*(f x-upper (coord m x)))) _ x
  refine ⟨1,?_⟩
  rintro _ ⟨y,rfl⟩
  apply max_le zero_le_one
  exact (signed_le hs _).trans (abs_le.mpr ⟨by linarith [(hf y).1,upper_le (coord m y)],
    by linarith [(hf y).2,upper_nn (coord m y)]⟩)

lemma distance_max (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    distance m f = max (directed m f 1) (directed m f (-1)) := by
  have h1 : |(-1:ℝ)| = 1 := by norm_num
  have hd (x : ℝ) : |f x - upper (coord m x)| ≤ distance m f := by
    apply distance_ge (R := 1) _ x
    intro y
    exact abs_le.mpr ⟨by linarith [(hf y).1,upper_le (coord m y)],
      by linarith [(hf y).2,upper_nn (coord m y)]⟩
  have h0 := (abs_nonneg _).trans (hd 0)
  apply le_antisymm
  · apply distance_le
    intro x
    rw [abs_le]
    constructor
    · have h := (directed_bounds (m := m) hf h1 x).2.trans (le_max_right (directed m f 1) _)
      linarith
    simpa only [one_mul] using ((directed_bounds (m := m) hf abs_one x).2.trans
      (le_max_left _ (directed m f (-1))))
  exact max_le (directed_le h0 fun x => (signed_le abs_one _).trans (hd x))
    (directed_le h0 fun x => (signed_le h1 _).trans (hd x))

lemma bracket_dist {g : ℝ → ℝ} {a E L : ℝ} (h : Bracket a E f g)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hl : ∀ x, |upper (coord m (x+a)) - upper (coord m x)| ≤ L)
    (he : 0 ≤ E) (hs : |s| = 1) :
    directed m f s ≤ directed m g s + L + E := by
  apply directed_le (add_nonneg (add_nonneg (directed_bounds hg hs 0).1
    ((abs_nonneg _).trans (hl 0))) he)
  intro x
  have h1 := (directed_bounds (m := m) hg hs (x+a)).2
  have h2 := (directed_bounds (m := m) hg hs (x-a)).2
  rcases eq_or_eq_neg_of_abs_eq hs with rfl|rfl
  · have hv := (h (x-a)).1
    have hu := (abs_le.mp (hl (x-a))).1
    rw [sub_add_cancel] at hv hu
    linarith only [hv,hu,h2]
  linarith only [h1,(h x).2,(abs_le.mp (hl x)).1]

open Height (sigma sigma_pos)

lemma cost (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ → ℝ, Rapid e ∧ ∀ p, Family p → ∀ s, |s| = 1 → ∀ k n : ℕ, 0 < n+k →
    |directed (n+k) (height p (n+k)) s - directed (n+k) (mixed p k n) s| ≤
      C / ((n+k:ℕ):ℝ) + √((n+k:ℕ):ℝ) * e k := by
  obtain ⟨K,hK⟩ := uniform hm hP
  obtain ⟨A,hA,ha⟩ := upper_lipschitz
  have ht := sigma_pos
  refine ⟨A/sigma,by positivity,tail (budget K),(budget_rapid hm hP K).absoluteTail,
    fun p hp s hsig k n hn => ?_⟩
  let m := n+k
  have hn' : (1:ℝ) ≤ m := by exact_mod_cast hn
  have hs : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr hn'
  have hh (x : ℝ) :
      |upper (coord m (x+1/√(m:ℝ))) - upper (coord m x)| ≤ A/sigma/m := by
    apply (ha _ _).trans
    have h : coord m (x+1/√(m:ℝ)) - coord m x = 1/sigma/m := by
      rw [coord_eq,coord_eq,Height.width,← sub_div,show
        x+1/√(m:ℝ)-drift*m-(x-drift*m) = 1/√(m:ℝ) by ring,
        div_div,div_div,mul_left_comm,mul_self_sqrt (Nat.cast_nonneg m)]
    rw [h,abs_of_nonneg (by positivity : 0 ≤ 1/sigma/m)]
    exact (by ring : A*(1/sigma/m) = A/sigma/m).le
  have h := restart hm hP hK hp k n hs
  have he : 0 ≤ √(m:ℝ)*tail (budget K) k := mul_nonneg (sqrt_nonneg _) (tsum_nonneg
    fun i => abs_nonneg _)
  have hl := bracket_dist h (mixed_interval hp k n) hh he hsig
  have hr := bracket_dist (f := mixed p k n) (a := 1/√(m:ℝ)) (E := √(m:ℝ)*tail (budget K) k)
    (fun x => (h x).symm) (height_interval hp m) hh he hsig
  change |directed m (height p m) s - directed m (mixed p k n) s| ≤ A/sigma/m +
    √(m:ℝ) * tail (budget K) k
  exact abs_le.mpr ⟨by linarith only [hr],by linarith only [hl]⟩

end
end Energy.Increment.Grid
