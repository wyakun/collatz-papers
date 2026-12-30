module

public import Energy.Increment.Peak
public import Energy.Increment.CutMetric

@[expose] public section

/-! A cut can realize any prescribed phase within bounded distance of a
prescribed normal coordinate on the unscaled axis. This is where taking
the supremum in the Kolmogorov distance is essential. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
open Height (sigma sigma_pos)
noncomputable section

variable {p : ℕ → Row}

def position (m : ℕ) (x : ℝ) := drift*m + sigma*x

lemma position_loc (m : ℕ) (x : ℝ) : position m (loc m x) = x := by
  rw [position,loc,mul_div_cancel₀ _ sigma_pos.ne']
  ring

lemma coord_position (m : ℕ) (x : ℝ) : coord m (position m x) = unit m * x := by
  rw [coord,loc,position,add_sub_cancel_left,mul_div_cancel_left₀ _ sigma_pos.ne',
    unit,inv_mul_eq_div]

lemma center_mixed (p : ℕ → Row) (k n : ℕ) (x : ℝ) :
    mixed p k n (position (n+k) x) =
      integrate p k (fun v => clock n (x-value k v)) := by
  unfold mixed
  congr 1
  funext v
  rw [position,clock,value,loc,mul_sub,mul_div_cancel₀ _ sigma_pos.ne']
  push_cast
  congr 1
  ring

lemma match_mean {m : ℕ} (hm : 0 < m) (k : ℕ) (u z : ℝ) : ∃ x : ℝ,
    |unit m*x-z| ≤ 2*unit m ∧ phaseMean p k (x-(m:ℝ)/2) = phaseMean p k u := by
  obtain ⟨x,hx,ht⟩ := phase_select (√(m:ℝ)*z) (u+(m:ℝ)/2)
  have hs : 0 < √(m:ℝ) := by positivity
  refine ⟨x,?_,?_⟩
  · have h : unit m*x-z = unit m*(x-√(m:ℝ)*z) := by
      rw [mul_sub,unit,inv_mul_cancel_left₀ hs.ne']
    rw [h,abs_mul,abs_of_pos (unit_pos hm),mul_comm 2]
    exact mul_le_mul_of_nonneg_left hx (unit_pos hm).le
  unfold phaseMean
  congr 1
  funext v
  rw [phaseSum,phaseSum]
  have he := ht ((k:ℝ)/2-value k v-(m:ℝ)/2)
  rw [show x+((k:ℝ)/2-value k v-(m:ℝ)/2)=x-(m:ℝ)/2+((k:ℝ)/2-value k v) by ring,
    show u+(m:ℝ)/2+((k:ℝ)/2-value k v-(m:ℝ)/2)=u+((k:ℝ)/2-value k v) by ring] at he
  rw [he]

def deviationAt (p : ℕ → Row) (m : ℕ) := distance m (height p m)

end
end Energy.Increment.Grid
