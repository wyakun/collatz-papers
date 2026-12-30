module

public import Energy.Increment.Rate
public import Energy.Adic.Haar

@[expose] public section

/-! Identifying both families of finite tests with Haar integrals.
The signed difference is taken before multiplication and projection. -/

namespace Energy.Adic
open Edge Increment MeasureTheory Real
noncomputable section

def squareDiff (n : ℕ) (z : ℤ_[3]) := (layer (n+1) z - layer n z)^2

lemma read_wave (n : ℕ) : squareDiff n = read (n+1) (wave n) := by
  funext z
  simp only [squareDiff,layer,read,wave,rowDiff,read_stable (rho_periodic n) n.le_succ z]

lemma square_total (n : ℕ) : (∫ z, squareDiff n z ∂haar) = increment n := by
  rw [read_wave,integral_read,wave_mean]

lemma wave_test (d m : ℕ) {f : Row} (h : Level m f) :
    (∫ z, squareDiff (d+m) z * read m f z ∂haar) / increment (d+m) =
      rowMean m (fun i => weight d m i * f i) := by
  have he : (fun z => squareDiff (d+m) z * read m f z) =
      read (d+m+1) (fun i => f i * wave (d+m) i) := by
    funext z
    simp only [read_wave,read,read_stable h (by omega : m ≤ d+m+1) z]
    ring
  rw [he,integral_read,coarse_test _ h,div_eq_inv_mul,← mean_mul]
  congr 1
  funext i
  unfold weight unscaled
  ring

theorem wave_statistic (d m : ℕ) (f : ℝ → ℝ) :
    (∫ z, squareDiff (d+m) z * f (loc m (log (layer m z))) ∂haar) /
      increment (d+m) = statistic (weight d) m f := by
  have h : Level m (fun i => f (Increment.value m i)) := by
    intro i
    simp only [Increment.value,rho_periodic m i]
  exact wave_test d m h

theorem tilt_statistic (m : ℕ) (f : ℝ → ℝ) :
    (∫ z, read m (tilt m) z * f (loc m (log (layer m z))) ∂haar) =
      statistic tilt m f :=
  integral_read m (fun i => tilt m i * f (Increment.value m i))

theorem wave_cut (d m : ℕ) (x : ℝ) :
    (∫ z, if exp x < layer m z then squareDiff (d+m) z else 0 ∂haar) /
      increment (d+m) = waveTail d m x := by
  have he : (fun z => if exp x < layer m z then squareDiff (d+m) z else 0) =
      fun z => squareDiff (d+m) z * read m (cut m x) z := by
    funext z
    change (if exp x < layer m z then squareDiff (d+m) z else 0) =
      squareDiff (d+m) z * (if exp x < layer m z then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero]
  rw [he,wave_test d m (cut_level m x),tail_eq]
  congr 1
  funext i
  exact mul_comm _ _

theorem tilt_cut (m : ℕ) (x : ℝ) :
    (∫ z, if exp x < layer m z then read m (tilt m) z else 0 ∂haar) =
      tiltedTail m x :=
  integral_read m (fun i => if exp x < rho m i then tilt m i else 0)

end
end Energy.Adic
