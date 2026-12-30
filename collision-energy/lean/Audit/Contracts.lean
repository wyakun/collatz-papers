import Energy

/-! Independent restatements of the normalizations and key conclusions.
These are tests for changes in the public interface. No proofs are imported
from this file by the article. -/

open scoped ENNReal Energy.Adic
open Energy Energy.Height MeasureTheory Filter Topology Finset Real

-- The infinite law and the finite offset.
example : ProbabilityTheory.iIndepFun
    (fun (i : ℕ) (w : ℕ → ℕ) => w i) Adic.gaps := Adic.iid_gaps.1

example (i e : ℕ) : Adic.gaps {w | w i = e} =
    if e = 0 then 0 else (2:ℝ≥0∞)⁻¹ ^ e := Adic.iid_gaps.2 i e

example (w : ℕ → ℕ) : HasSum (fun j : ℕ => (3:ℤ_[3])^j *
    (2:ℤ_[3]).inv ^ (∑ i ∈ range (j+1), w i)) (Adic.offset w) := Adic.offset_hasSum w

example : Adic.gaps.map Adic.offset = Adic.haar.withDensity
    (fun x => ENNReal.ofReal (Adic.density x)) := Adic.offset_density

example (n : ℕ) : (Adic.gaps.map Adic.offset).map (PadicInt.toZModPow n) =
    (TaoCollatz.syracZ n).toMeasure := Adic.offset_law n

example (n : ℕ) (x : ZMod (3^n)) :
    ((TaoCollatz.syracZ n) x).toReal = rho n x.val / 3^n := prob_syracZ n x

example (d v : ℕ) : (∫ z in Adic.cylinder d v, Adic.density z ∂Adic.haar) =
    rho d v / 3^d := Adic.density_cylinder verified_mixing d v

example : ∀ᵐ x ∂Adic.haar, Tendsto (fun n => rho n (Adic.value n x)) atTop
    (𝓝 (Adic.density x)) := Adic.layer_limit verified_mixing

example : Rapid (fun n => ∫ z, |Adic.density z - Adic.layer n z| ∂Adic.haar) :=
  Adic.l1_rapid verified_mixing

example (n : ℕ) (f : ℕ → ℝ) : rowMean n f =
    (∑ v ∈ range (3^n), f v) / 3^n := rfl

example (n m : ℕ) (f : ℕ → ℝ) (v : ℕ) : coarse n m f v =
    rowMean n (fun i => if i % 3^m = v % 3^m then f i else 0) * 3^m := rfl

example (n : ℕ) : collision n = rowMean n (fun v => rho n v ^ 2) := rfl
example (n : ℕ) : increment n = collision (n+1) - collision n := rfl
example (n : ℕ) : increment n =
    rowMean (n+1) (fun v => (rho (n+1) v - rho n v)^2) := increment_diff n

example (n : ℕ) : (∑ ξ, ‖fourier n ξ‖^2) = collision n := full_parseval n
example (n : ℕ) :
    ∑ ξ ∈ univ.filter (fun ξ : ZMod (3^(n+1)) => ¬ 3 ∣ ξ.val), ‖fourier (n+1) ξ‖^2 =
      increment n := primitive_parseval n

-- Mixing, the signed and unsigned products, and the slope.
example : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |rowMean (n+1) (fun x => |rho (n+1) x - rho n x|)| * ((n:ℝ)+1)^k ≤ C :=
  verified_mixing

example (n : ℕ) : Step (1/2) (rho n) (rho (n+1)) := rho_step n
example (n : ℕ) : Step (1/4) (tilt n) (tilt (n+1)) := tilt_step n
example (n v : ℕ) : off n v = (2/3)*send (1/4) n
    (fun x => rho n x * rho (n+1) (3*x+1)) v := off_eq n v

example (n v : ℕ) : HasSum (fun i => ∑' j, if i = j then 0 else
    part n v i * part n v j) (rho (n+1) v ^ 2 - send (1/4) n (densitySq n) v) :=
  off_ordered n v

example : ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
    rowMean n (fun i => (rho n i * rho (n+1) (3*i+1)) ^ (1+δ)) ≤ B := Results.moments

example : 0 < slope := Results.slope_formula.1
example : slope = (2/3) * ∫ x, Adic.density x * Adic.density (3*x+1) ∂Adic.haar :=
  Results.slope_formula.2.2.2.2.1

example : slope = 2 * (log 3 - (4/3)*log 2) * kappa := Results.slope_formula.2.1
example : intercept = 1 + ∑' j, (increment j - slope) := rfl
example : Summable (fun j => |increment j - slope|) := Results.scalar_expansion.2.2.1
example : Rapid (fun n => increment n - slope) := Results.scalar_expansion.1
example : Rapid (fun n => collision n - (slope*n + intercept)) := Results.scalar_expansion.2.1
example : Rapid (fun n => primitiveEnergy n - slope) := Results.primitive_expansion

-- Arbitrary retained depth and the two experiments.
example : Rapid transportError ∧ Rapid projectionError :=
  ⟨Results.square_transport.1,Results.square_transport.2.1⟩

example (d m : ℕ) : gap (d+1+m) (wave (d+m))
    (walk (1/4) (d+1) m (wave d)) ≤ transportError d :=
  (Results.square_transport.2.2 d m).1

example (d m : ℕ) : gap m (coarse (d+m+1) m (wave (d+m)))
    (fun v => slope * tilt m v) ≤ projectionError d :=
  (Results.square_transport.2.2 d m).2

example (m v : ℕ) : localConstant m v = rho m v ^ 2 + ∑' j,
    (coarse (j+m+1) m (wave (j+m)) v - slope*tilt m v) := rfl

example (m : ℕ) : rowMean m (localConstant m) = slope*m + intercept :=
  (Results.local_expansion.2 m).1

example (m d : ℕ) : gap m (coarse (d+m) m (densitySq (d+m)))
    (fun v => (d:ℝ)*slope*tilt m v + localConstant m v) ≤ tail projectionError d :=
  (Results.local_expansion.2 m).2.2.2 d

example (n : ℕ) : Adic.copies.real (Adic.agree n) = collision n / 3^n :=
  Adic.agree_mass n

example (n : ℕ) : Adic.copies (Adic.identical n) = ((3:ℝ≥0∞)^n)⁻¹ :=
  Adic.identical_mass n

example (e : ℕ) : (Adic.tiltedGap (e+1)).toReal = 3/4^(e+1) := by
  simp [Adic.tilted_apply, Adic.weight]

example (n : ℕ) : (ProbabilityTheory.cond Adic.copies (Adic.identical n)).map
    (fun w => Adic.first n w.1) = (Adic.tiltedGap.iid n).toMeasure :=
  Adic.conditional_list n

example (m d : ℕ) :
    (∑ z : ZMod (3^m), |(ProbabilityTheory.cond Adic.copies (Adic.agree (d+m))).real
      (Adic.hit m {z.val}) - (ProbabilityTheory.cond Adic.copies (Adic.identical (d+m))).real
        (Adic.hit m {z.val})|) / 2 = totalVariation m d := Adic.comparison m d

example (m d : ℕ) : totalVariation m d =
    rowMean m (fun v => |observed m d v / collision (d+m) - tilt m v|) / 2 := rfl

example (H : ℝ) (m : ℕ) : overlap H m =
    rowMean m (fun v => min (rho m v ^ 2) (H*tilt m v)) := rfl

example {s : ℝ} (hs : 0 < s) : Overlap.rate s = 3^(2*s-1) / ((4:ℝ)^s-1) :=
  Overlap.rate_formula hs

example : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
    |collision (d+m)*totalVariation m d - (collision m - overlapLimit (collision m))| *
    (log m)^k ≤ C := Results.projection_expansion.1

example : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
    |slope * ((m:ℝ) - (d+m:ℕ)*totalVariation m d) - overlapLimit (collision m)
      + intercept*(1-(m:ℝ)/(d+m:ℕ))| * (log m)^k ≤ C := Results.projection_expansion.2

-- Clipping, strict upper sets and the two endpoint constants.
example : Tendsto (fun t : ℝ => t^2 * Adic.haar.real {x | t < Adic.density x})
    atTop (𝓝 kappa) := Results.critical_law.2.1

example : Tendsto (fun t => (∫ z, min (Adic.density z ^ 2) (t^2) ∂Adic.haar) -
    2*kappa*log t) atTop (𝓝 finitePart) := Results.critical_law.2.2.1

example : Tendsto (fun t => (∫ z in {z | Adic.density z ≤ t}, Adic.density z ^ 2 ∂Adic.haar) -
    2*kappa*log t) atTop (𝓝 (finitePart-kappa)) := Results.critical_law.2.2.2

example (n : ℕ) (x : ℝ) :
    excess n x = rowMean n (fun i => max (rho n i ^ 2 - (exp x)^2) 0) :=
  excess_eq n x

example (n : ℕ) (x : ℝ) : above n x = excess n x + (exp x)^2 *
    rowMean n (fun i => if exp x < rho n i then 1 else 0) := above_eq n x

example : sigma = 2 * log 2 / 3 := rfl
example : alpha = slope / drift := rfl
example (y : ℝ) : Gaussian.upper y =
    (∫ t in Set.Ioi y, Real.exp (-(1/2)*t^2)) / √(2*π) := by
  rw [Gaussian.upper,Gaussian.area,neg_neg]
  rfl

example (y : ℝ) : Gaussian.psi y =
    (∫ t in Set.Ioi y, (t-y)*Real.exp (-(1/2)*t^2)) / √(2*π) :=
  Gaussian.psi_int y

example (β x : ℝ) (n : ℕ) :
    let y := (x-drift*n)/(sigma*√(n:ℝ))
    let A := alpha*sigma
    Edge.profile β n x = A*√(n:ℝ)*Gaussian.psi y + β*Gaussian.upper y -
      (5*A/12)*(y*Gaussian.pdf y) := by
  dsimp only
  rw [Edge.profile,Edge.coord_eq,width,Gaussian.bias,Gaussian.hermite,Edge.amplitude]
  ring

example : Edge.base = intercept - finitePart := rfl
example : Edge.edgeConstant = intercept - (finitePart-kappa) := by
  rw [Edge.edgeConstant,Edge.base]; ring

example : ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x ≥ X,
    |excess n x - Edge.profile (intercept - finitePart) n x| ≤ ε := Results.edge_laws.1

example : ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x ≥ X,
    |(exp x)^2 * exceed n (exp x) - kappa * Gaussian.upper (Edge.coord n x)| ≤ ε :=
  Results.edge_laws.2.1

example : ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x ≥ X,
    |above n x - Edge.profile (intercept - finitePart + kappa) n x| ≤ ε :=
  Results.edge_laws.2.2

example (n : ℕ) (t : ℝ) : (ProbabilityTheory.cond Adic.copies (Adic.agree n)).real
    {w | log (Adic.layer n (Adic.offset w.1)) / n ≤ t} = logCDF n t :=
  Adic.conditional_cdf n t

example (n : ℕ) : logDistance n =
    ⨆ t : ℝ, |logCDF n t - min (max t 0) drift / drift| := rfl

example : Tendsto (fun n : ℕ => (n:ℝ) * (logDistance n -
    sigma / (drift * √(2*π)) / √(n:ℝ))) atTop
    (𝓝 ((intercept - (finitePart-kappa))/(2*slope))) := Results.kolmogorov_law.2

-- A single increment, every coarser cut, and its limiting law.
open Energy.Increment

example (d m v : ℕ) :
    coarse (d+m+1) m (fun i => (rho (d+m+1) i - rho (d+m) i)^2) v ≤
      (collision (d+1) - collision d) * rho m v ^ 2 :=
  unscaled_bound d m v

example (d m : ℕ) : rowMean m (weight d m) = 1 := weight_mean d m

example (d m : ℕ) (x : ℝ) :
    waveTail d m x = (∫ z, if exp x < Adic.layer m z then
      (Adic.layer (d+m+1) z - Adic.layer (d+m) z)^2 else 0 ∂Adic.haar) /
      (collision (d+m+1) - collision (d+m)) := (Adic.wave_cut d m x).symm

example (m : ℕ) (x : ℝ) : tiltedTail m x =
    ∫ z, if exp x < Adic.layer m z then Adic.read m (tilt m) z else 0 ∂Adic.haar :=
  (Adic.tilt_cut m x).symm

example (d m : ℕ) (f : ℝ → ℝ) :
    statistic (weight d) m f = (∫ z,
      (Adic.layer (d+m+1) z - Adic.layer (d+m) z)^2 *
        f ((log (Adic.layer m z) - drift*m)/sigma) ∂Adic.haar) / increment (d+m) :=
  (Adic.wave_statistic d m f).symm

example (m : ℕ) (x : ℝ) :
    Tendsto (fun d => waveTail d m x) atTop (𝓝 (tiltedTail m x)) :=
  tail_limit verified_mixing Results.moments m x

example (m : ℕ) (p : ℝ → ℝ) :
    Increment.Grid.distance m p = ⨆ x : ℝ,
      |p x - Gaussian.upper ((x-drift*m)/(sigma*√(m:ℝ)))| := by
  simp only [Increment.Grid.distance,Edge.coord_eq,width]

open Energy.Increment.Grid (peak phaseMean limitPeak)

example (p : ℕ → Row) (k : ℕ) (u : ℝ) : phaseMean p k u =
    statistic p k (fun z => z+(3/2)*Int.fract ((u+((k:ℝ)/2-z))/(3/2))) := rfl

example (p : ℕ → Row) (k : ℕ) : peak p k =
    ⨆ q : ℝ × ℝ, |Gaussian.pdf q.2 * (phaseMean p k q.1 - 1/3 - (5/12)*q.2^2)| := by
  simp only [Grid.peak,Grid.profileAt,Grid.lead_eq]

example : ∃ e : ℕ → ℝ, Rapid e ∧ ∀ p, Family p →
    Summable (fun k => peak p (k+1) - peak p k) ∧
    ∀ k, |peak p k - limitPeak p| ≤ e k := Results.lattice_constant.1

example : Rapid (fun d => limitPeak (weight d) - limitPeak tilt) :=
  Results.lattice_constant.2.1

example : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p →
    5*Gaussian.pdf 0/(6*(1+exp 1)) ≤ limitPeak p ∧ limitPeak p ≤ C :=
  Results.lattice_constant.2.2.2

example :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      |Increment.Grid.distance m (tiltedTail m) - limitPeak tilt / √(m:ℝ)| ≤ C/m ∧
      ∀ d : ℕ, |Increment.Grid.distance m (waveTail d m) -
        limitPeak (weight d) / √(m:ℝ)| ≤ C/m :=
  Results.increment_gaussian

example (p : ℕ → Row) : Family p ↔ p = tilt ∨ ∃ d, p = weight d := Iff.rfl

example : ∃ e : ℕ → ℝ, Rapid e ∧ ∀ p : ℕ → Row, Family p →
    Summable (fun j => statistic p (j+1) id - statistic p j id) ∧
    ∀ m, |statistic p m id - shift p| ≤ e m := Results.increment_center.1

example : Rapid (fun d => shift (weight d) - shift tilt) := Results.increment_center.2

example (x : ℝ) : Gaussian.h₁ x = (1-x^2)*Gaussian.pdf x := by
  unfold Gaussian.h₁ Gaussian.hermite
  ring

example : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ → Row, Family p → ∀ m M : ℕ,
    0 < m → 2*m ≤ M → ∀ w : ℝ,
      |statistic p m (fun z => Gaussian.upper ((√((M-m:ℕ):ℝ))⁻¹*(w+z))) -
        (Gaussian.upper ((√(M:ℝ))⁻¹*w) -
          (√(M:ℝ))⁻¹*Gaussian.pdf ((√(M:ℝ))⁻¹*w)*shift p -
          (5/12)*m*((√(M:ℝ))⁻¹)^3*Gaussian.h₁ ((√(M:ℝ))⁻¹*w))| ≤ C/m :=
  Results.increment_smoothing

-- Lattice correction and one-sided Kolmogorov distances.
open Energy.Increment.Grid (phase fromLeft fromRight sidePeak sideLimit directed)

example : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ x y : ℝ, y = (√(n:ℝ))⁻¹*x →
    |(∑' j : ℕ, nb n j * (if x < (n:ℝ)/2-3/2*j then 1 else 0)) - Gaussian.upper y -
      (√(n:ℝ))⁻¹ * (Gaussian.pdf y * ((3/2)*Int.fract ((x-n/2)/(3/2))-1/3-5/12*y^2))|
        ≤ C/n := Grid.lattice_tail

example (p : ℕ → Row) (k i : ℕ) :
    fromLeft p k i = statistic p k (fun z => z+3/2-phase (z-value k i)) := rfl

example (p : ℕ → Row) (k i : ℕ) :
    fromRight p k i = statistic p k (fun z => z+phase (value k i-z)) := by
  unfold fromRight Grid.phaseMean Grid.integrate statistic Grid.phaseSum
  simp only [show ∀ z, value k i-(k:ℝ)/2+(k/2-z) = value k i-z by intro z; ring]

example (p : ℕ → Row) (k : ℕ) (s : ℝ) : sidePeak p k s =
    ⨆ q : ℝ × ℝ, max 0 (s*(Gaussian.pdf q.2 * (phaseMean p k q.1 - 1/3 - 5/12*q.2^2))) := by
  simp only [sidePeak,Grid.profileAt,Grid.lead_eq]

example (p : ℕ → Row) (hp : Family p) (k : ℕ) :
    ∃ i < 3^k, ∃ j < 3^k, 0 < p k i ∧ 0 < p k j ∧
      (∀ v < 3^k, fromLeft p k v ≤ fromLeft p k i ∧ fromRight p k j ≤ fromRight p k v) ∧
      sidePeak p k 1 = Gaussian.pdf 0 * max 0 (fromLeft p k i - 1/3) ∧
      sidePeak p k (-1) = Gaussian.pdf 0 *
        (let c := 1/3-fromRight p k j
         let w := max 0 (1-6*c/5)
         exp (-w)*(c+5/6*w)) := by
  obtain ⟨i,hi,j,hj,pi,pj,h,_,_,hpos,hneg,_⟩ := Results.increment_coefficients hp k
  exact ⟨i,hi,j,hj,pi,pj,h,hpos,hneg⟩

example (m : ℕ) (f : ℝ → ℝ) (s : ℝ) : directed m f s =
    ⨆ x : ℝ, max 0 (s*(f x - Gaussian.upper ((x-drift*m)/(sigma*√(m:ℝ))))) := by
  simp only [directed,Edge.coord_eq,width]

example : ∃ e : ℕ → ℝ, Rapid e ∧ ∀ p, Family p → ∀ s : ℝ, |s| = 1 →
    Summable (fun k => sidePeak p (k+1) s - sidePeak p k s) ∧
    ∀ k, |sidePeak p k s - sideLimit p s| ≤ e k := Results.increment_sides.1

example : ∀ s : ℝ, |s| = 1 → Rapid (fun d => sideLimit (weight d) s - sideLimit tilt s) :=
  Results.increment_sides.2.1

example : ∀ p, Family p → limitPeak p = max (sideLimit p 1) (sideLimit p (-1)) :=
  Results.increment_sides.2.2.1

example : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| = 1 → ∀ m : ℕ, 0 < m →
    |directed m (tiltedTail m) s - sideLimit tilt s / √(m:ℝ)| ≤ C/m ∧
    ∀ d : ℕ, |directed m (waveTail d m) s - sideLimit (weight d) s / √(m:ℝ)| ≤ C/m :=
  Results.increment_sides.2.2.2

example {p : ℕ → Row} (hp : Family p) :
    Gaussian.pdf 0 * (shift p+5/12) ≤ sideLimit p 1 ∧
    (1/12 < shift p → sideLimit p (-1) ≤ Gaussian.pdf 0 * (1/2) ∧
      sideLimit p (-1) < sideLimit p 1 ∧ limitPeak p = sideLimit p 1) :=
  Results.increment_sign hp

example : Monotone (fun k => statistic tilt k id) ∧ 4/5 < shift tilt ∧
    (∀ᶠ d in atTop, 4/5 < shift (weight d)) ∧ Gaussian.pdf 0 * (73/60) < sideLimit tilt 1 :=
  Results.tilted_shift

example {c : ℝ} (hc : 1/12 < c) :
    ∀ᶠ m : ℕ in atTop,
      (c ≤ shift tilt → directed m (tiltedTail m) (-1) < directed m (tiltedTail m) 1) ∧
      ∀ d : ℕ, c ≤ shift (weight d) →
        directed m (waveTail d m) (-1) < directed m (waveTail d m) 1 :=
  Results.increment_direction hc

-- Geometric gap conventions and the scope of the density implications.
example (θ : ℝ) (n : ℕ) :
    Entropy.row θ n = walk (1-θ) 0 n (fun _ => 1) := rfl

example {θ : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (j v : ℕ) :
    HasSum (fun i : ℕ => 3 * (θ * (1-θ)^i) * branch (Entropy.row θ j) (2^i*v))
      (Entropy.row θ (j+1) v) := Entropy.row_series hθ j v

example (θ : ℝ) : Entropy.HasDensity θ ↔
    ∃ f : ℤ_[3] → ℝ, Integrable f Adic.haar ∧ ∀ n v,
      (∫ x in Adic.cylinder n v, f x ∂Adic.haar) =
      walk (1-θ) 0 n (fun _ => 1) v / 3^n := Iff.rfl

example : Entropy.HasDensity (1/2) := Entropy.half_density

-- Geometric gaps at every parameter, including the one external application.
example {θ : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    ProbabilityTheory.iIndepFun (fun (i : ℕ) (w : ℕ → ℕ) => w i) (Entropy.productGaps hθ) ∧
      (∀ i : ℕ, (Entropy.productGaps hθ).real {w | w i = 0} = 0) ∧
      ∀ i j : ℕ, (Entropy.productGaps hθ).real {w | w i = j+1} = θ*(1-θ)^j := by
  obtain ⟨hi,h⟩ := Entropy.geometric_gaps hθ
  exact ⟨hi,fun i => by simp [h],fun i j => by simp [h]⟩

example {θ : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    IsProbabilityMeasure ((Entropy.productGaps hθ).map Adic.offset) :=
  Entropy.law_probability hθ

example {θ : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (n v : ℕ) :
    ((Entropy.productGaps hθ).map Adic.offset).real (Adic.cylinder n v) =
      walk (1-θ) 0 n (fun _ => 1) v / 3^n := Entropy.law_cylinder hθ n v

example {θ : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    Entropy.HasDensity θ ↔ (Entropy.productGaps hθ).map Adic.offset ≪ Adic.haar :=
  Entropy.density_iff hθ

example (hθ : (110539/200000:ℝ) ∈ Set.Ioo (0:ℝ) 1)
    (h : (Entropy.productGaps hθ).map Adic.offset ≪ Adic.haar) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      603949/100000 < ((m:ℝ) - n*totalVariation m (n-m)) / log m :=
  Results.density_example ((Entropy.density_iff hθ).mpr h)

example {θ : ℝ} (hf : Entropy.HasDensity θ) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ n ≥ k,
      rowMean n (fun v => |Entropy.row θ k v - Entropy.row θ n v|) ≤ ε :=
  Entropy.regular_of_density hf

example (θ : ℝ) : Entropy.divergence θ =
    log (4*θ/3) + (1-θ)/θ * log (4*(1-θ)) := rfl

example : ∃! t : ℝ, t ∈ Set.Ioo (1/2:ℝ) (3/4) ∧
    -log t - (1-t)/t * log (1-t) = log 3 := Results.entropy_threshold.1

example (t : ℝ) : Entropy.FromBelow t ↔
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
      ∀ i, u i ∈ Set.Ioo (0:ℝ) t ∧ Entropy.HasDensity (u i) := Iff.rfl

example (t : ℝ) (h : Entropy.Critical t) :
    (6090897679/10^10:ℝ) < t ∧ t < 6090897680/10^10 ∧
      12692714/10^6 < 1/Entropy.divergence t ∧ 1/Entropy.divergence t < 12692715/10^6 :=
  ⟨(Entropy.critical_bracket h).1,(Entropy.critical_bracket h).2,Entropy.critical_cost h⟩

example (θ b : ℝ) (ht : 0 < θ) (hu : θ < 3/4) (hf : Entropy.HasDensity θ)
    (hb : Entropy.divergence θ < b) :
    (∃ B : ℝ, ∀ᶠ H : ℝ in atTop, slope * (log H/b) - B ≤ overlapLimit H) ∧
      (∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, log m/b - B ≤
        (m:ℝ) - (d+m:ℕ)*totalVariation m d) :=
  Results.entropy_lower ⟨ht,hu⟩ hf hb

example (t b : ℝ) (h : Entropy.Critical t) (hb : 0 < b) (hu : b < Entropy.divergence t) :
    (∃ B : ℝ, ∀ᶠ H : ℝ in atTop, overlapLimit H ≤ slope * (log H/b) + B) ∧
      (∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
        (m:ℝ) - (d+m:ℕ)*totalVariation m d ≤ log m/b + B) :=
  Results.entropy_upper h hb hu

example (t : ℝ) (h : Entropy.Critical t) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 t))
    (hf : ∀ i, u i ∈ Set.Ioo (0:ℝ) t ∧ Entropy.HasDensity (u i)) :
    Tendsto (fun H => overlapLimit H / log H) atTop (𝓝 (slope / Entropy.divergence t)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      |((m:ℝ) - n*totalVariation m (n-m)) / log m - 1 / Entropy.divergence t| < ε :=
  Results.entropy_limits h ⟨u,hu,hf⟩

example : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
    ((m:ℝ) - n*totalVariation m (n-m)) / log m < 12692715/10^6 := Results.entropy_ceiling

example (hf : Entropy.HasDensity (110539/200000)) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      603949/100000 < ((m:ℝ) - n*totalVariation m (n-m)) / log m :=
  Results.density_example hf

-- The critical multiplier and both uniform bounds in Theorem 6.2.
example (t : ℝ) : Front.exponent t = -log (1-t) / log 4 := rfl

example (t : ℝ) (h : Entropy.Critical t) :
    2/3 < Front.exponent t ∧ Front.exponent t < 1 := Front.exponent_range h

example (t : ℝ) (j : ℕ) : Front.scaleAt t j =
    exp (Entropy.divergence t*j) * ((j:ℝ)+1)^(3/(2*Front.exponent t)) := by
  rw [Front.scaleAt,Real.exp_add,rpow_def_of_pos (by positivity : (0:ℝ)<j+1),
    mul_comm (log _),Front.correction]

example (t H : ℝ) : Front.center t H =
    (log H - (3/(2*Front.exponent t))*log (log H))/Entropy.divergence t := rfl

example (t : ℝ) (h : Entropy.Critical t) :
    ∃ B : ℝ, 0 < B ∧ ∀ (j : ℕ) (z : ℝ), 0 ≤ z →
      rowMean j (fun v => min 1 (Front.scaleAt t j * (4:ℝ)^(-z) * tilt j v)) ≤
        B*(1+z)*(4:ℝ)^(-Front.exponent t*z) := by
  obtain ⟨B,hB,hb⟩ := Results.tilted_cutoff h
  refine ⟨B,hB,fun j z hz => ?_⟩
  have hl : 0 < log 4 := log_pos (by norm_num)
  have he : log 4 * (-Front.exponent t*z) = -Front.speed t*z := by
    rw [Front.exponent]
    field_simp
  simp_rw [rpow_def_of_pos (by norm_num : (0:ℝ)<4),he,mul_neg,neg_mul]
  simpa only [neg_mul] using hb j z hz

example (t p : ℝ) (h : Entropy.Critical t) (hp : 0 < p) (hu : p < Front.exponent t) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ,
      rowMean j (fun v => (Front.scaleAt t j * tilt j v)^p) ≤ B := by
  obtain ⟨B,hB,hb⟩ := Results.tilted_moments h hp hu
  refine ⟨B,hB,fun j => ?_⟩
  simp_rw [mul_rpow (Front.scaleAt_pos t j).le (tilt_nonneg j _),mean_mul]
  exact hb j

example (t : ℝ) (h : Entropy.Critical t) :
    ∃ C : ℝ, (∀ H : ℝ, 1 < H → overlapLimit H ≤ slope * Front.center t H + C) ∧
      ∀ m n : ℕ, 2 ≤ m → m ≤ n → (m:ℝ) - n*totalVariation m (n-m) ≤ Front.center t m + C := by
  obtain ⟨⟨A,hA⟩,B,hB⟩ := Results.logarithmic_upper h
  exact ⟨max A B,
    fun H hH => (hA H hH).trans (by gcongr;exact le_max_left _ _),
    fun m n hm hn => (hB m n hm hn).trans (by gcongr;exact le_max_right _ _)⟩
