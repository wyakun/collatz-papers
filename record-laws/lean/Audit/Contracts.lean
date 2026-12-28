module

import Weights

/-!
# Mathematical interfaces

Check the definitions against the conventions in the article. These examples
also typecheck the conclusions with just the indicated arguments. They do
not produce the finite table or prove either external Diophantine theorem.
-/

noncomputable section

open Collatz Collatz.B2 Collatz.Histories Collatz.Weights Collatz.Rates
open Collatz.Squares.Distances
open Finset Function Filter Real Classical MeasureTheory
open scoped Topology ENNReal

section Conventions

variable {x y n k S i r : ℕ} {s c q a t b Y : ℝ}

-- Actual maps and least starts.
example : T x = if x%2 = 0 then x/2 else (3*x+1)/2 := rfl
example : U x = ordCompl[2] (3*x+1) := rfl
example : dur n x = (itinerary n x).sum := rfl
example : bias n x = (U^[n] x:ℝ) - 3^n/2^dur n x*x := rfl
example (hy : y%2=1) : IsGreatest {z | ∃ x k, x%2=1 ∧ k ≤ n ∧
    U^[k] x = y ∧ bias k x = z} (table n y) := (maxima hy n).1
example : Win n x ↔ x%2=1 ∧ bias n x = table n (U^[n] x) ∧
    table (n-1) (U^[n] x) < bias n x := Iff.rfl
example : x ∈ labels n ↔ Win n x ∧ x < 2^(dur n x+1) := displayed_iff
example : fresh n = labels (n+1) \ labels n := rfl
example : jump n y = table n y - table (n-1) y := rfl
example : Histories.margin n x = if Win n x then
    jump n (U^[n] x)/(3^n/2^dur n x) else 0 := rfl
example : score n x = log (1 + Histories.margin n x / x) := record_score n x
example : mass n x = if x ∈ labels n then score n x else 0 := rfl
example : occurs x ↔ ∃ n, x ∈ labels n := Iff.rfl
example : IsGreatest (Set.range fun n => mass n x) (Weights.peak x) := peak_greatest x
example (hy : 0 < Y) : x ∈ heavy Y ↔ 1/Y ≤ Weights.peak x := heavy_iff hy
example : invLabel s x = if occurs x then (x:ℝ)^(-s) else 0 := rfl
example : topLabel s x = Weights.peak x ^ s := rfl
example (f : ℕ → ℝ) : seriesTail f Y = ∑' x : ℕ, if Y < x then f x else 0 := rfl

-- Weights, thresholds and the completed odd return.
example : Rates.slope = log 2 / log 3 := rfl
example : theta = -(Rates.slope*log Rates.slope +
    (1-Rates.slope)*log (1-Rates.slope))/log 2 := rfl
example : p = (log Rates.slope-log (1-Rates.slope))/log 3 := rfl
example : critical = -log (1-Rates.slope)/log 2 := rfl
example : critical = theta + p := critical_eq
example : price s = exp (-s*log 2) := rfl
example : orderAt s n = exp ((theta-s)*log 3*n) * (1/(√(n+1:ℝ))^3) := rfl
example : orderAt 1 n = ((3:ℝ)^(theta-1))^n * Bridge.decay n := order_one n
example : Z s c n = ∑ x ∈ labels n with c ≤ Histories.margin n x,
    price s ^ dur n x := rfl
example : Z s 0 n = ∑ x ∈ labels n, price s ^ dur n x := by rw [Z, selected_zero]
example : admitted s (n+1) = ∑ x ∈ fresh n, score (n+1) x ^ s := rfl
example : inverse s (n+1) = ∑ x ∈ fresh n, (x:ℝ)^(-s) := rfl
example : model s n = if s < critical then orderAt s n else
    if s = critical then (√(n+1:ℝ))⁻¹ / ((2:ℝ)^critical-1)^n
    else 1/((2:ℝ)^s-1)^n := rfl
example (f : ℕ → ℝ) : Law s f ↔ ∃ u l C : ℝ, 0 < u ∧ 0 < l ∧ 0 < C ∧ ∀ᶠ n in atTop,
    (l*f n ≤ Z s u n ∧ Z s u n ≤ Z s 0 n ∧ Z s 0 n ≤ C*f n) ∧
    (l*f n ≤ admitted s n ∧ admitted s n ≤ inverse s n ∧ inverse s n ≤ C*f n) := Iff.rfl
example (z : Ω) : z ∈ run n c ↔ ∃ S, B2.actual n c (takeBits S z) ∧ z S = true := Iff.rfl
example : remains c = ⋂ n, run (n+1) c := rfl
example (hq : Bias q) (hn : 0 < n) (hc : 0 ≤ c) :
    (coins hq).real (run n c) = q * survive q c n := run_mass hq hn hc
example (hn : 0 < n) (hc : 0 ≤ c) :
    survive (biasOf s) c n = ((2:ℝ)^s-1)^n * Z s c n := survive_Z s hn hc
example : pass r Y ↔ r < 3^13 ∧ r%3 ≠ 0 ∧ table 13 r < Y := Iff.rfl
example (w : Bits S) : test r Y w ↔ ∀ i ≤ S, pass (route r w i) (flow Y w i) := Iff.rfl
example (w : Bits S) : b ≤ dip w ↔ ∃ i ≤ S, level w i ≤ -b := dip_iff w b
example : logGain n x = n*log 3-dur n x*log 2 := logGain_eq n x
example : moment a t n = ∑ x ∈ labels n, price theta ^ dur n x *
    exp (a*(log 3*dip (bits x (dur n x)))+t*max (logGain n x) 0) := rfl
end Conventions

section ExplicitInputs

example : Collatz.Separation.External.BLS =
    (∃ H₀ : ℕ, ∀ a b c : ℤ, H₀ < max a.natAbs b.natAbs →
      ((max a.natAbs b.natAbs : ℕ) : ℝ)^(-(4.116201:ℝ)) <
      |a*Real.log 2 + b*Real.log 3 + c|) := rfl

example : Collatz.Subspace.External.Schlickewei23 =
    (∀ r : ℕ, 0 < r → ∃ lines : Finset (ℤ × ℤ), ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x ≠ y →
     ∀ i j k l : ℕ, (2:ℤ)^i ∣ x → (3:ℤ)^j ∣ x → (2:ℤ)^k ∣ y → (3:ℤ)^l ∣ y →
      (|x| * |x-y|)^r * max |x| |y| ≤ ((2:ℤ)^i * 3^j * 2^k * 3^l)^r →
      ∃ w ∈ lines, w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1*x = w.2*y) := rfl

open Grid
variable (v : Grid.Table) (i k u a n y : ℕ)

example : Grid.Table = (Fin 1152 → Fin 354294 → Fin 300000000) := rfl
example : Grid.Certificate ↔ ∃ v : Grid.Table, Grid.Checked v := Iff.rfl
example : Grid.Checked v ↔
    (∀ i ∈ range 1152, ∀ r ∈ range (3^12), r%3 ≠ 0 →
      outlay v (i+1) r < 10^9 * readV v (i+1) r) ∧
    (∀ j ∈ range 128, ∀ r ∈ range (3^12), r%3 ≠ 0 →
      25 * mesh (1024+j) * bandSum v (1025+j) r + 29*512*10^9*10^8 ≤
      25 * mesh (1024+j) * 1584962499 * 10^8) :=
  ⟨fun h => ⟨h.gap,h.cap⟩,fun h => ⟨h.1,h.2⟩⟩
example : mesh i = (128 + i%128)*2^(i/128) := rfl
example : readV v i u = (v ⟨(i-1)%1152, Nat.mod_lt _ (by decide)⟩
    ⟨(u-1-u/3)%354294,Nat.mod_lt _ (by decide)⟩).val := rfl
example : half u = ((u+(u%2)*3^13)/2)%3^13 := rfl
example : target u k = half^[k+1] (3*u+1) := by rw [target, iterate_succ_apply]; rfl
example : pre 0 y = 0 := rfl
example : pre (n+1) y = (range (n+3)).sup fun k =>
    let a := k+1
    if 2^a*y%3 = 1 then (2^44+3*pre n (((2^a*y-1)/3)%3^n))/2^a else 0 := by
  rw [pre]; rfl
example (x y p z : ℕ) (hp : p ≠ 0) (hy : 0 < y) :
    ceilRoot x y p ≤ z ↔ x ≤ z^p*y := ceilRoot_iff hy hp
example : wall i = 3*mesh i+512 := rfl
example : divAt a = 512*2^a := rfl
example : coefficient i k = ceilRoot
    ((630929755*369070248^k)^84 * wall (i-1)^41)
    (((10^9)^k)^84 * (3*mesh (i-1))^41) 84 := rfl
example : tailWeight k = ceilRoot (369070248^k * 10^9) ((10^9)^k) 1 := rfl
example : tip i a = if 128*divAt a < wall i then
    ceilRoot ((25*wall i - 8*divAt a)*10^8) (25*wall i) 1 else 0 := rfl
example : boundAt v i u k =
    let a := k+1
    let y := target u k
    if pre 13 y * divAt a < wall i * 2^44 then
      max (tip i a) ((range 1152).sup fun j =>
        if mesh j*2^a < wall i ∧ wall (i-1) < mesh (j+1)*2^a
        then readV v (j+1) (y%3^12) else 0)
    else 0 := rfl
example : outlay v i u = ∑ k ∈ range 10, coefficient i k * boundAt v i u k := rfl
example : bandSum v i u = ∑ k ∈ range 9, tailWeight k *
    readV v (i-k*128) (half^[k] u % 3^12) := rfl
end ExplicitInputs

section Payload

open Grid

example : byteCount = 1632586752 := by decide
example (b : Bytes) (j : ℕ) : word b j = byte b (4*j) + 256 * (byte b (4*j+1) +
    256 * (byte b (4*j+2) + 256 * byte b (4*j+3))) := rfl
example (u : ℕ) : slot (residue u) = u := slot_residue u
example (r : ℕ) (hr : unit r) : residue (slot r) = r := residue_slot hr
example (v : Grid.Table) : decode (encode v) (encode_size v) = v := decode_encode v
example (i y a : ℕ) (h : a ≤ 10) : keep i y a ↔ pre 13 y * divAt a < wall i * 2^44 :=
  keep_iff _ _ h
example (i m : ℕ) (h : 1024 < i) :
    m ≤ allowable i ↔ 25*mesh (i-1)*m+29*512*den*Grid.val ≤ 25*mesh (i-1)*rhoN*Grid.val :=
  allowable_iff h m
example : (∃ b : Bytes, Direct b) ↔ Grid.Certificate := direct_equivalence
example (v : Grid.Table) (i r : ℕ) :
    outlay v i r < 6*den*Grid.val ∧ bandSum v i r < 6*den*Grid.val ∧ 6*den*Grid.val < 2^63 :=
  arithmetic_limits v i r
example (i : ℕ) : (∑ k ∈ range 10, coefficient i k) < 2 * den ∧
    (∑ k ∈ range 9, tailWeight k) < 2 * den := multiplier_bounds i

example : packetLength = 23177 := by decide
example (j : ℕ) : packetEntry j =
    if j < 23040 then
      if j%20 < 10 then coefficient (j/20+1) (j%20) else tip (j/20+1) (j%20-9)
    else if j < 23049 then tailWeight (j-23040) else allowable (1025+(j-23049)) := rfl
example (n i v : ℕ) (h : packetTest n i v = true) :
    ∀ j < n, v / 2^(64*j) % 2^64 = packetEntry (i+j) := by
  intro j hj
  rw [← atWord_eq]
  exact packet_correct h j hj

end Payload
section Traversal

open Grid
variable {n m i k r x y a : ℕ}

example (hm : 3*n ≤ m+1) (y : ℕ) :
    ∃ v : ℕ, (2:ℝ)^m * table n y = v :=
  Grid.table_nat hm y
example (hn : n ≤ 13) (y : ℕ) :
    (pre n y:ℝ) = (2:ℝ)^44 * table n y :=
  Grid.pre_exact hn y
example (hn : n ≤ 13) (y : ℕ) :
    pre n y = 4 * floorTable 42 n y :=
  Grid.replay_exact hn y
example (a : ℕ) (hx : x < 3^n) (hy : y < 3^(n+1)) :
    (halve n)^[a] (3*x+1) = y ↔ 2^a*y%3 = 1 ∧ prev y a % 3^n = x :=
  Grid.reverse_iff a hx hy
example (m : ℕ) (hy : y < 3^n) :
    reverseTable m n y = floorTable m n y :=
  Grid.reverse_eq m hy
example (i : ℕ) (hy : y < 3^13) (ha : a ≤ 10) :
    keep i y a ↔ reverseTable 42 13 y < wall i * (2^42/divAt a) :=
  Grid.reverse_keep i hy ha
example (hx : x < mod12) (hy : y < modulus) (hp : 0 < y) (k : ℕ) :
    target x k = y ↔ triple (k+1) y = 3*x :=
  Grid.reverse_edge hx hy hp k
example (x : ℕ) (h : x < modulus) :
    x%3 = 0 ∧ x%9 ≠ 0 ↔ ∃ r, unit r ∧ x = 3*r :=
  Grid.reverse_unit x h

end Traversal


section Results

variable {x n S r : ℕ} {q s c a b t R : ℝ}

-- The law near the transition and all three survival regimes have no certificate argument.
example : ∃ δ : ℝ, 0 < δ ∧ δ ≤ p/2 ∧ ∀ s : ℝ, critical-δ ≤ s →
    Law s (model s) ∧ JumpLaw s := joint_near
example (hs : critical < s) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun n => ((2:ℝ)^s-1)^n * Z s 0 n) atTop (𝓝 l) :=
  right_limit hs
example (hq : Bias q) (hlt : q < Rates.slope) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ c : ℝ, 0 ≤ c →
      survive q c n ≤ C * exp (-a*n) := negative_survival hq hlt
example : ∃ u l C : ℝ, 0 < u ∧ 0 < l ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    l*(rt n)⁻¹ ≤ survive Rates.slope u n ∧ survive Rates.slope u n ≤ survive Rates.slope 0 n ∧
    survive Rates.slope 0 n ≤ C*(rt n)⁻¹ := central_survival
example (hq : Bias q) (hgt : Rates.slope < q) :
    ∃ u : ℝ, 0 < u ∧ 0 < (coins hq).real (⋂ n, run (n+1) u)/q := positive_survival hq hgt
example (hs : 0 < s) (hn : 0 < n) (hc : 0 < c) :
    ((c/2)^s*price s/(1+price s))*Z s c (n+1) ≤ admitted s (n+1) ∧
    admitted s (n+1) ≤ inverse s (n+1) ∧
    inverse s (n+1) ≤ (1+(1-price s)⁻¹)*Z s 0 (n+1) :=
  ⟨admitted_lower hn hs hc,admitted_upper hs _,inverse_upper hn hs⟩
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ h : ℝ, 0 ≤ h →
    prob Rates.slope (live (1/4) h (n := n)) ≤ C * (1+log (1+h)) * (rt n)⁻¹ :=
  continuation
example (hn : 14 ≤ n) (ha : Starts.retained n c x) (hs : Starts.time n x = S) :
    ∀ i, 30 ≤ i → i ≤ S → pass (route (x%modulus) (bits x S) i) (flow 0 (bits x S) i) :=
  realized_start hn ha hs
example (hs : 0 < s) (ht : s < theta) :
    Tendsto (fun n => ∑' x, mass n x ^ s) atTop atTop := diverging_mass hs ht
example (hn : 0 < n) (D : ℝ) :
    bandJump D n = 2 * Energy.coefficient D n := band_ratio hn D
example (hs : 0 < s) :
    (∑ y ∈ rows n, (table n y-table (n-1) y)^s)/(3:ℝ)^n =
    (3:ℝ)^((s-1)*n) * ∑ x ∈ labels n, price s ^ dur n x * Histories.margin n x ^ s :=
  jump_factor hs n

-- One and only one finite input.
example (I : Grid.Certificate) :
    ∃ ε : ℝ, 0 < ε ∧ ε < theta ∧ ∀ s : ℝ, theta-ε ≤ s →
      Law s (model s) ∧ JumpLaw s := joint_laws I
example (I : Grid.Certificate) : Nonempty Barrier := barrier_exists I
example (g : Barrier) {H : ℝ} (hH : 1 ≤ H) :
    ∃ η : ℝ, 0 < η ∧ ∀ r x, pass r x →
      price theta * (g.F (child r true) ((3*x+1)/2) + g.F (child r false) (x/2)) +
        (if x ≤ H then η else 0) ≤ g.F r x := g.save H hH
example (I : Grid.Certificate) :
    ∃ (Ψ : ℕ → ℝ → ℝ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧ δ < 1 ∧
      ∀ r h, pass r h → (1 ≤ Ψ r h ∧ h ≤ Ψ r h ∧ Ψ r h ≤ C*h) ∧
        Summable (stopped Ψ r h) ∧ (∑' j, stopped Ψ r h j) ≤ δ*Ψ r h ∧
        ∀ j, stopped Ψ r h j ≤ C*Bridge.decay j*Ψ r h := crossing_kernel I
example (I : Grid.Certificate) :
    ∃ e : ℝ, 0 < e ∧ ∀ a : ℝ, 0 < a → a ≤ Weights.P →
      (∃ C : ℝ, 0 < C ∧ ∀ (m r : ℕ) (h y b : ℝ), 0 ≤ h →
        prob Rates.slope (event r h y b (n := m)) ≤ C*h*exp (a*y-e*b)*Bridge.decay m) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n S : ℕ, 14 ≤ n → 30 ≤ S → ∀ c b : ℝ,
        prob Rates.slope (plunged n c b (S := S)) ≤
          C*exp (a*distance n S-e*b)*Bridge.decay S) := terminal_laws I
example (I : Grid.Certificate) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < p →
      ∃ C : ℝ, 0 < C ∧ ∀ n, moment ε t n ≤ C * Bridge.decay n := all_moments I
example (I : Grid.Certificate) :
    ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      l*(Y^theta/(√(log Y))^3) ≤ ((heavy Y).card:ℝ) ∧
      (heavy Y).card ≤ (seen Y).card ∧
      ((seen Y).card:ℝ) ≤ C*(Y^theta/(√(log Y))^3) := label_count I
example (I : Grid.Certificate) (hs : 0 < s) :
    (Summable (invLabel s) ↔ theta ≤ s) ∧ (Summable (topLabel s) ↔ theta ≤ s) :=
  series_threshold I hs
example (I : Grid.Certificate) :
    ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      l*(√(log Y))⁻¹ ≤ seriesTail (topLabel theta) Y ∧
      seriesTail (topLabel theta) Y ≤ seriesTail (invLabel theta) Y ∧
      seriesTail (invLabel theta) Y ≤ C*(√(log Y))⁻¹ := critical_tails I
example (I : Grid.Certificate) (hs : theta ≤ s) :
    Tendsto (fun n => ∑' x, |mass n x - Histories.atom x| ^ s) atTop (𝓝 0) ∧
    Summable (fun n => ∑' x, |mass (n+1) x ^ s - mass n x ^ s|) :=
  ⟨mass_convergence I hs, power_variation I hs⟩
example (I : Grid.Certificate) :
    Summable (fun n => ∑ x ∈ symmDiff (labels n) (labels (n+1)), (x:ℝ)^(-theta)) ∧
    Tendsto (fun n => ∑' x, disagreement n x) atTop (𝓝 0) :=
  ⟨set_variation I,support_convergence I⟩

-- Whole period. The two number-theoretic inputs occur only in the loss argument.
example : births n = ∑ x ∈ fresh n, score (n+1) x := rfl
example : Weights.future n = ∑' j, births (j+n) := rfl
example : loss n = ∑ x ∈ labels n, (mass n x-mass (n+1) x) := rfl
example : board n = ∑' x, mass n x := board_tsum n
example (f : ℕ → ℝ) : Later n f ↔ (∃ m > n, f = mass m) ∨ f = Histories.atom := Iff.rfl
example (I : Grid.Certificate) :
    ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (l*(Energy.lambda^n * Bridge.decay n) ≤ admitted 1 n ∧
        admitted 1 n ≤ C*(Energy.lambda^n * Bridge.decay n)) ∧
      (l*(Energy.lambda^n * Bridge.decay n) ≤ Weights.future n ∧
        Weights.future n ≤ C*(Energy.lambda^n * Bridge.decay n)) ∧
      (l*(Energy.lambda^n * Bridge.decay n) ≤ jumpMoment 1 n ∧
        jumpMoment 1 n ≤ C*(Energy.lambda^n * Bridge.decay n)) := arrivals_at I
example (I : Grid.Certificate) (S : Subspace.External.Schlickewei23)
    (L : Separation.External.BLS) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ n in atTop, Decrease c K n := total_decrease I S L
example {K : ℝ} (h : Decrease c K n) :
    board (n+1) < board n ∧ board n-board (n+1) = loss n-births n ∧
    (n+1:ℝ)*births n ≤ K*loss n ∧
    ∀ f, Later n f → c*enhanced n ≤ board n - (∑' x, f x) ∧
      board n-(∑' x, f x) ≤ normDiff (mass n) f ∧
      (n+1:ℝ)*(normDiff (mass n) f-(board n-(∑' x, f x))) ≤ K*(board n-(∑' x, f x)) :=
  ⟨h.strict,h.signed,h.relative,h.uniform⟩
end Results

section Paths

variable {x n k i : ℕ} {z w : Ω} {c a b B t R : ℝ} {r : ℝ≥0∞}

example : dist (address z) (address w) ≤ ((2:ℝ)⁻¹)^i ↔ takeBits i z = takeBits i w :=
  address_dist z w i
example : tree = address '' (⋂ n, run (n+1) 0) := rfl
example : risingSet c = address '' {z | z ∈ remains c ∧ rising z} := rfl
example : rising z ↔ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 < X z n ∧ X z n = (n:ℝ)^((1:ℝ)/2+e n) := Iff.rfl
example : X z n = (n:ℝ)*log 3 - stamp z n*log 2 := rfl
example : Permanent x ↔ ∀ n > 0, Win n x := Iff.rfl
example : (x:Two) ∈ tree ↔ Permanent x := integer_tree _
example (hc : 0 ≤ c) (hx : (x:Two) ∈ risingSet c) :
    Permanent x ∧ Tendsto (fun n => U^[n] x) atTop atTop := rising_integer hc hx
example : ∃ ν c C, PathLaw ν c C := path_measure
example {ν : Measure Ω} {C : ℝ} (h : PathLaw ν c C) :
    IsProbabilityMeasure ν ∧ 0 < c ∧ 0 < C ∧ (∀ᵐ z ∂ν, z ∈ remains c) ∧
    ∀ i, ∀ v : Bits i, ν.real (cyl v) ≤
      C*(1+log (1+flow 0 v i))*wt Rates.slope v :=
  ⟨h.probability,h.margin,h.constant,h.survives,fun _ v => h.bound v⟩
example (ht : 0 ≤ t) (hu : t ≤ 1) (hb : 1 ≤ t*b) (hr : 0 ≤ R) (hc : t*(R+1) ≤ 1) :
    prob Rates.slope (Crossing.reach R b (n := n)) ≤ 8*(R+1)*t*exp (t^2*n-t*b) :=
  Crossing.reach_prob ht hu hb hr hc n
example : lowerAt k = 2^k * (1/(k+1:ℝ)^2) := rfl
example : capAt k = 8*(2:ℝ)^k*√(log (k+1)) := rfl
example {ν : Measure Ω} {C : ℝ} (h : PathLaw ν c C) :
    (∀ᵐ z ∂ν, ∃ R : ℕ, ∀ i, -(R:ℝ) ≤ posAt z i) ∧
    (∀ᵐ z ∂ν, ∀ᶠ k in atTop, ∀ i, 4^k ≤ i → i ≤ 4^(k+1) → lowerAt k < posAt z i) ∧
    (∀ᵐ z ∂ν, ∀ᶠ k in atTop, ∀ i ≤ 4^(k+1), posAt z i < capAt k) ∧
    (∀ᵐ z ∂ν, address z ∈ risingSet c) :=
  ⟨h.floor,h.late_high,h.envelope,h.rises⟩
example : bigB = 16*(Weights.P+2) := rfl
example : fine B r = ENNReal.ofReal (r.toReal^theta *
    exp (B * √(log (1/r.toReal)*log (log (log (1/r.toReal)))))) := rfl
example : smaller a b r = ENNReal.ofReal (r.toReal^theta * exp (a*log (1/r.toReal)^b)) := rfl
example : little a r = smaller a (1/3) r := rfl
example : ∃ c : ℝ, 0 < c ∧ dimH (risingSet c) = ENNReal.ofReal theta ∧
    Measure.hausdorffMeasure theta (risingSet c) = 0 ∧
    ∀ B ≥ bigB, Measure.mkMetric (fine B) (risingSet c) = ∞ ∧
      Measure.mkMetric (fine B) tree = ∞ := rising_dimension
example : Measure.hausdorffMeasure theta (address ''
    {z | z ∈ remains 0 ∧ ∃ᶠ n in atTop, 0 ≤ X z n}) = 0 := nonnegative_null
example (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : b < 1/2) :
    Measure.mkMetric (smaller a b) (risingSet c) = 0 := rising_small hc ha hb ht
example (I : Grid.Certificate) :
    dimH tree = ENNReal.ofReal theta ∧ Measure.hausdorffMeasure theta tree = 0 :=
  ⟨(tree_dimension I).1, entropy_null I⟩
example (I : Grid.Certificate) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a → a ≤ A → Measure.mkMetric (little a) tree = 0 :=
  small_gauge I
example : ∃ s₀ d C : ℝ, theta < s₀ ∧ s₀ < 1 ∧ 0 < d ∧ 0 < C ∧
    ∀ s : ℝ, s₀ ≤ s → ∀ n : ℕ, 0 < n → Z s 0 n ≤ C*exp (n*(-d)) :=
  exponential_range
example : ∃ s₀ : ℝ, theta < s₀ ∧ s₀ < 1 ∧ ∀ s : ℝ, s₀ ≤ s →
    Summable (Z s 0) ∧ Summable (invLabel s) ∧ Summable (topLabel s) ∧
    Measure.hausdorffMeasure s tree = 0 := subunit
example : dimH tree < 1 := dimension_strict
example : ∃ s₀ : ℝ, theta < s₀ ∧ s₀ < 1 ∧ ∀ s : ℝ, s₀ ≤ s →
    Tendsto (fun n => ∑' x, |mass n x - Histories.atom x| ^ s) atTop (𝓝 0) ∧
    Summable (fun n => ∑' x, |mass (n+1) x ^ s - mass n x ^ s|) ∧
    Summable (fun n => ∑ x ∈ symmDiff (labels n) (labels (n+1)), (x:ℝ)^(-s)) ∧
    Tendsto (fun n => ∑' x, weightedChange s n x) atTop (𝓝 0) :=
  unrestricted_variation
end Paths

section Comparison

variable {n m i k r x y a b : ℕ} {q c s : ℝ} {z : Ω}

example (hx : Win n x) :
    childValue n (parent n x) (lastGap n x) = Histories.margin (n+1) x :=
  realized_child_value hx
example (hn : 0 < n) (r i : ℕ) :
    childValue n r (2*i+1) = childValue n r (2*i+2) ∧
    childValue n r (2*i+3) ≤ childValue n r (2*i+2) :=
  child_pairs hn r i
example (hx : x%2=1) (hy : y%2=1)
    (h : itinerary n x = itinerary n y) :
    (Win n x ↔ Win n y) ∧ Histories.margin n x = Histories.margin n y ∧
    U^[n] x ≡ U^[n] y [MOD 3^n] :=
  same_word hx hy h
example (hx : Win n x) :
    ∃ y ∈ labels n, itinerary n x = itinerary n y :=
  winning_representative hx
example (hx : x ∈ labels n) (hz : y ∈ labels n)
    (he : U^[n] x ≡ U^[n] y [MOD 3^n]) : x = y :=
  unique_record_class hx hz he
example (hq : Bias q) (hx : x%2=1) (n : ℕ) :
    (coins hq).real (cyl (bits x (dur n x + 1))) / q =
      ((itinerary n x).map fun j => q * (1-q)^(j-1)).prod :=
  full_gap_cylinder hq hx n
example (hn : 0 < n) (hc : 0 ≤ c) (q : ℝ) :
    survive q c n = ∑ x ∈ selected n c,
      ((itinerary n x).map fun j => q * (1-q)^(j-1)).prod :=
  survive_geometric hn hc q
example {z : Ω} (hz : z ∈ remains c) (hc : 0 ≤ c) :
    ∃ᶠ i : ℕ in atTop, z i = true :=
  infinite_ones hz hc
example {z : Ω} (hz : z ∈ remains c) (hc : 0 ≤ c)
    (hn : 0 < n) (hm : n < m) : stamp z n < stamp z m :=
  stamps_strict hz hc hn hm
example (n : ℕ) :
    (∑' x, mass n x) =
      ∑ y ∈ rows n, log (((y:ℝ) - table (n-1) y) / (y - table n y)) :=
  row_sum_full n
example (hs : 0 < s) (ht : Summable (topLabel s)) (n : ℕ) :
    Summable (fun x => |mass n x - Histories.atom x| ^ s) :=
  sum_abs_mass hs ht n
example (ht : Summable (invLabel s)) (n : ℕ) :
    Summable (weightedChange s n) :=
  sum_change ht n
example {f : ℕ → ℝ} (hf : Later n f) :
    Summable f ∧ Summable (fun x => |mass n x - f x|) :=
  sum_norm_later hf
example {R t b : ℝ} (hr : 0 ≤ R) (ht : 0 < t) (hu : t ≤ 1)
    (hs : t * (R+1) ≤ 1) (hb : 1 ≤ t*b) (n : ℕ) :
    prob Rates.slope (fun w : Bits n => ∃ i ≤ n,
      b ≤ R + level w i ∧ ∀ j < i, 0 ≤ R + level w j) ≤
        8*(R+1)*t*exp (t^2*n-t*b) :=
  exit_before_negative hr ht hu hs hb n
example {ν : Measure Ω} {C B : ℝ} (H : PathLaw ν c C) (hb : bigB ≤ B) :
    Measure.mkMetric (fine B) (risingSet c) = ∞ ∧
      Measure.mkMetric (fine B) tree = ∞ :=
  PathLaw.both_large H hb
example (a b B : ℝ) : fine B 0 = 0 ∧ smaller a b 0 = 0 :=
  gauge_zero a b B

end Comparison

section Probability

variable {n : ℕ} {q c : ℝ}

example (hq : Bias q) (n S : ℕ) (c b : ℝ) :
    (coins hq).real (hit n c S ∩ {z | b ≤ dip (takeBits S z)}) / q =
      prob q (plunged n c b (S := S)) :=
  plunged_as_completed hq n S c b
example {ν : Measure Ω} {C : ℝ} (H : PathLaw ν c C)
    {A : Set Two} (hA : A.Countable) : ν (address ⁻¹' A) = 0 :=
  PathLaw.countable_zero H hA
example (hn : 0 < n) (hc : 0 ≤ c) (hq : Bias q) :
    (coins hq).real (run n c) / q = survive q c n :=
  run_div_bias hn hc hq
example {z : Ω} (hz : z ∈ remains c) (hc : 0 ≤ c) :
    z ∈ remains 0 :=
  remains_zero hz hc
example (I : Grid.Certificate) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < p → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (∑ x ∈ labels n,
        (2:ℝ)^(-theta * dur n x) * exp (ε * (log 3*dip (bits x (dur n x))) +
          t*max ((n:ℝ)*log 3-dur n x*log 2) 0)) ≤ C * (1/(√(n+1:ℝ))^3) :=
  all_moments_explicit I

end Probability

section ElementaryAndLevels

variable {q c v : ℝ}

example : 20/41 < p := p_lower
example : critical < 151/105 := critical_upper
example : critical/(1+p) < 29/30 := elementaryBound_lt
example : dimH tree < ENNReal.ofReal (critical/(1+p)) := dimension_elementary
example : ∃ s₀ d C : ℝ, theta < s₀ ∧ s₀ < critical/(1+p) ∧
    0 < d ∧ 0 < C ∧ ∀ s : ℝ, s₀ ≤ s →
      (∀ n : ℕ, Z s 0 n ≤ C * exp (n*(-d))) ∧
      Summable (Z s 0) ∧ Summable (invLabel s) ∧ Summable (topLabel s) ∧
      Measure.hausdorffMeasure s tree = 0 ∧
      Tendsto (fun n => ∑' x, |mass n x - Histories.atom x| ^ s) atTop (𝓝 0) ∧
      Summable (fun n => ∑' x, |mass (n+1) x ^ s - mass n x ^ s|) ∧
      Summable (fun n => ∑ x ∈ symmDiff (labels n) (labels (n+1)), (x:ℝ)^(-s)) ∧
      Tendsto (fun n => ∑' x, weightedChange s n x) atTop (𝓝 0) := elementary_laws

example : Weights.rate q = log 3 - log 2 / q := rfl
example : binaryEntropy q = -(q*log q+(1-q)*log (1-q))/log 2 := rfl
example : rateLevel v c = address '' {z | z ∈ remains c ∧
    Tendsto (fun n : ℕ => X z n / n) atTop (𝓝 v)} := rfl
example : rateUpper v = address '' {z | z ∈ remains 0 ∧
    v ≤ limsup (fun n : ℕ => X z n / n) atTop} := rfl
example : largeGain v = address '' {z | z ∈ remains 0 ∧
    ∃ᶠ n : ℕ in atTop, v*n ≤ X z n} := rfl
example (hl : Rates.slope ≤ q) (hu : q ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ (rateLevel (Weights.rate q) c).Nonempty ∧
      dimH (rateLevel (Weights.rate q) c) = ENNReal.ofReal (binaryEntropy q) ∧
      dimH (rateLevel (Weights.rate q) 0) = ENNReal.ofReal (binaryEntropy q) ∧
      dimH (rateUpper (Weights.rate q)) = ENNReal.ofReal (binaryEntropy q) := level_law hl hu
example (hl : Rates.slope ≤ q) (hu : q ≤ 1) :
    dimH (largeGain (Weights.rate q)) = ENNReal.ofReal (binaryEntropy q) := gain_law hl hu
example (hv : Weights.rate 1 < v) : largeGain v = ∅ := gain_empty hv
example : address (fun _ => true) ∈ rateLevel (Weights.rate 1) (1/3) := maximal_gain

end ElementaryAndLevels

section Packed

open Collatz.Weights.Grid

variable {i a u k j : ℕ}

example : active i u k ↔ pre 13 (target u k)*divAt (k+1) < wall i * Grid.cutoff := Iff.rfl
example : active i u (2*j+1) ↔ active i u (2*j) := active_pair i u j
example (ha : a ≤ 10) :
    keep i u a ↔ floorTable 38 13 u < wall i * (2^38 / divAt a) := keep_38 i u ha
example (hi : i < 1152) :
    ((range 1152).filter fun j =>
      mesh j*2^a < wall (i+1) ∧ wall i < mesh (j+1)*2^a).card ≤ 2 := hits_two hi a
example (hi : i < 1152) (ha : 0 < a) :
    128*divAt a < wall (i+1) ↔ a = 1 ∧ 1066 ≤ i := above_edge hi ha
example (w : ShortTable) : ShortCheck w ↔ Checked (expand w) := short_iff w
example : Function.Injective serial := serial_injective
example (hk : k < colBase nUnits) : ∃ x : Site, serial x = k := serial_onto hk
example (w : ShortTable) : code22 w < 2^(22*colBase nUnits) := code22_lt w
example (w : ShortTable) : parse22 (code22 w) = w := parse22_code22 w
example (z : ℕ) (h : ShortCheck (parse22 z)) : ∃ v : Table, Checked v := packed_suffices z h

end Packed

section MoreGrid

open Collatz.Weights.Grid
variable {n m i x y a r : ℕ}

example (hw : Win n x) : 4*dur n x < 9*n := Clock.sharp_duration hw
example (hw : Win n x) (hn : n ≤ 13) : dur n x ≤ 29 := Clock.through_thirteen hw hn
example (hn : n ≤ 13) (hm : 29 ≤ m) :
    (floorTable m n y : ℝ) = (2:ℝ)^m * table n y := floorTable_exact_sharp (by omega) y
example : 961634209 ∈ labels 13 := Clock.example_label
example : U^[13] 961634209 = 2855725 ∧ dur 13 961634209 = 29 := Clock.example_orbit
example : (2:ℝ)^29 * table 13 2855725 = 148175693 := Clock.example_height
example (h : ∃ v : ℕ, (2:ℝ)^m * table 13 2855725 = v) : 29 ≤ m := Clock.scale_minimal h
example (ha : a ≤ 10) :
    keep i y a ↔ floorTable 29 13 y < wall i * (2^29 / divAt a) := keep_29 i y ha
example (hr : r < mod12) : active 1152 r 0 ↔ r ≠ mod12-1 := active_last_iff hr
example {v : Table} (hv : Checked v)
    (hl : ∀ i u, 35 ≤ (v i u).val)
    (hh : ∀ i u, (v i u).val < 35*2^22)
    (hs : ∀ j < 1152, ∀ r, unit r → active (j+1) r 0 →
      outlay v (j+1) r + 35*den ≤ den*readV v (j+1) r) :
    ShortCheck (shorten v) := shorten_valid hv hl hh hs
example (z j : ℕ) :
    (z / 2^(8*(22*j/8)) % 2^32) / 2^(22*j%8) % 2^22 = (extractField z j).val :=
  field_window z j
example (z : ℕ) (hz : z < 2^(22*colBase nUnits)) : code22 (parse22 z) = z :=
  code22_parse22 z hz
example (b : Bytes) (hs : wordSize b) : encode (decode b hs) = b := encode_decode b hs

end MoreGrid

section Endpoints

open Collatz.Weights.Slow

variable {q x y n : ℕ} {b c : ℝ} {z : Ω}

example : largeGain (Weights.rate 1) = {(-1:Two)} := maximal_singleton
example : minimalRate = log 3 - 9/4 * log 2 := rfl
example : minimalRate < 0 := minimal_neg
example (hz : z ∈ remains 0) (hn : 0 < n) : minimalRate*n < X z n := rate_floor hz hn
example : Slow.step x = if x%2 = 0 then x/2 else (3*x+431)/2 := rfl
example : leads x ↔ ∃ s : ℕ, Slow.step^[s] x = 119 := Iff.rfl
example (hs : leads x) (hr : x%3 = 1) : x = 238 ∨ 394 ≤ x := guard_value hs hr
example (hy : y%2=1) (hr : x ≤ 3) (ht : alignedAt x n y) :
    431*table n y + 15*slowGain n ≤ topValue x := price_top hy hr ht
example (hy : y%2=1) (hr : x ≤ 3) (ht : alignedAt x n y) (he : n = 4*q+1+x) :
    431*table (n-1) y + (15+431*Slow.toll n)*slowGain n ≤ topValue x :=
  price_previous hy hr ht he
example : 431*Slow.point = 15 := point_eq
example : Slow.point ≠ (n:Two) := point_not_nat n
example : parity Slow.point ∈ remains (5/27) := point_survives
example (hn : 5 ≤ n) : parity Slow.point ∈ run n c ↔ c ≤ 5/27 := advantage_exact hn
example :
    stamp (parity Slow.point) (4*q+1) = 9*q+2 ∧
    stamp (parity Slow.point) (4*q+2) = 9*q+4 ∧
    stamp (parity Slow.point) (4*q+3) = 9*q+5 ∧
    stamp (parity Slow.point) (4*q+4) = 9*q+7 := point_pattern q
example :
    ∃ x ∈ labels (4*q+1), dur (4*q+1) x = 9*q+2 ∧
      5/27 ≤ Histories.margin (4*q+1) x := duration_attained q
example : Slow.point ∈ rateLevel minimalRate (5/27) := minimal_level
example : IsLeast {a | (rateLevel a (5/27)).Nonempty} minimalRate := min_rate
example (hc : 0 ≤ c) (h : (rateLevel b c).Nonempty) : minimalRate ≤ b := least_rate hc h
example : (largeLoss b).Nonempty ↔ b < -minimalRate := loss_range

end Endpoints

section SharpDurations

open Collatz.Weights.Slow
open Collatz.Weights.Clock

variable {n x r q m k b : ℕ} {u v w : ℝ} {z : Ω}

example : Clock.limit n = (9*n-1)/4 := rfl
example : extreme 0 = [2] := rfl
example : extreme (q+1) = extreme q ++ [2,1,2,4] := rfl
example : longWord q r = extreme q ++ List.replicate r 2 := rfl
example : Slow.toll n = if n < 5 then 1/3 else 5/27 := rfl
example : Projected n x k u ↔ ∃ b : ℕ, (119 ≤ b ∨ b=15 ∧ (dur n x+k)%9=2) ∧
    431*bias n x + Histories.gain n x*b ≤ u := Iff.rfl
example (hr : r ≤ 3) (hx : x%2=1) (he : itinerary (4*q+1+r) x = longWord q r) :
    Win (4*q+1+r) x ∧ Histories.margin (4*q+1+r) x = Slow.toll (4*q+1+r) :=
  sharp_word hr hx he
example (hr : r ≤ 3) :
    ∃ x ∈ labels (4*q+1+r), itinerary (4*q+1+r) x = longWord q r ∧
      dur (4*q+1+r) x = Clock.limit (4*q+1+r) := long_label q hr
example (hn : 0 < n) :
    ∃ x ∈ labels n, dur n x = Clock.limit n ∧ Histories.margin n x = Slow.toll n :=
  maximal_time hn
example : (∀ y : ℕ, ∃ a : ℕ, (2:ℝ)^m * table n y = a) ↔ Clock.limit n ≤ m := scale_iff n m
example : regular n x ↔ lastGap n x = 2 ∧ lastGap (n+1) x = 1 ∧
    lastGap (n+2) x = 2 ∧ lastGap (n+3) x = 4 := Iff.rfl
example (h : PhaseOne n x b) (hw : Win (n+4) x) (hn : 0 < n) (ht : dur (n+4) x = b+9) :
    dur n x = b ∧ regular n x := h.equality hw hn ht
example (h : PhaseOne n x b) (hw : Win (n+9) x) (hn : 0 < n) (ht : ¬ regular n x) :
    PhaseOne (n+9) x (b+20) := h.skip hw hn ht
example : ∃! x, x ∈ labels (4*q+1) ∧ dur (4*q+1) x = 9*q+2 := Slow.only_one q
example (hz : z ∈ remains 0) :
    (∃ᶠ q : ℕ in atTop, stamp z (4*q+1) = 9*q+2) ↔ z = parity Slow.point :=
  maximal_repeated hz
example (hw : Win n x) :
    ∃ d : ℕ, (itinerary n x,d) ∈ codes (3*n) n ∧ 4*dur n x+d < 9*n := parses hw
example : Clock.cost v w n x = v ^ dur n x * w ^ (9*n-4*dur n x) := rfl
example (hv : 0 < v) (hl : v < 1) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      Summable (fun n => ∑ x ∈ labels n, v ^ dur n x * w ^ (9*n-4*dur n x)) :=
  total_summable hv hl
example (hu : 0 < u) :
    ∃ δ : ℝ, 0 < δ ∧ minimalRate+δ < 0 ∧
      Measure.hausdorffMeasure u (largeLoss (-(minimalRate+δ))) = 0 := near_minimum hu
example : slowest = address '' {z | z ∈ remains 0 ∧
    liminf (fun n : ℕ => X z n / n) atTop = minimalRate} := rfl
example : dimH slowest = 0 := slowest_dimension
example (hu : 0 ≤ u) : dimH (rateLevel minimalRate u) = 0 := min_dimension hu

end SharpDurations

section EarlyStates

example : ∃ x S i : ℕ, Starts.retained 14 0 x ∧ Starts.time 14 x = S ∧ i = 29 ∧ i ≤ S ∧
    ¬ pass (route (x%modulus) (bits x S) i) (flow 0 (bits x S) i) := Slow.last_failure

end EarlyStates

section ExtremalTests

open Collatz.Weights.Slow Collatz.Weights.Grid

example (n m : ℕ) :
    (∀ y : ℕ, y%2=1 → ∃ v : ℤ, (2:ℝ)^m * table n y = v) ↔ Clock.limit n ≤ m :=
  Slow.scale_odd n m
example {y : ℕ} (hy : y%2=1) (n : ℕ) :
    ∃ k ≤ n, (∀ j < k, table j y < table n y) ∧
      ∃ x, x%2=1 ∧ U^[k] x=y ∧ bias k x=table n y ∧ dur k x ≤ Clock.limit k :=
  Slow.least_attaining hy n
example {n x : ℕ} (hn : 5≤n)
    (he : bits x (stamp (parity Slow.point) n+1) =
      takeBits (stamp (parity Slow.point) n+1) (parity Slow.point)) :
    Win n x ∧ Histories.margin n x=5/27 := Slow.exact_actual hn he
example : address '' {z | z ∈ remains 0 ∧ ∃ᶠ q : ℕ in atTop, stamp z (4*q+1) = 9*q+2}
    = {Slow.point} := Slow.maximal_as_points
example : Slow.point ∈ Clock.slowest := Slow.slowest_nonempty
example {s : ℝ} (hs : 0<s) :
    ∃ δ : ℝ, 0<δ ∧ minimalRate+δ < 0 ∧
      Measure.hausdorffMeasure s (address '' {z | z∈remains 0 ∧
        ∃ᶠ n:ℕ in atTop, X z n ≤ (minimalRate+δ)*n})=0 := Slow.near_minimum_explicit hs
example {u : ℕ} (hu : u < nUnits) : startRow u = 1152 ↔ u = nUnits-1 := Grid.omitted_column hu
example : Grid.threshold 61 2 = wall 256 * Grid.cutoff ∧
    ¬Grid.active 256 61 2 ∧ ¬Grid.active 256 61 3 ∧
    Grid.active 257 61 2 ∧ Grid.active 257 61 3 := Grid.equality_boundary
example : floorTable 29 13 23 = wall 256 * (2^29 / divAt 3) ∧
    ¬ keep 256 23 3 ∧ keep 257 23 3 := Grid.equality_boundary29

end ExtremalTests

section Ordinary

variable {x n m r : ℕ} {z : Ω}

example : finiteGainSum = address '' {z | z ∈ remains 0 ∧
    Summable (fun n : ℕ => exp (-X z n))} := rfl
example : X z 0 = 0 := X_zero z
example : finiteGainSum ⊆ nearGain 0 := finiteGain_sub
example : nearGain 0 ⊆ upperGain := near_zero_sub
example : dimH finiteGainSum = ENNReal.ofReal theta ∧
    Measure.hausdorffMeasure theta finiteGainSum = 0 := finiteGain_size
example : (x:Two) ∈ finiteGainSum ↔ Permanent x ∧ Escapes x := finiteGain_integer x
example : (x:Two) ∈ nearGain 0 ↔ Permanent x ∧ Escapes x := near_zero_integer x
example : (x:Two) ∈ upperGain ↔ Permanent x ∧ Escapes x := upperGain_integer x
example : (x:Two) ∈ tree \ upperGain ↔ Permanent x ∧ Cyclic x := complement_integer x
example : Escapes x ↔ Injective (fun n : ℕ => U^[n] x) := Iff.rfl
example : Histories.cost n x =
    ∑ i ∈ range n, log (1 + 1 / (3 * (U^[i] x : ℝ))) := rfl
example (hz : z ∈ remains 0) (ha : address z = x) :
    ∑ i ∈ range n, exp (-X z i) = 3*x*(exp (Histories.cost n x)-1) :=
  gain_sum_identity hz ha n
example (hz : z ∈ remains 0) (ha : address z = x) (he : Escapes x) :
    HasSum (fun n => exp (-X z n)) (3*x*(exp (infinityCost x)-1)) := integer_sum hz ha he
example (hz : z ∈ remains 0) (ha : address z = x) (hr : Returns x m r) :
    Tendsto (fun n : ℕ => X z n / n) atTop (𝓝 (-Histories.cost r (U^[m] x) / r)) :=
  return_rate hz ha hr
example (hz : z ∈ remains 0) (ha : address z = (1:ℕ)) :
    X z n = (n:ℝ)*log (3/4) := one_rate hz ha n
example (hz : z ∈ remains 0) (ha : address z = x) (hx : x ≠ 1) :
    log (9/10) ≤ liminf (fun n : ℕ => X z n / n) atTop := integer_other hz ha hx
example : (x:Two) ∉ Clock.slowest := slowest_no_integer x
example : (∃ x : ℕ, x%2 = 1 ∧ Escapes x) ↔ ∃ x : ℕ, (x:Two) ∈ finiteGainSum := escape_test
example : (∃ x : ℕ, x%2 = 1 ∧ x ≠ 1 ∧ x ∈ periodicPts U) ↔
    ∃ x : ℕ, 1 < x ∧ (x:Two) ∈ tree \ upperGain := other_cycle_test

example (x : ℕ) : Escapes x ↔ Tendsto (fun j : ℕ => U^[j] x) atTop atTop :=
  escapes_tend x
example (h : Summable (fun n => exp (-X z n))) : Tendsto (X z) atTop atTop :=
  sum_gain_tends h
example (hz : z ∈ remains 0) (ha : address z = x) :
    Tendsto (X z) atTop atTop ↔ Escapes x := tends_iff_escape hz ha
example (hz : z ∈ remains 0) (ha : address z = x) :
    Summable (fun n => exp (-X z n)) ↔ Tendsto (fun n : ℕ => U^[n] x) atTop atTop :=
  series_iff_tends hz ha

end Ordinary

section StreamedBytes

open Collatz.Weights.Grid

example (i s : ℕ) : splitCap i s ↔
    (s ≤ rhoN*Grid.val ∧ 29*512*Grid.val ≤
      ((rhoN*Grid.val-s)/den)*(25*mesh (i-1)) + ((rhoN*Grid.val-s)%den*(25*mesh (i-1)))/den) := Iff.rfl
example (i s : ℕ) : splitCap i s ↔
    25*mesh (i-1)*s + 29*512*den*Grid.val ≤ 25*mesh (i-1)*rhoN*Grid.val := splitCap_iff i s
example (i r j : ℕ) (hj : j < 10) : active i r j ↔
    floorTable 29 13 (target r j)*divAt (j+1) < wall i*2^29 := active29 i r hj
example (z j : ℕ) : Grid.bufferAt z j % 2^22 = (extractField z j).val ∧
    Grid.bufferAt z j / 2^22 = carryAt z (j+1) ∧ Grid.bufferAt z j < 2^30 := read_field z j
example (z n : ℕ) (hz : z < 2^(8*octets n)) : carryAt z n = 0 ↔ z < 2^(22*n) := padding hz
example (z : ℕ) : streamed z = parse22 z := streamed_eq z
example (z : ℕ) : ShortCheck (parse22 z) ↔
    (∀ j < 1152, ∀ r, unit r →
     outlay (expand (streamed z)) (j+1) r < den * readV (expand (streamed z)) (j+1) r) ∧
    (∀ j < 128, ∀ r, unit r →
     splitCap (1025+j) (bandSum (expand (streamed z)) (1025+j) r)) := streamed_check z
example (x : Site) : 22*serial x < 2^34 ∧ octets (serial x+1) < 2^31 := position_bound x
example : octets 313677563 = 862613299 ∧ residual 313677563 = 6 ∧
    22*313677562/8 = 862613295 ∧ 22*313677562%8 = 4 := reported_layout

end StreamedBytes

section LinearGain

variable {d : ℝ}

example : nearGain d = address '' {z | z ∈ remains 0 ∧
    ∃ᶠ n : ℕ in atTop, -(d*n) - log ((n:ℝ)+1)/(2*p) ≤ X z n} := rfl
example : upperGain = address '' {z | z ∈ remains 0 ∧
    0 ≤ limsup (fun n : ℕ => X z n / n) atTop} := upperGain_eq
example (hd : 0 ≤ d) :
    Measure.hausdorffMeasure (theta + p*d/(log 3+d)) (nearGain d) = 0 := nearGain_null hd
example : dimH (nearGain 0) = ENNReal.ofReal theta ∧
    Measure.hausdorffMeasure theta (nearGain 0) = 0 := logarithmic_boundary
example : dimH upperGain = ENNReal.ofReal theta := upperGain_dimension
example (hd : 0 < d) : dimH (address '' {z | z ∈ remains 0 ∧
    ∃ᶠ n : ℕ in atTop, d*n ≤ X z n}) < ENNReal.ofReal theta := largeGain_dimension hd
example (I : Grid.Certificate) (hd : 0 < d) : dimH (address '' {z | z ∈ remains 0 ∧
    ∃ᶠ n : ℕ in atTop, X z n ≤ -(d*n)}) < ENNReal.ofReal theta := largeLoss_dimension I hd

end LinearGain

section ResidueDependence

example : Collatz.Weights.Scalar.sites = ({398581,797162,398582,597872} : Finset ℕ) := rfl
example (n y w : ℕ) (hw : 8 ∣ w ∨ w=2 ∨ w=4 ∨ w=7 ∨ w=10) (he : 8*y ≡ w [MOD 3^n]) :
    (8:ℝ) * B2.table n y ≤ w := Collatz.Weights.Scalar.dyadic n hw he
example (t : ℝ) (hl : 2 ≤ t) (hu : t ≤ 8192) :
    483 * Collatz.Weights.Scalar.tent t + 157/8 ≤
      250 * (Collatz.Weights.Scalar.tent ((3*t+8)/2) + Collatz.Weights.Scalar.tent (t/2)) :=
  Collatz.Weights.Scalar.margin hl hu
example : 483 * Collatz.Weights.Scalar.tent 384 + 157/8 =
    250 * (Collatz.Weights.Scalar.tent ((3*384+8)/2) + Collatz.Weights.Scalar.tent (384/2)) :=
  Collatz.Weights.Scalar.margin_eq
example : 250 * (20001/20000) ≤ 483 * price theta := Collatz.Weights.Scalar.price_floor
example (b : Barrier) :
    ∃ s ∈ Collatz.Weights.Scalar.sites, ∃ r ∈ Collatz.Weights.Scalar.sites, ∃ x : ℝ,
      x ≤ 1024 ∧ pass s x ∧ pass r x ∧ 20001/20000 * b.F r x < b.F s x :=
  Collatz.Weights.Scalar.residue_needed b

end ResidueDependence

end
