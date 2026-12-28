module

import Histories

/-!
# Independent checks of premises and normalizations

The left sides below spell out the intended propositions. Every check must
typecheck directly, without instantiating a mathematical hypothesis from
the outside. Examples with `rfl` fix the definitions behind the interfaces.
The numbered list and the axiom closure are checked separately.
-/

section Restatements

open Collatz Collatz.B2 Collatz.Histories Collatz.Squares.Distances
open Function Finset Filter Real Classical
open scoped Topology

noncomputable section

variable {n k x y z r a b s : ℕ} {i : ℤ} {K : ℝ}

-- Maps, division count, energy, records, representative cutoff.
example : ordinary x = (if x%2=0 then x/2 else 3*x+1) := rfl
example : T x = (if x%2=0 then x/2 else (3*x+1)/2) := rfl
example : U x = ordCompl[2] (3*x+1) := rfl
example : exponent x = (3*x+1).factorization 2 := rfl
example : dur n x = (itinerary n x).sum := rfl
example : cost n x = ∑ j ∈ range n, log (1+1/(3*(U^[j] x:ℝ))) := rfl
example : bias n x = (U^[n] x:ℝ) - (3^n/2^dur n x) * x := rfl
example : Win n x ↔ x%2=1 ∧ bias n x = table n (U^[n] x) ∧
    table (n-1) (U^[n] x) < bias n x := Iff.rfl
example : Permanent x ↔ ∀ n > 0, Win n x := Iff.rfl
example : x ∈ labels n ↔ Win n x ∧ x < 2^(dur n x+1) := displayed_iff
example (hy : y%2=1) :
    IsGreatest {a | ∃ z k, z%2=1 ∧ k ≤ n ∧ U^[k] z = y ∧ bias k z = a} (table n y) ∧
    IsGreatest {a | ∃ z k, z%2=1 ∧ k ≤ n ∧ U^[k] z = y ∧ cost k z = a} (value n y) :=
  maxima hy n
example : rows n = (range (2*3^n)).filter (fun y => y%2=1) := rfl
example : board n = ∑ y ∈ rows n, (value n y - value (n-1) y) := rfl
example : mass n x = (if x ∈ labels n then score n x else 0) := rfl
example : atom x = ⨅ k : ℕ, score (k+1) x := rfl
example : total = ∑' x, atom x := rfl
example : excess = total - log (4/3) := rfl
example : Meets x z ↔ ∃ a b : ℕ, U^[a] x = U^[b] z := Iff.rfl
example : Escapes x ↔ Injective (fun n : ℕ => U^[n] x) := Iff.rfl
example : component x = ∑' z, if Meets x z then atom z else 0 := rfl
example : tag x = (name x, period x) := rfl
example : limitArray = (fun t => ∑' z, if t = tag z then atom z else 0) := rfl

-- Theorem 1.1, including the absolute sums, actual least period and LUB.
example : Summable (fun n : ℕ => ∑' x, |mass (n+1) x - mass n x|) :=
  summable_variation
example : Summable atom := atom_summable
example : Tendsto (fun n => ∑' x, |mass n x - atom x|) atTop (𝓝 0) := mass_l1
example (x : ℕ) : ∀ᶠ n in atTop, mass n x = atom x := stable_mass x
example : 0 < atom x ↔ (∀ n > 0, Win n x) := atom_positive
example (hx : x%2=1) : Meets x (name x) ∧ Permanent (name x) := name_spec hx
example (hx : x%2=1) (hm : Meets x z) (hz : Permanent z) : name x ≤ z :=
  name_le hx hm hz
example (hx : x%2=1) (hz : z%2=1) : name x = name z ↔ Meets x z := name_eq hx hz
example (hx : x%2=1) : 0 < component x := component_pos hx
example (hp : U^[n] x ∈ periodicPts U) :
    period x = minimalPeriod U (U^[n] x) := period_at hp
example (hx : x%2=1) (hp : U^[n] x ∈ periodicPts U) :
    component x = dur (period x) (U^[n] x) * log 2 - period x * log 3 :=
  cycle_recovery hx hp
example (he : Escapes x) : period x = 0 := period_zero he
example (hx : x%2=1) (he : Escapes x) :
    IsLUB {u | ∃ z, z%2=1 ∧ (∃ a b : ℕ, U^[a] x = U^[b] z) ∧
      HasSum (fun j : ℕ => log (1 + 1/(3*(U^[j] z:ℝ)))) u} (component x) :=
  series_lub hx he
example (hx : x%2=1) : limitArray (tag x) = component x := array_at hx
example (t : ℕ × ℕ) (h : ¬∃ x, x%2=1 ∧ tag x = t) : limitArray t = 0 := array_other h
example : Summable limitArray ∧ ∑' t, limitArray t = total := array_sum
example : Tendsto (fun n => ∑' t, |observed n t - limitArray t|) atTop (𝓝 0) :=
  recovery_l1
example : Tendsto (fun k => ∑' t,
    |(let p := readBlock k (row k) (row (k+1)) t
      log ((p.1:ℝ) / p.2)) - limitArray t|) atTop (𝓝 0) := executable_recovery
example : Tendsto board atTop (𝓝 (log (4/3) + cycleTotal + escapeTotal)) :=
  scalar_recovery

-- Theorem 1.2. A source phase is signed. The endpoint equality is literal.
example (c : ℝ) : Point x i z c ↔ z%2=1 ∧ ∃ n k : ℕ, (n:ℤ)-k=i ∧
    U^[n] x = U^[k] z ∧ cost n x - cost k z = c := Iff.rfl
example : exactMin x i = sInf {c | ∃ z, Point x i z c} := rfl
example : floorAt x i = sInf {c | ∃ j, i ≤ j ∧ ∃ z, Point x j z c} := rfl
example : share x i = floorAt x (i+1)-floorAt x i := rfl
example : roof x = {c | Escapes x ∧ c = infinityCost x} := rfl
example (hx : x%2=1) : (closure (points x i)).IsWF ∧ (closure (future x i)).IsWF :=
  well_order hx i
example (hx : x%2=1) : IsLeast (points x i) (exactMin x i) := exact_least hx i
example (hx : x%2=1) : IsLeast (future x i) (floorAt x i) := floor_least hx i
example (hx : x%2=1) (hn : 0 < n) :
    derivedSet^[n] (closure (points x i)) = futureUnits x (i+n) ∪ roof x ∧
    derivedSet^[n] (closure (future x i)) = futureUnits x (i+n) ∪ roof x :=
  derivatives hx i hn
example (hx : x%2=1) :
    (⋂ d : ℕ, derivedSet^[d] (closure (points x i))) = roof x ∧
    (⋂ d : ℕ, derivedSet^[d] (closure (future x i))) = roof x := omega_derivatives hx i
example (hx : x%2=1) : 0 < share x i ↔ exactMin x i < floorAt x (i+1) := share_pos hx i
example (hx : x%2=1) : 0 < share x i ↔ ∃! z, Permanent z ∧ Source x i z := phase_rule hx i
example (hx : x%2=1) (hp : 0 < share x i) :
    Permanent z ∧ Source x i z ↔ z%2=1 ∧
    ∃ a b : ℕ, (2:ℝ)^b * (3^i * x * exp (exactMin x i)) = 2^a * z := read_phase hx hp
example (hx : x%2=1) (hz : Permanent z) (hs : Source x i z) :
    atom z = share x i := phase_mass hx hz hs
example (hx : x%2=1) (hc : Cyclic x) :
    ∑ j ∈ range (period x), share x (i+j) = component x := cycle_series hx hc i
example (hx : x%2=1) (he : Escapes x) : HasSum (share x) (component x) := escape_series hx he

-- Theorem 1.3 and the unconditional criteria in Sections 6--8.
example : CollatzConjecture ↔ ∀ a : ℕ, 0 < a →
    ∃ n : ℕ, (fun m : ℕ => if m%2=0 then m/2 else 3*m+1)^[n] a = 1 := Iff.rfl
example : CollatzConjecture ↔ (∀ x : ℕ, x%2=1 → ∃ n : ℕ, U^[n] x = 1) :=
  conventional_iff
example : excess = 0 ↔ CollatzConjecture := excess_iff
example : Tendsto (fun n => ∏ y ∈ rows n, factor n y) atTop (𝓝 (4/3)) ↔
    CollatzConjecture := product_iff
example : (∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ least n < least (n+1)) ↔
    CollatzConjecture := rises_iff
example : (∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ largest (n+1) < largest n) ↔
    CollatzConjecture := drops_iff
example : (∀ N : ℕ, ∃ k ≥ N, riseAt k = true) ↔ CollatzConjecture := integer_rises
example : (∀ N : ℕ, ∃ k ≥ N, dropAt k = true) ↔ CollatzConjecture := rational_drops
example : ¬CollatzConjecture →
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, least n = least N ∧ largest n = largest N := freeze
example (hn : 0 < n) : 1 < largest n ∧ largest n ≤ 1 + 1/(3*(least n:ℝ)) :=
  largest_bounds hn

-- Quantitative estimates. The births argument is the OLD depth.
example : births n = ∑ x ∈ labels (n+1) \ labels n, score (n+1) x := rfl
example : meanJump n = (∑ y ∈ rows n, jump n y) / (3:ℝ)^n := mean_full n
example : size n = ((∑ y ∈ rows n, jump n y ^ ((3:ℝ)/2)) / (3:ℝ)^n) ^ ((2:ℝ)/3) :=
  size_full n
example (hn : 0 < n) : meanJump (n+1)/6 ≤ births n := births_lower hn
example (hn : 0 < n) : births n ≤ 227/200 * meanJump (n+1) := births_upper hn
example (hn : 0 < n) : size (n+1) ≤ 96455/100000 * size n := size_step hn
example (hn : 0 < n) : meanJump n ≤ 874/1000 * size n := mean_bound hn
example : (∑' i, variation i) + total = 2 * ∑' i, births i := variation_total
example (hn : 0 < n) : missing n < 27 * size n := missing_lt hn
example (hn : 0 < n) :
    ∑' x, |mass n x - atom x| = board n - total + 2 * missing n := error_identity hn
example : corrected K n = board n - log (4/3) + K * size n := rfl
example (hK : 27 ≤ K) (hn : 0 < n) :
    loss n + size n/4000 < corrected K n - corrected K (n+1) := decrease_gap hK hn
example (hK : 27 ≤ K) : (⨅ j : ℕ, corrected K (j+1)) = 0 ↔ CollatzConjecture := infimum_iff hK
example (hx : x%2=1) (he : Escapes x) (hy : 0 < y) :
    (y:ℝ) * (∑' i, highTerm x y i)^25 ≤ 256 * 25000^25 := infinite_bound hx he hy

-- Detection, shortest comparison, integer replay.
example : CollatzConjecture ↔
    (∀ k, cycleFlag k (row k) (row (k+1)) = false) ∧
    Tendsto (fun n => restrictedBoard n (fun y => y ≠ 1 ∧ ¬Detected n y)) atTop (𝓝 0) :=
  split_criterion
example : (∃ k, cycleFlag k (row k) (row (k+1)) = true) ↔
    (∃ y : ℕ, y%2=1 ∧ y ≠ 1 ∧ y ∈ periodicPts U) := finite_cycle_detection
example : Tendsto (fun n => restrictedBoard n (fun y => y ≠ 1 ∧ Detected n y))
    atTop (𝓝 cycleTotal) := periodic_separation
example : Tendsto (fun n => restrictedBoard n (fun y => y ≠ 1 ∧ ¬Detected n y))
    atTop (𝓝 escapeTotal) := escape_separation
example (hn : 0 < n) : least n < least (n+1) ↔
    ∃ k z, k < n+1 ∧ z%2=1 ∧ U^[k] z = U^[n+1] (least n) ∧
      cost (n+1) (least n) ≤ cost k z := single_endpoint hn
example : (∀ x, (x%2=1 ∧ 1<x ∧ U x ≠ 1) →
    ∃ n > 0, Vetoed n x) ↔ CollatzConjecture := every_admissible
example (hy : y%2=1) : (row n y:ℝ) = 2^(3*n)*((y:ℝ) - table n y) := row_exact hy n
example (hy : y%2=1) :
    row (k+1) y < 8*row k y ∧ ordCompl[2] (row (k+1) y / 3^(k+1)) = x ↔
      Win (k+1) x ∧ U^[k+1] x = y := decoded_iff hy
example (hn : 0 < n) : least n < least (n+1) ↔ decide
    (row n (U^[n+1] (least n)) * 2^dur (n+1) (least n) ≤
      (3^(n+1) * least n)*2^(3*n)) = true := rise_test hn

-- Review checks. Each column has its own size, with no solver oracle
-- as an argument to fromColumns. Include the phase threshold for any i.
example (hy : y%2=1) : readColumn n (column n) y = row n y := readColumn_eq hy n
example (t : ℕ × ℕ) :
    fromColumns k (column k) (column (k+1)) t = readBlock k (row k) (row (k+1)) t :=
  two_columns k t
example : Tendsto (fun k => ∑' t,
    |(let p := fromColumns k (column k) (column (k+1)) t
      log ((p.1:ℝ) / p.2)) - limitArray t|) atTop (𝓝 0) := finite_column_recovery
example (hx : x%2=1) :
    log (10/9) < share x i ↔ ∃ j : ℕ, U^[j] x = 1 := phase_threshold hx i
example (i : ℤ) : (∀ z, z%2=1 → log (10/9) < share z i) ↔
    CollatzConjecture := all_phases_iff i
example : row 3 59 = 29952 := by decide +kernel

-- Evaluation, unrolled unit operations and binary length of their results.
example (u : Meter ℕ) (v : ℕ → Meter ℕ) :
    (u >>= v) = ⟨(v u.out).out, u.ops + (v u.out).ops, max u.high (v u.out).high⟩ := rfl
example : (countedRow n y).out = row n y := counted_correct n y
example (hy : y%2=1) :
    ((countedRow n y).out:ℝ) = 2^(3*n)*((y:ℝ) - table n y) ∧
    2*(countedRow n y).ops = 20*n^3+55*n^2+41*n ∧
    (countedRow n y).ops ≤ 58*n^3 ∧
    (countedRow n y).high.size ≤ 6*n+2+y.size := counted_solver hy n
example : (countedRow 4 5).out = 18144 ∧ (countedRow 4 5).ops = 1162 := by decide +kernel

-- Misassignment of already displayed atoms is distinct from absence.
example : misplaced n = ∑ x ∈ labels n, if seen n x ≠ tag x then atom x else 0 :=
  misplaced_finite n
example : Tendsto misplaced atTop (𝓝 0) := misplaced_zero
example (hn : 0 < n) :
    ∑' p, |observed n p - limitArray p| ≤ (∑' x, |mass n x - atom x|) + 2*misplaced n :=
  array_error hn

-- Cross-check the remaining sections against their displayed notation.
example : (rows n).card = 3^n := rows_card n
example (w : List ℕ) :
    offset w = ∑ j ∈ range w.length, 3^(w.length-1-j)*2^(w.take j).sum := offset_sum w
example (w : List ℕ) (h : Realizes w x) :
    bias w.length x = offset w / (2:ℝ)^w.sum := bias_word h
example (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    ∃ X Y : ℕ, X < 2^(w.sum+1) ∧ Y ∈ rows w.length ∧
      ∀ u v, ((u%2=1 ∧ itinerary w.length u = w) ∧ U^[w.length] u = v) ↔
        ∃ j : ℕ, u = X+2^(w.sum+1)*j ∧ v = Y+(2*3^w.length)*j :=
  periods hw
example (hw : Win k x) (hn : 0 < n) (hk : n ≤ k) : Win n x := win_prefix_le hw hn hk
example (hn : 0 < n) : margin (n+k) x ≤ margin n x := margin_anti hn k x
example (ha : x ∈ labels a) (hb : x ∈ labels b) (hl : a ≤ n) (hu : n ≤ b) :
    x ∈ labels n := label_interval ha hb hl hu
example (hn : 0 < n) :
    weightAt n r (2*k+1) = weightAt n r (2*k+2) := weightAt_pairs hn r k
example (hn : 0 < n) (hr : r ∈ rows n) :
    weightAt n r a ≤ 3*jump n r := weightAt_bound hn hr a
example (S : Finset ℕ) (hn : 0 < n) (hp : ∀ u ∈ S, u ∈ fresh n ∧ parent n u = y) :
    ∑ u ∈ S, (1:ℝ)/liftNo n u ≤ 227/100 * (1-1/2^S.card) := sparse_sharp hn hp
example (S : Finset ℕ) (hn : 0 < n) (hp : ∀ u ∈ S, u ∈ fresh n ∧ parent n u = y)
    (hl : ∀ u ∈ S, liftNo n u ≤ 2^k) : S.card ≤ k+1 := sparse_card hn hp hl

-- One N works simultaneously for ALL phases (of either sign), sources
-- and coordinates below the specified height.
example (hx : x%2=1) (hs : Simple n x) (hy : 0 < y) :
    (y:ℝ) * (∑ j ∈ range n, highTerm x y j)^25 ≤ 256 * 25000^25 :=
  high_bound hx hs hy
example (hx : x%2=1) (c : ℝ) (hc : ∃ n, c < cost n x) :
    ∃ N : ℕ, ∀ ⦃i : ℤ⦄ ⦃u : ℕ⦄ ⦃d : ℝ⦄, Point x i u d → d ≤ c →
      ∃ k : ℕ, (N:ℤ)-k = i ∧ U^[N] x = U^[k] u ∧ cost N x - cost k u = d :=
  common_time hx hc
example (hx : x%2=1) (c : ℝ) (hc : ∃ n, c < cost n x) :
    ∀ᶠ d in 𝓝 c, d ∈ future x i → d ≤ c ∧ (d < c → c ∈ futureUnits x (i+1)) :=
  future_local hx i hc
example (hx : x%2=1) (S : Set ℝ) (h₁ : units x i ⊆ S) (h₂ : S ⊆ future x i) :
    derivedSet S = futureUnits x (i+1) ∪ roof x := derived_sandwich hx h₁ h₂
example (hx : x%2=1) : (closure (future x i) ∩ Set.Iic (exactMin x i)).Finite :=
  finite_initial hx i
example (hx : x%2=1) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℤ)-k=i →
    cost n x - value k (U^[n] x) = floorAt x i := floor_eventual hx i
example (hx : x%2=1) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℤ)-k=i →
    inc k (U^[n] x) = share x i := inc_eventual hx i
example (h : z ∈ group n x) : Meets x z := group_safe h
example (h : r ∈ lengths n x) :
    period x ∈ lengths n x ∧ period x ≤ r ∧ Cyclic x := observed_length h
example (hx : Permanent x) : ∀ᶠ n in atTop, seen n x = tag x := seen_eventual x hx
example (hn : 0 < n) : group n 1 = {1} := singleton_one hn
example (hx : x ≠ 1) (hm : Meets x 1) : lengths n x = ∅ := unresolved hx hm
example (t : ℕ × ℕ) :
    let p := readBlock k (row k) (row (k+1)) t
    (p.1:ℝ)/p.2 = exp (observed (k+1) t) := readBlock_exact k t
example : 0 < cycleTotal ↔ ExtraCycle := cycleTotal_pos
example : 0 < escapeTotal ↔ AnyEscape := escapeTotal_pos

-- Extremal, signed, shortest and integer comparisons.
example (hk : n ≤ k) (hn : 0 < n) : least n ≤ least k := least_mono hn hk
example (hk : n ≤ k) (hn : 0 < n) : largest k ≤ largest n := largest_anti hn hk
example (hx : Admissible x) (hn : 0 < n) (hp : 0 < signed n x) :
    Win n x ∨ ∃ z, 1 < z ∧ 2*z < x ∧ Win n z ∧ U^[n] z = U^[n] x ∧ signed n x < score n z :=
  signed_dominance hx hn hp
example (hn : 0 < n) :
    IsLeast {x | Admissible x ∧ 0 < signed n x} (least n) := signed_least hn
example (hn : 0 < n) :
    IsGreatest {v | ∃ x, Admissible x ∧ signed n x = v} (peak n) := signed_peak hn
example (hx : x%2=1) (h : Shortest n x k z) :
    dur k z ≤ dur n x ∧ dur n x - dur k z ≠ 1 ∧
    z = 3^(n-k)*x / 2^(dur n x - dur k z) := shortest_clocks hx h
example (hw : Win (k+1) x) :
    2^dur (k+1) x ≤ 4*7^k ∧ k+1 ≤ dur (k+1) x ∧ dur (k+1) x < 3*(k+1) :=
  duration_bound hw
example : riseAt k = true ↔ least (k+1) < least (k+2) := riseAt_iff k
example : dropAt k = true ↔ largest (k+2) < largest (k+1) := dropAt_iff k

-- Fixed positions in the array, including positions with zero limiting mass.
example (p : ℕ × ℕ) : (0 < observed n p ↔ p.1 ∈ labels n ∧ seen n p.1 = p) :=
  observed_pos_iff n p
example (p : ℕ × ℕ) : ∀ᶠ n in atTop, (0 < observed n p ↔ 0 < limitArray p) :=
  support_stable p
example (p : ℕ × ℕ) (h : limitArray p = 0) : ∀ᶠ n in atTop, observed n p = 0 :=
  absent_stable h

-- Tails in an escaping component. The cutoff is inclusive.
example (hx : x%2=1) (he : Escapes x) :
    HasSum (fun k : ℕ => share x (i+k)) (infinityCost x - floorAt x i) :=
  tail_shares hx he i
example (hx : x%2=1) (he : Escapes x) :
    ∃ j ≥ i, 0 < share x j ∧ (∀ l, i ≤ l → l < j → share x l = 0) ∧
      ∃ z, Permanent z ∧ Source x j z ∧
        HasSum (fun k : ℕ => share x (i+k)) (infinityCost z) ∧
        IsGreatest {e | ∃ d ≥ i, ∃ u, Source x d u ∧ infinityCost u = e} (infinityCost z) :=
  tail_max hx he i
example (hx : x%2=1) (he : Escapes x) :
    IsLUB {e | ∃ z, Permanent z ∧ Meets x z ∧ infinityCost z = e} (component x) :=
  winner_lub hx he
example (hx : x%2=1) (he : Escapes x) :
    (∃ z, z%2=1 ∧ Meets x z ∧ infinityCost z = component x) ↔
      ∃ i : ℤ, IsLeast {j | 0 < share x j} i :=
  attained_iff_first hx he
example (hx : x%2=1) (he : Escapes x) : {z | Meets x z ∧ Permanent z}.Infinite :=
  escape_infinite hx he
example (hx : x%2=1) :
    {z | Meets x z ∧ Permanent z}.Finite ↔ ∃ k, U^[k] x ∈ periodicPts U :=
  finite_iff_cyclic hx

-- A given cycle. Test all its vertices even when an individual row is inactive.
example : turn x = (range (minimalPeriod U x)).image (fun j => U^[j] x) := rfl
example : Ready x n ↔ 0 < n ∧ ∀ y ∈ turn x, y ≤ 2*n+1 ∧
    cutoffProduct n * ((y:ℝ) - table n y) < y := Iff.rfl
example (hx : x%2=1) (hp : x ∈ periodicPts U) :
    ∀ᶠ n in atTop, Ready x n := eventually_ready hx hp
example (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n) (hk : n ≤ k) :
    Ready x k := h.later hx hp hk
example (hx : x%2=1) (hp : x ∈ periodicPts U) :
    (∑ y ∈ turn x, inc (n+1) y) - component x =
      ∑ y ∈ turn x, (value (n+1) (U y) - (value n y + toll y)) :=
  turn_excess hx hp n
example (hx : x%2=1) (hp : x ∈ periodicPts U) (hn : 0 < n) :
    exp (component x) ≤ ∏ y ∈ turn x, factor n y := turn_factor_lower hx hp hn
example (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n) :
    ∏ y ∈ turn x, factor n y = (2:ℝ)^dur (minimalPeriod U x) x / 3^minimalPeriod U x :=
  turn_product hx hp h
example (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n) (hy : y ∈ turn x) :
    value n (U y) = value (n-1) y + toll y := value_rotation hx hp h hy
example (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n) (hy : y ∈ turn x) :
    factor (n+1) (U y) = factor n y := factor_rotation hx hp h hy
example (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n) :
    z ∈ labels n ∧ U^[n] z ∈ turn x ↔ Meets x z ∧ Permanent z :=
  turn_labels hx hp h z
example (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n)
    (hw : Win n z) (hy : U^[n] z ∈ turn x) :
    Permanent z ∧ atom z = inc n (U^[n] z) := turn_permanent hx hp h hw hy
example : ((labels n).filter (fun z => U^[n] z ∈ turn x)).card ≤ minimalPeriod U x :=
  turn_bound x n
example (hx : x%2=1) (hp : x ∈ periodicPts U) :
    ∀ᶠ n in atTop, checkTurn (turn x) n (row n) = true := checkTurn_stops hx hp
example (hx : x%2=1) (hp : x ∈ periodicPts U)
    (h : checkTurn (turn x) (k+1) (row (k+1)) = true) :
    z ∈ turnStarts (turn x) k (row k) (row (k+1)) ↔ Meets x z ∧ Permanent z :=
  turnStarts_exact hx hp h z

end
end Restatements
