module
import CollatzRank

/-! Statement checks independent of the proof modules. These examples
pin the matrix dimensions, clocks, scales, time origin, and numerical
constants. No example here is imported by the library. -/

open CollatzRank Polynomial Real Filter
open scoped Topology

variable (x : ℤ) (u : ℕ → ℚ) (t : ℕ → ℕ) (N d b : ℕ)

example : orbit x 0 = x := rfl
example : orbit x (N+1) = if orbit x N % 2 = 0 then orbit x N / 2
    else (3*orbit x N+1)/2 := rfl
example : evenCount x 0 = 0 ∧ oddCount x 0 = 0 := ⟨rfl,rfl⟩
example : evenCount x (N+1) = if orbit x N % 2 = 0 then evenCount x N+1
    else evenCount x N := rfl
example : oddCount x (N+1) = if orbit x N % 2 = 0 then oddCount x N
    else oddCount x N+1 := rfl
example : table x true N = if orbit x N % 2 = 0 then 0 else 3^evenCount x N := rfl
example : table x false N = if orbit x N % 2 = 0 then 3*3^evenCount x N else 0 := rfl
example : wordRank u N d =
    (Matrix.of fun i : Fin (N-d) => fun j : Fin (d+1) => u (i.val+j.val)).rank := rfl
example : centralRank u N = wordRank u N ((N-1)/2) := rfl
example : stateRank x N = centralRank (fun i => (orbit x i:ℚ)) (N+1) := rfl
example : tableRank x true N = centralRank (fun i => (table x true i:ℚ)) N := rfl
example : observedRank x t N = centralRank (fun i => (orbit x (t i):ℚ)) (N+1) := rfl
example : bestRank x N =
    min (stateRank x N) (min (tableRank x false N) (tableRank x true N)) := rfl
example : totalHeight x N = ∑ i ∈ Finset.range N, logb 2 (orbit x (i+1)) := rfl
example (c : ℚ) : ValidScale false c ↔ c = 1 := by
  exact ⟨fun h => h.2 rfl,by rintro rfl; exact ⟨one_ne_zero,fun _ => rfl⟩⟩
example (c : ℚ) : ValidScale true c ↔ c ≠ 0 := by simp [ValidScale]
example : OrbitPeriodic x ↔ ∃ a p : ℕ, 0 < p ∧ ∀ j, orbit x (a+p+j) = orbit x (a+j) := Iff.rfl
example (n r : ℕ) : orderBound n r =
    Nat.lcmUpto (2*r) * (2*n^2)^(n/(r+1)) := rfl
example (m : ℕ) : periodFactor false m = 1 ∧ periodFactor true m = m := ⟨rfl,rfl⟩

/- No assumed cycle, recurrence, height bound or restriction on roots. -/
example (hx : 0 < x) (hr : stateRank x N ≤ d)
    (hl : d*(d+3)/2 ≤ N) (hs : (x+1)*3^(d-1) < 2^(N-d+1)) :
    ReturnData x (fun i => (orbit x i:ℚ)) false (N+1) :=
  state_return_data hx hr hl hs

example (o : Bool) (hx : 0 < x) (hr : tableRank x o N ≤ d)
    (hl : d*(d+3)/2 ≤ N) (hs : (x+1)*5^d < 2^(N-d)) :
    ReturnData x (fun i => (table x o i:ℚ)) true N :=
  table_return_data o hx hr hl hs

/- Return both times from the word and any monic solution at width k. -/
example (o : Bool) (hx : 0 < x) (hr : tableRank x o N ≤ d)
    (hl : d*(d+3)/2 ≤ N) (hs : (x+1)*5^d < 2^(N-d))
    (Q : ℚ[X]) (hQ : Q.Monic) (hd : Q.natDegree ≤ tableRank x o N)
    (hk : ∀ i < N-tableRank x o N, act Q (fun j => (table x o j:ℚ)) i = 0) :
    FirstReturn x (readReturn true Q).1 (readReturn true Q).2 :=
  (table_return_data o hx hr hl hs).readReturn_correct hQ hd hk

example (hx : 0 < x) (hr : stateRank x N ≤ d)
    (hl : d*(d+3)/2 ≤ N) (hs : (x+1)*3^(d-1) < 2^(N-d+1))
    (Q : ℚ[X]) (hQ : Q.Monic) (hd : Q.natDegree ≤ stateRank x N)
    (hk : ∀ i < N+1-stateRank x N, act Q (fun j => (orbit x j:ℚ)) i = 0) :
    FirstReturn x (readReturn false Q).1 (readReturn false Q).2 :=
  (state_return_data hx hr hl hs).readReturn_correct hQ hd hk

/- The precise version of the assertion about states in the abstract. -/
example (hx : 0 < x) (k : ℕ) (hk : k = stateRank x N)
    (hl : k*(k+3)/2 ≤ N) (hs : (x+1)*3^(k-1) < 2^(N-k+1)) :
    ∃ a p, FirstReturn x a p ∧ a < k ∧ a+p ≤ 2^k ∧
      let m := k-a
      log p ≤ 8*√(√(2*(m:ℝ))*log (2*(m:ℝ))) := by
  obtain ⟨P,a,p,D,hP,he,hf,_,ha,hb,_⟩ := state_recovery hx hk.ge hl hs
  have hPk : P.natDegree = k := he.trans hk.symm
  have h := (state_period_cost hx hf hP).2.2
  rw [hPk] at h ha hb
  exact ⟨a,p,hf,ha,hb,h⟩

example (hx : 0 < x) :
    OrbitPeriodic x ↔ liminf
      (fun n => ENNReal.ofReal ((bestRank x n:ℝ) / √(n:ℝ))) atTop < ENNReal.ofReal (√2) :=
  rank_dichotomy hx

example (hx : 0 < x) (h₀ : t 0 = 0) (hb : 1 ≤ b)
    (ht : ∀ i < N, t i + b ≤ t (i+1))
    (ho : ∀ i < N, oddCount x (t (i+1)) - oddCount x (t i) ≤ b) :
    let r := centralRank (fun i => (orbit x (t i):ℚ)) (N+1)
    (∀ i ≤ N, orbit x (t i)+1 ≤ (x+1)^3 * 2^(19*(b*r))) ∧
    (∀ j ≤ t N, orbit x j+1 ≤ (x+1)^3 * 2^(20*(b*r))) :=
  ⟨sampled_peak hx h₀ hb ht ho,sampled_full_peak hx h₀ hb ht ho⟩

example (hx : 0 < x) : ∀ j ≤ N,
    logb 2 (orbit x j) ≤ logb 2 3 * logb 2 ((x:ℝ)+1) +
      4 * logb 2 3 * minTableRank x N + 2 * logb 2 (2*(minTableRank x N:ℝ)+1) :=
  rank_peak_height hx N

example (hx : 0 < x) {a p : ℕ} (h : FirstReturn x a p) :
    (∑ i ∈ Finset.range p, 1 / (orbit x (a+i):ℝ)) ≤ 120 := by
  simpa only [orbit_add] using
    reciprocal_sum_bound (orbit_pos hx a) h.distinct_path h.on_cycle

example (o : Bool) :
    tableRank x o N ≤ tableRank x (!o) N + 1 :=
  (compare_tables x N o).1.trans (compare_tables x N (!o)).2

/- The only external statement is compared with its full formula.
The example below supplies no witness or proof for BLS. -/
example : BLS = (∃ H₀ : ℕ, ∀ a b c : ℤ, H₀ < max a.natAbs b.natAbs →
    ((max a.natAbs b.natAbs : ℕ) : ℝ)^(-(4.116201:ℝ)) <
      |a*log 2 + b*log 3 + c|) := rfl

example (sep : BLS) :
    ∃ H₀ : ℕ, ∀ {x : ℤ} {a p m : ℕ}, 0 < x → FirstReturn x a p →
      H₀ < m → p ∣ cycleEvens x a p * m → (p:ℝ) < 40*(m:ℝ)^(5.116201:ℝ) :=
  weighted_polynomial sep

/- No divisibility hypothesis is needed when starting with the weighted
finite test. The threshold remains uniform in the data. -/
example (sep : BLS) :
    ∃ H₀ : ℕ, ∀ (x : ℤ) (o : Bool) (N d : ℕ), 0 < x → tableRank x o N ≤ d →
      d*(d+3)/2 ≤ N → (x+1)*5^d < 2^(N-d) →
      ∃ a p, FirstReturn x a p ∧
        let m := tableRank x o N-a
        H₀ < m → (p:ℝ) < 40*(m:ℝ)^(5.116201:ℝ) := by
  obtain ⟨H₀,h⟩ := weighted_polynomial sep
  refine ⟨H₀,?_⟩
  intro y o M k hy hr hM hs
  obtain ⟨a,p,hf,_,_,_,_,_,hd,_⟩ := table_rank_gap o hy hr hM hs
  exact ⟨a,p,hf,fun hm => h hy hf hm hd⟩
