module
public import Crossings.Finite.Observation
public import Crossings.Geometry.Cut

/-! Integer and noisy level selection. Working with bits in finite
windows, and converting back to natural logarithms on passage to a limit. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {k x N : ℕ} {C : Format} {B : Finset ℂ} {a b β β' : ℝ}

theorem bits_nonneg (x : ℕ) : 0 ≤ bits x :=
  div_nonneg (ht_nonneg x 0) log_two_pos.le

theorem bits_one {x : ℕ} (hx : 0 < x) : 1 ≤ bits x := by
  rw [bits,le_div_iff₀ log_two_pos,one_mul]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ x+1 by omega))

theorem bits_mono : Monotone bits := by
  intro m n h
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (by gcongr)) log_two_pos.le

theorem bits_step (x i : ℕ) :
    -1 ≤ bits (step^[i+1] x) - bits (step^[i] x) ∧
      bits (step^[i+1] x) - bits (step^[i] x) ≤ gamma-1 := by
  obtain ⟨a,b⟩ := step_rates x i
  rw [ht_eq_bits,ht_eq_bits] at a b
  rw [log_rate,← gamma_log_two] at b
  constructor <;> apply (mul_le_mul_iff_left₀ log_two_pos).mp <;> linarith

theorem bits_rates (x : ℕ) {i j : ℕ} (le : i ≤ j) :
    -((j:ℝ)-i) ≤ bits (step^[j] x) - bits (step^[i] x) ∧
    bits (step^[j] x) - bits (step^[i] x) ≤ (gamma-1)*((j:ℝ)-i) := by
  obtain ⟨a,b⟩ := rates x le
  rw [ht_eq_bits,ht_eq_bits] at a b
  rw [log_rate,← gamma_log_two] at b
  constructor <;> apply (mul_le_mul_iff_left₀ log_two_pos).mp <;> linarith

theorem bits_dist (x i j : ℕ) :
    |bits (step^[i] x) - bits (step^[j] x)| ≤ |(i:ℝ) - j| := by
  have h := ht_dist x i j
  rw [ht_eq_bits,ht_eq_bits,Real.dist_eq,Real.dist_eq,← sub_mul,abs_mul,
    abs_of_pos log_two_pos,mul_comm (Real.log 2)] at h
  exact (mul_le_mul_iff_left₀ log_two_pos).mp h

theorem bitMin_spec (x N : ℕ) :
    IsLeast ((fun i => bits (step^[i] x)) '' Set.Icc 0 N) (bitMin x N) := by
  obtain ⟨k,hk,eq⟩ := ht_min x (Nat.zero_le N)
  have l : IsLeast ((fun i => bits (step^[i] x)) '' Set.Icc 0 N) (bits (step^[k] x)) := by
    refine ⟨⟨k,hk,rfl⟩,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    have h := eq.trans_le (ht_min_le x hj)
    rw [ht_eq_bits,ht_eq_bits] at h
    exact (mul_le_mul_iff_left₀ log_two_pos).mp h
  unfold bitMin
  rwa [l.csInf_eq]

theorem bitMin_le (x : ℕ) {i N : ℕ} (hi : i ≤ N) :
    bitMin x N ≤ bits (step^[i] x) :=
  (bitMin_spec x N).2 ⟨i,⟨Nat.zero_le _,hi⟩,rfl⟩

theorem bitMin_nonneg (x N : ℕ) : 0 ≤ bitMin x N := by
  obtain ⟨_,_,e⟩ := (bitMin_spec x N).1
  exact e ▸ bits_nonneg _

theorem ht_min_eq (x N : ℕ) :
    sInf (ht x '' Set.Icc 0 N) = bitMin x N * Real.log 2 := by
  apply IsLeast.csInf_eq
  obtain ⟨k,hk,e⟩ := (bitMin_spec x N).1
  dsimp only at e
  refine ⟨⟨k,hk,by rw [ht_eq_bits,e]⟩,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  rw [ht_eq_bits]
  exact mul_le_mul_of_nonneg_right (bitMin_le x hj.2) log_two_pos.le

theorem hits_mono (x N : ℕ) : Monotone (hits x N) :=
  fun _ _ h => last_mono x N (mul_le_mul_of_nonneg_right h log_two_pos.le)

theorem hits_spec (ha : bitMin x N ≤ a) :
    IsGreatest {i | i ≤ N ∧ bits (step^[i] x) ≤ a} (hits x N a) := by
  obtain ⟨k,hk,e⟩ := (bitMin_spec x N).1
  dsimp only at e
  have h : ht x k ≤ a * Real.log 2 := by
    rw [ht_eq_bits,e]
    exact mul_le_mul_of_nonneg_right ha log_two_pos.le
  refine ⟨⟨last_le _ _ _,?_⟩,?_⟩
  · apply (mul_le_mul_iff_left₀ log_two_pos).mp
    rw [← ht_eq_bits]
    exact last_mem hk.2 h
  · intro i hi
    apply le_last x hi.1
    rw [ht_eq_bits]
    exact mul_le_mul_of_nonneg_right hi.2 log_two_pos.le

theorem hits_lt (ha : bitMin x N ≤ a) (hu : a < bits (step^[N] x)) :
    hits x N a < N := by
  have h := (hits_spec ha).1
  exact h.1.lt_of_ne fun e => hu.not_ge (e ▸ h.2)

theorem hits_next (ha : bitMin x N ≤ a) (hu : a < bits (step^[N] x)) :
    a < bits (step^[hits x N a+1] x) :=
  lt_of_not_ge fun h => Nat.not_succ_le_self _ ((hits_spec ha).2 ⟨hits_lt ha hu,h⟩)

theorem hits_odd (ha : bitMin x N ≤ a) (hu : a < bits (step^[N] x)) :
    step^[hits x N a] x % 2 = 1 := by
  have h : step^[hits x N a] x < step^[hits x N a+1] x := lt_of_not_ge
    (fun h => (hits_next ha hu).not_ge ((bits_mono h).trans (hits_spec ha).1.2))
  rw [iterate_succ_apply'] at h
  have aux (m : ℕ) (hm : m < step m) : m % 2 = 1 := by
    unfold step at hm
    split at hm <;> omega
  exact aux _ h

theorem hits_strict (band : Band x N a b) :
    StrictMonoOn (fun m : ℕ => hits x N m) ↑(levels a b) := by
  intro i hi j hj hij
  have he := mem_levels.mp hi
  have hu := mem_levels.mp hj
  have h := hits_next (band.1.trans he.1.le) (he.2.trans_le band.2.2)
  have v := (hits_spec (band.1.trans he.1.le)).1.2
  have w := (bits_step x (hits x N i)).2
  have ij : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  apply (hits_spec (band.1.trans hu.1.le)).2
  exact ⟨hits_lt (band.1.trans he.1.le) (he.2.trans_le band.2.2),
    by linarith [gamma_range.2]⟩

/-- The selector may use an arbitrary erroneous height at every date. -/
theorem noisy_bracket {h : ℝ} (lo : bitMin x N ≤ a-h) {f : ℕ → ℝ}
    (err : ∀ i ≤ N, |f i - bits (step^[i] x)| ≤ h) {j : ℕ}
    (sel : IsGreatest {i | i ≤ N ∧ f i ≤ a} j) :
    hits x N (a-h) ≤ j ∧ j ≤ hits x N (a+h) := by
  obtain ⟨hN,hb⟩ := (hits_spec lo).1
  have hp := (abs_nonneg _).trans (err 0 (Nat.zero_le N))
  exact ⟨sel.2 ⟨hN,by linarith [(abs_le.mp (err _ hN)).2]⟩,
    (hits_spec (lo.trans (by linarith))).2
      ⟨sel.1.1,by linarith [sel.1.2,(abs_le.mp (err _ sel.1.1)).1]⟩⟩

theorem Reaches.mono {m j : ℕ} {h h' : ℝ}
    (r : Reaches x N h m j) (le : h ≤ h') : Reaches x N h' m j := by
  obtain ⟨i,a,b,c,d⟩ := r
  exact ⟨i,(hits_mono _ _ (sub_le_sub_left le _)).trans a,
    b.trans (hits_mono _ _ (add_le_add_right le _)),c,d.trans le⟩

theorem Robust.mono {B' : Finset ℂ} {X : ℕ → Point}
    {R R' : ℕ → ℕ → Prop} {h h' : ℕ → ℝ} {v : Fin k → ℕ}
    (p : Robust C B X R h v) (sub : B' ⊆ B)
    (rel : ∀ i j, R' i j → R i j) (le : ∀ i, h' i ≤ h i) :
    Robust C B' X R' h' v := by
  refine ⟨p.1,?_⟩
  intro j hj
  obtain ⟨inj,pass⟩ := p.2 j (fun i => rel _ _ (hj i))
  exact ⟨inj,fun c hc => (pass c (fun i => (hc i).trans (le _))).mono sub le_rfl⟩

theorem Levels.mono {B' : Finset ℂ} {v : Fin k → ℕ}
    (p : Levels C B x N a b β v) (sub : B' ⊆ B) (le : β' ≤ β) :
    Levels C B' x N a b β' v := by
  have l := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) N)
  refine ⟨fun i => ⟨(p.1 i).1.trans_le (sub_le_sub_left l _),
    (add_le_add_right l _).trans_lt (p.1 i).2⟩,?_⟩
  exact p.2.mono sub (fun _ _ h => h.mono l) (fun _ => l)

theorem Dates.mono {B' : Finset ℂ} {X : ℕ → Point} {h h' : ℕ → ℝ}
    {v : Fin k → ℕ} (p : Dates C B X N h v) (sub : B' ⊆ B)
    (le : ∀ i, h' i ≤ h i) : Dates C B' X N h' v :=
  Robust.mono p sub (fun _ _ a => ⟨a.1,a.2.trans (le _)⟩) le

theorem Exact.mono {B' : Finset ℂ} {v : Fin k → ℕ}
    (p : Exact C B x N β v) (sub : B' ⊆ B) (le : β' ≤ β) :
    Exact C B' x N β' v :=
  ⟨p.1,p.2.1,fun bad => p.2.2 (bad.mono sub
    (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)))⟩

theorem Levels.exact {v : Fin k → ℕ} (p : Levels C B x N a b β v)
    (band : Band x N a b) (hb : 0 ≤ β) : Exact C B x N β v := by
  let j := fun i => hits x N (v i)
  have h0 : 0 ≤ β*N := by positivity
  have hj : ∀ i, Reaches x N (β*N) (v i) (j i) := by
    intro i
    exact ⟨j i,hits_mono _ _ (sub_le_self _ h0),hits_mono _ _ (le_add_of_nonneg_right h0),
      hits_lt (band.1.trans ((p.1 i).1.le.trans (sub_le_self _ h0)))
        ((le_add_of_nonneg_right h0).trans_lt ((p.1 i).2.trans_le band.2.2)),by simpa only [sub_self,abs_zero] using h0⟩
  obtain ⟨inj,pass⟩ := p.2.2 j hj
  exact ⟨p.2.1,inj,(pass _ (fun _ => le_rfl)).1⟩

theorem levelCount_le_exactCount (k : ℕ) (C : Format) (B : Finset ℂ)
    (band : Band x N a b) (hb : 0 ≤ β) :
    levelCount k C B x N a b β ≤ exactCount k C B x N a b β :=
  number_mono fun _ _ p => p.exact band hb


theorem levels_card (ha : 0 ≤ a) (hab : a < b) :
    b-a-1 ≤ ((levels a b).card : ℝ) ∧ ((levels a b).card : ℝ) ≤ b-a+1 := by
  have e : levels a b = Finset.Ico (⌊a⌋₊+1) ⌈b⌉₊ := by
    ext m
    simp [Nat.lt_ceil, Nat.floor_lt ha]
  have h : ⌊a⌋₊+1 ≤ ⌈b⌉₊ :=
    (Nat.floor_lt ha).mpr (hab.trans_le (Nat.le_ceil _))
  rw [e,Nat.card_Ico,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith [Nat.floor_le ha,Nat.lt_floor_add_one a,Nat.le_ceil b,
    Nat.ceil_lt_add_one (ha.trans hab.le)]

theorem Band.left_nonneg (band : Band x N a b) : 0 ≤ a :=
  (bitMin_nonneg x N).trans band.1

theorem Band.width (band : Band x N a b) :
    b - a ≤ (gamma-1)*N := by
  obtain ⟨i,hi,e⟩ := (bitMin_spec x N).1
  dsimp only at e
  have h := (bits_rates x hi.2).2
  linarith [band.1,band.2.2,mul_nonneg (sub_nonneg.mpr gamma_range.1.le)
    (Nat.cast_nonneg (α:=ℝ) i)]

theorem Band.to_left (band : Band x N a b) : bits x ≤ a + N := by
  obtain ⟨i,hi,e⟩ := (bitMin_spec x N).1
  dsimp only at e
  have h := (bits_rates x (Nat.zero_le i)).1
  simp only [Nat.cast_zero,iterate_zero,id_eq] at h
  linarith [band.1,show (i:ℝ) ≤ N by exact_mod_cast hi.2]

theorem Band.to_right (band : Band x N a b) : b ≤ bits x + (gamma-1)*N := by
  have h := (bits_rates x (Nat.zero_le N)).2
  simp only [Nat.cast_zero,iterate_zero,id_eq] at h
  linarith [band.2.2]

theorem Band.bounded (band : Band x N a b) (h : 0 < b/gamma-a) :
    bits x ≤ 2*N := by
  have gp := gamma_range.1
  have g : 0 < gamma := by linarith
  have gh := (lt_div_iff₀ g).mp (sub_pos.mp h)
  have ha : a ≤ N := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr gp)).mp
    linarith [band.width]
  linarith [band.to_left]


end Finite
end Crossings
