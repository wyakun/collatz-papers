module
public import Crossings.Finite.Examples
public import Crossings.Finite.Laws
public import Crossings.Finite.Small

/-! Evaluation with an exact integer cap and the bounded-run
specialization of the speed corollary. -/
@[expose] public section
namespace Crossings
namespace Finite
open Finset Function Filter Geometry
open scoped Topology

variable {L m x N : ℕ} {κ ξ η τ : ℝ}

/-- Reduced rationals whose maximum numerator or denominator is at most m.
The filter also handles representations in the box that were not reduced. -/
def inputs (m : ℕ) : Finset ℚ :=
  (((Finset.Icc (-(m:ℤ)) m) ×ˢ (Finset.Icc 1 m)).image
    (fun a => (a.1:ℚ)/a.2)).filter (fun r => ratSize r ≤ m)

def output (w : Bits L) (r : ℚ) : ℚ := (3^ones w * r + intercept L w) / 2^L

/-- The integer cap, supplied by the caller, makes the test exact also
when a term lies precisely on the height boundary. -/
def checkWord (w : Bits L) (m : ℕ) : Bool :=
  decide (∃ r ∈ inputs m, ratSize (output w r) ≤ m)

theorem size_le_iff (r : ℚ) (h : ℝ) :
    ratSize r ≤ ⌊Real.exp h⌋₊ ↔ ratHeight r ≤ h := by
  have pos : 0 < (ratSize r:ℝ) := by
    exact_mod_cast r.den_pos.trans_le (le_max_right r.num.natAbs r.den)
  rw [Nat.le_floor_iff (Real.exp_pos _).le,ratHeight,Real.log_le_iff_le_exp pos]

theorem checkWord_iff (w : Bits L) (κ : ℝ) :
    checkWord w ⌊Real.exp (κ*L)⌋₊ = true ↔ SmallWord w κ := by
  rw [checkWord,decide_eq_true_eq]
  constructor
  · rintro ⟨r,u,v⟩
    refine ⟨r,output w r,(size_le_iff _ _).mp (mem_filter.mp u).2,
      (size_le_iff _ _).mp v,?_⟩
    rw [output,mul_div_cancel₀ _ (by positivity)]
  · rintro ⟨r,s,hr,hs,e⟩
    refine ⟨r,mem_filter.mpr ⟨mem_candidates hr,(size_le_iff _ _).mpr hr⟩,?_⟩
    rw [output,← e,mul_div_cancel_left₀ _ (by positivity),size_le_iff]
    exact hs

def RunBound (x L m : ℕ) : Prop :=
  ∀ i, i+(m+1) ≤ L → ∃ j, i ≤ j ∧ j < i+(m+1) ∧ ¬IsOdd x j

def ShortRuns (x N m : ℕ) (κ : ℝ) : Prop :=
  ∀ i L, i+L ≤ N → SmallWord (word L (step^[i] x)) κ →
    RunBound (step^[i] x) L m

theorem RunBound.short (r : RunBound x N m) (κ : ℝ) : ShortRuns x N m κ := by
  intro i L l _ a h
  obtain ⟨j,u,v,e⟩ := r (i+a) (by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  refine ⟨b,by omega,by omega,?_⟩
  rwa [IsOdd,← iterate_add_apply,Nat.add_comm]

theorem nonodd_step {i : ℕ} (e : ¬IsOdd x i) : even x (i+1) = even x i + 1 := by
  have d := even_step x i
  unfold IsOdd at e
  rw [show step^[i] x%2=0 by omega,Nat.cast_zero,sub_zero] at d
  exact_mod_cast d

theorem RunBound.even_blocks (r : RunBound x L m) (j : ℕ) (le : j*(m+1) ≤ L) :
    j ≤ even x (j*(m+1)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Nat.succ_mul] at le ⊢
    obtain ⟨i,u,v,n⟩ := r _ le
    have b := (ih (by omega)).trans (even_mono x u)
    have h := even_mono x (show i+1 ≤ j*(m+1)+(m+1) from v)
    rw [nonodd_step n] at h
    omega

theorem RunBound.even_count (r : RunBound x L m) :
    L/(m+1) ≤ even x L :=
  (r.even_blocks _ (Nat.div_mul_le_self _ _)).trans (even_mono x (Nat.div_mul_le_self _ _))

theorem ShortRuns.word_bound (r : ShortRuns x N m κ) (e : 1 ≤ η*N) :
    WordBound x N κ (1/(m+1:ℝ)) η := by
  intro i L l sm
  have d := (r i L l sm).even_count
  have u : L < (even (step^[i] x) L+1)*(m+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m+1)).mp (Nat.lt_succ_of_le d)
  have b : (L:ℝ) < ((even (step^[i] x) L:ℝ)+1)*(m+1) := by exact_mod_cast u
  rw [one_div,inv_mul_eq_div]
  linarith [(div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr b]

theorem run_speed (m : ℕ) (hm : 2 ≤ m) : 1/((m:ℝ)+1) ≤ 1-1/gamma := by
  have e : (2:ℝ) ≤ m := by exact_mod_cast hm
  have b : 1/((m:ℝ)+1) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have u : 1/gamma ≤ 2/3 :=
    (div_le_iff₀ gamma_pos).mpr (by linarith [gamma_double])
  linarith

theorem run_two : 1/(gamma*(1-1/(2+1:ℝ))) = 3/(2*gamma) := by
  have g := gamma_pos
  field_simp
  ring

theorem Lawful.short_runs (law : Lawful) {k : ℕ} (hk : 0 < k) (C : Format) (s : ℕ)
    (R : ℝ) (p : 0 < κ) (hm : 2 ≤ m) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, LevelBound k C s false (gamma*(1-1/(m+1:ℝ))) τ
      (fun x N _ _ _ => bits x ≤ R*N ∧ ShortRuns x N m κ) β N₀ := by
  obtain ⟨β,pos,M,h⟩ := law.speed hk C s R p (run_speed _ hm) ht
  refine ⟨β,pos,max M ⌈1/β⌉₊,?_⟩
  intro N hn x hx a b band hyp B hb
  obtain ⟨l,u⟩ := max_le_iff.mp hn
  have d : 1 ≤ (N:ℝ)*β := (div_le_iff₀ pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr u))
  exact h N l x hx a b band ⟨hyp.1,hyp.2.word_bound (by rwa [mul_comm])⟩ B hb

theorem DiscountLaw.short_runs {F : DateHyp} (law : DiscountLaw F)
    {k : ℕ} (hk : 0 < k) (C : Format) (s : ℕ)
    (p : 0 < κ) (hm : 2 ≤ m) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, LevelBound k C s true (gamma*(1-1/(m+1:ℝ))) τ
      (fun x N a _ _ => F x N ∧ a = bitMin x N ∧ ShortRuns x N m κ) β N₀ := by
  obtain ⟨β,pos,M,h⟩ := law.speed hk C s p (run_speed _ hm) ht
  refine ⟨β,pos,max M ⌈1/β⌉₊,?_⟩
  intro N hn x hx a b band hyp B hb
  obtain ⟨l,u⟩ := max_le_iff.mp hn
  have d : 1 ≤ (N:ℝ)*β := (div_le_iff₀ pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr u))
  exact h N l x hx a b band ⟨hyp.1,hyp.2.1,hyp.2.2.word_bound (by rwa [mul_comm])⟩ B hb


theorem NoLong.mono {η' : ℝ} (h : NoLong x N κ η) (l : η ≤ η') : NoLong x N κ η' :=
  fun i L s e => h i L s ((mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)).trans e)

theorem DiscountLaw.full {F : DateHyp} (law : DiscountLaw F)
    {k : ℕ} (hk : 0 < k) (C : Format) (s : ℕ) (p : 0 < κ) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℕ, 0 < x →
      ∀ a b, Band x N a b → F x N → a = bitMin x N →
      NoLong x N κ β → ∀ B : Finset ℂ, B.card ≤ s →
      (max (b - a - τ*N) 0)^k ≤ (levelCount k C B x N a b β : ℝ) := by
  obtain ⟨β,pos,M,h⟩ := law.speed hk C s p le_rfl ht
  refine ⟨β,pos,M,?_⟩
  intro N hn x hx a b band f eq no B hb
  have u := no.bound (ξ:=1-1/gamma) (sub_le_self _ (div_nonneg zero_le_one gamma_pos.le))
  simpa only [gain,speed_endpoint,div_one,ite_true] using
    h N hn x hx a b band ⟨f,eq,u⟩ B hb

end Finite
end Crossings
