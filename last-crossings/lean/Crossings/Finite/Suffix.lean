module
public import Crossings.Finite.Run

/-! Suffix-minimum weights and the exact set of real last crossings.
Truncating a suffix can only increase its weights. This permits a
separate application to each block with its own terminal date. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {x N i j : ℕ} {β : ℝ}

def trough (x N i : ℕ) : ℝ := sInf (ht x '' Set.Icc i N) / Real.log 2

def Record (x N i : ℕ) : Prop := i < N ∧ bits (step^[i] x) < trough x N (i+1)

def records (x N : ℕ) : Finset ℕ := (range N).filter (Record x N)

def Near (x N : ℕ) (β : ℝ) (i : ℕ) : Prop :=
  bits (step^[i] x) - trough x N i ≤ β * bits (step^[i] x)

def suffixWeight (x N i : ℕ) : ℝ :=
  if i<N then 1 + (trough x N (i+1) - trough x N i) else 1

theorem trough_zero (x N : ℕ) : trough x N 0 = bitMin x N := by
  rw [trough,ht_min_eq,mul_div_cancel_right₀ _ log_two_pos.ne']

theorem trough_le (x : ℕ) (h : i ≤ j) (l : j ≤ N) :
    trough x N i ≤ bits (step^[j] x) := by
  apply (div_le_iff₀ log_two_pos).mpr
  rw [← ht_eq_bits]
  exact ht_min_le x ⟨h,l⟩

theorem trough_attained (x : ℕ) (h : i ≤ N) :
    ∃ j ∈ Set.Icc i N, trough x N i = bits (step^[j] x) := by
  obtain ⟨j,hj,e⟩ := ht_min x h
  exact ⟨j,hj,by rw [trough,← e]; rfl⟩

theorem le_trough (x : ℕ) (h : i ≤ N) {z : ℝ}
    (b : ∀ j, i ≤ j → j ≤ N → z ≤ bits (step^[j] x)) : z ≤ trough x N i := by
  obtain ⟨j,hj,e⟩ := trough_attained x h
  rw [e]
  exact b _ hj.1 hj.2

theorem trough_end (x N : ℕ) : trough x N N = bits (step^[N] x) := by
  obtain ⟨j,hj,e⟩ := trough_attained x (le_refl N)
  rwa [le_antisymm hj.2 hj.1] at e

theorem trough_nonneg (x : ℕ) (h : i ≤ N) : 0 ≤ trough x N i :=
  le_trough x h (fun _ _ _ => bits_nonneg _)

theorem trough_mono (x : ℕ) (h : i ≤ j) (l : j ≤ N) :
    trough x N i ≤ trough x N j :=
  le_trough x l (fun _ u v => trough_le x (h.trans u) v)

theorem trough_step (x : ℕ) (l : i < N) :
    trough x N i = min (bits (step^[i] x)) (trough x N (i+1)) := by
  refine le_antisymm (le_min (trough_le _ le_rfl l.le) (trough_mono _ (by omega) l))
    (le_trough _ l.le ?_)
  intro j h u
  rcases h.eq_or_lt with rfl|h
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (trough_le _ h u)

@[simp] theorem mem_records : i ∈ records x N ↔ Record x N i := by
  simp only [records,mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

theorem Record.at_min (r : Record x N i) : trough x N i = bits (step^[i] x) := by
  rw [trough_step _ r.1,min_eq_left r.2.le]

theorem Record.near (r : Record x N i) (hb : 0 ≤ β) : Near x N β i := by
  rw [Near,r.at_min,sub_self]
  exact mul_nonneg hb (bits_nonneg _)

theorem Record.lt (r : Record x N i) (l : i < j) (h : j ≤ N) :
    bits (step^[i] x) < bits (step^[j] x) :=
  r.2.trans_le (trough_le _ l h)

theorem records_injective (x N : ℕ) : Set.InjOn (fun i => step^[i] x) ↑(records x N) := by
  intro i hi j hj e
  dsimp only at e
  have a := mem_records.mp hi
  have b := mem_records.mp hj
  rcases lt_trichotomy i j with l|l|l
  · exact ((a.lt l b.1.le).ne (congrArg bits e)).elim
  · exact l
  · exact ((b.lt l a.1.le).ne (congrArg bits e.symm)).elim

theorem selected_iff (x N i : ℕ) (l : i < N) (a : ℝ) :
    IsGreatest {j | j ≤ N ∧ bits (step^[j] x) ≤ a} i ↔
      a ∈ Set.Ico (bits (step^[i] x)) (trough x N (i+1)) := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := trough_attained x l
    refine ⟨h.1.2,?_⟩
    rw [e]
    exact lt_of_not_ge fun he => (show i < j from hj.1).not_ge (h.2 ⟨hj.2,he⟩)
  · intro h
    refine ⟨⟨l.le,h.1⟩,?_⟩
    intro j hj
    exact le_of_not_gt fun lt => h.2.not_ge (le_trans (trough_le x lt hj.1) hj.2)

theorem record_iff :
    Record x N i ↔ ∃ a : ℝ, bitMin x N ≤ a ∧ a < bits (step^[N] x) ∧ hits x N a = i := by
  constructor
  · intro h
    exact ⟨_,bitMin_le x h.1.le,h.lt h.1 le_rfl,
      (hits_spec (bitMin_le x h.1.le)).unique
        ((selected_iff x N i h.1 _).mpr ⟨le_rfl,h.2⟩)⟩
  · rintro ⟨a,ha,hu,rfl⟩
    have lt := hits_lt ha hu
    have m := (selected_iff _ _ _ lt _).mp (hits_spec ha)
    exact ⟨lt,m.1.trans_lt m.2⟩

theorem trough_const (l : i < N) (h : ¬ Record x N i) :
    trough x N i = trough x N (i+1) := by
  rw [trough_step x l,min_eq_right]
  exact le_of_not_gt fun e => h ⟨l,e⟩

theorem suffix_range (x N i : ℕ) : 1 ≤ suffixWeight x N i ∧ suffixWeight x N i ≤ gamma := by
  unfold suffixWeight
  split
  next l =>
    refine ⟨le_add_of_nonneg_right (sub_nonneg.mpr (trough_mono x (by omega) l)),?_⟩
    by_cases a : Record x N i
    · rw [a.at_min]
      linarith [trough_le x (le_refl (i+1)) l,(bits_step x i).2]
    · rw [trough_const l a]
      linarith [gamma_range.1]
  next => exact ⟨le_rfl,gamma_range.1.le⟩

theorem suffix_bounded (x N : ℕ) : Bounded (suffixWeight x N) :=
  fun i => ⟨(suffix_range x N i).1,(suffix_range x N i).2.trans gamma_range.2.le⟩

theorem suffix_extra (x : ℕ) (l : i ≤ N) :
    extra (suffixWeight x N) i = trough x N i - bitMin x N := by
  induction i with
  | zero => simp [extra_zero,trough_zero]
  | succ i ih =>
    rw [extra_succ,ih (by omega),suffixWeight,ite_eq_left (show i < N from l)]
    ring

theorem suffix_extra_end (x N : ℕ) :
    extra (suffixWeight x N) N = bits (step^[N] x) - bitMin x N := by
  rw [suffix_extra x le_rfl,trough_end]

theorem suffix_mass (x N : ℕ) {D : Finset ℕ} (l : D ⊆ range N) (h : records x N ⊆ D) :
    mass (suffixWeight x N) D = D.card + (bits (step^[N] x) - bitMin x N) := by
  have full := suffix_extra_end x N
  unfold extra at full
  have s : mass (suffixWeight x N) (range N \ D) = ((range N \ D).card:ℝ) := by
    calc
      _ = ∑ _ ∈ range N \ D, (1:ℝ) := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨a,b⟩ := mem_sdiff.mp hi
        have e := mem_range.mp a
        have ne : ¬ Record x N i := fun z => b (h (mem_records.mpr z))
        rw [suffixWeight,ite_eq_left e,trough_const e ne,sub_self,add_zero]
      _ = _ := by simp
  have u : mass (suffixWeight x N) (range N \ D) + mass (suffixWeight x N) D =
      mass (suffixWeight x N) (range N) := sum_sdiff l
  rw [s,card_sdiff_of_subset l,Nat.cast_sub (card_le_card l),card_range] at u
  linarith

theorem truncate_trough (x : ℕ) {a L i N : ℕ} (l : a+L ≤ N) (u : i ≤ L) :
    trough x N (a+i) ≤ trough (step^[a] x) L i := by
  apply le_trough _ u
  intro j h jn
  rw [← iterate_add_apply,Nat.add_comm]
  exact trough_le _ (by omega) (by omega)

theorem truncate_near (x : ℕ) {a L i N : ℕ} (l : a+L ≤ N) (u : i ≤ L)
    (e : Near x N β (a+i)) : Near (step^[a] x) L β i := by
  rw [Near,← iterate_add_apply,Nat.add_comm i]
  exact (sub_le_sub_left (truncate_trough x l u) _).trans e

theorem truncate_weight (x : ℕ) {a L i N : ℕ} (l : a+L ≤ N) (u : i < L) :
    suffixWeight x N (a+i) ≤ suffixWeight (step^[a] x) L i := by
  have p : a+i < N := by omega
  by_cases r : Record x N (a+i)
  · have g := r.at_min
    have v := truncate_trough x l (show i+1 ≤ L from u)
    have w := trough_le (step^[a] x) (le_refl i) u.le
    rw [← iterate_add_apply,Nat.add_comm] at w
    rw [suffixWeight,suffixWeight,ite_eq_left p,ite_eq_left u,Nat.add_assoc]
    linarith
  · have e : suffixWeight x N (a+i) = 1 := by
      rw [suffixWeight,ite_eq_left p,trough_const p r,sub_self,add_zero]
    rw [e]
    exact (suffix_range _ _ _).1


variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}
    (W : Window U H J x)
    {D : ℕ → Finset ℕ} {β : ℕ → ℝ}

theorem trough_lim {i : ℕ → ℕ} {t : ℝ}
    (le : ∀ᶠ n in (U : Filter ℕ), i n ≤ J n) (lim : Lim U H i t) :
    Tendsto (fun n => trough (x n) (J n) (i n) / H n) U
      (𝓝 (low W.p t W.T / Real.log 2)) := by
  have l := W.low_lim (le.mono fun _ h => ⟨h,le_rfl⟩) lim W.duration
  simpa only [trough,div_right_comm _ (Real.log 2)] using l.div_const (Real.log 2)

theorem height_lim {i : ℕ → ℕ} {t : ℝ}
    (le : ∀ᶠ n in (U : Filter ℕ), i n ≤ J n) (lim : Lim U H i t) :
    Tendsto (fun n => bits (step^[i n] (x n)) / H n) U (𝓝 (W.p t / Real.log 2)) := by
  simpa only [bits,ht,div_right_comm _ (Real.log 2)] using
    (W.p_lim le lim).div_const (Real.log 2)

theorem suffix_stock {t : ℝ} (ht : t ∈ Set.Icc 0 W.T) :
    stock W (fun n => suffixWeight (x n) (J n)) t =
      (low W.p t W.T - W.h₀) / Real.log 2 := by
  have l := trough_lim W (Eventually.of_forall (W.date_le t)) (W.date_lim ht)
  have m := trough_lim W (Eventually.of_forall fun _ => Nat.zero_le _) (W.lim_const 0)
  have a := stock_date W (w:=fun n => suffixWeight (x n) (J n))
    (Eventually.of_forall fun _ => suffix_bounded _ _) t
  apply tendsto_nhds_unique a
  rw [sub_div]
  apply (l.sub m).congr
  intro n
  rw [suffix_extra _ (W.date_le _ _),trough_zero,sub_div]

theorem near_profile
    (sub : ∀ᶠ n in (U : Filter ℕ), D n ⊆ range (J n))
    (e : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ D n, Near (x n) (J n) (β n) i)
    (tβ : Tendsto β U (𝓝 0)) {t : ℝ} (mem : t ∈ cluster U H D) :
    W.p t = low W.p t W.T := by
  have p := cluster_sub W sub mem
  refine le_antisymm ?_ (low_le W.p_cont ⟨le_rfl,p.2⟩)
  obtain ⟨i,hi,li⟩ := mem
  have le := (hi.and sub).mono fun _ m => (mem_range.mp (m.2 m.1)).le
  have l := height_lim W le li
  have r := (trough_lim W le li).add (tβ.mul l)
  rw [zero_mul,add_zero] at r
  apply (div_le_div_iff_of_pos_right log_two_pos).mp
  refine le_of_tendsto_of_tendsto l r ?_
  filter_upwards [hi,e,W.grow_pos] with n hn a g
  have m := div_le_div_of_nonneg_right (a _ hn) g.le
  rw [sub_div,mul_div_assoc] at m
  linarith

theorem suffix_charges
    (sub : ∀ᶠ n in (U : Filter ℕ), D n ⊆ range (J n))
    (e : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ D n, Near (x n) (J n) (β n) i)
    (tβ : Tendsto β U (𝓝 0)) :
    Charges W (cluster U H D) (stock W (fun n => suffixWeight (x n) (J n))) 0
      (stock W (fun n => suffixWeight (x n) (J n)) W.T) := by
  have p := cluster_sub W sub
  have z {t : ℝ} (m : t ∈ cluster U H D) := near_profile W sub e tβ m
  let f := stock W (fun n => suffixWeight (x n) (J n))
  have eq {t : ℝ} (m : t ∈ cluster U H D) : f t * Real.log 2 = W.p t - W.h₀ := by
    unfold f
    rw [suffix_stock W (p m),div_mul_cancel₀ _ log_two_pos.ne',← z m]
  have last : f W.T * Real.log 2 = W.p W.T - W.h₀ := by
    unfold f
    rw [suffix_stock W ⟨W.T_nonneg,le_rfl⟩,div_mul_cancel₀ _ log_two_pos.ne',low_const]
  constructor
  · rw [sub_zero,last]
    exact le_rfl
  · intro t m
    rw [sub_zero,eq m]
    exact sub_le_sub_left (low_mono W.p_cont le_rfl (p m).1 (p m).2) _
  · intro s ms t mt le
    rw [sub_mul,eq mt,eq ms]
    linarith [low_mono W.p_cont (le_refl s) le (p mt).2,z ms]
  · intro t m
    rw [sub_mul,last,eq m]
    linarith [z m]


end Finite
end Crossings
