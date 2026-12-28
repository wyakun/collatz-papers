module
public import Crossings.Finite.Cluster

/-! Weighted packing for both moving-scale applications.
The additional charge can be the marked steps or the changes in the
suffix minimum. Only interval sums and an endpoint estimate are needed. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry MeasureTheory
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}
    {D : ℕ → Finset ℕ} {L : Family} {Q : ℝ → ℝ → Prop}
    {w : ℕ → ℕ → ℝ}

def mass (w : ℕ → ℝ) (A : Finset ℕ) : ℝ := ∑ i ∈ A, w i

def Bounded (w : ℕ → ℝ) : Prop := ∀ i, 1 ≤ w i ∧ w i ≤ 2

theorem Bounded.nn {w : ℕ → ℝ} (h : Bounded w) (i : ℕ) : 0 ≤ w i :=
  zero_le_one.trans (h i).1

theorem mass_mono {w : ℕ → ℝ} {A B : Finset ℕ} (h : Bounded w) (sub : A ⊆ B) :
    mass w A ≤ mass w B := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => h.nn _)

theorem mass_nonneg {w : ℕ → ℝ} (h : Bounded w) (A : Finset ℕ) : 0 ≤ mass w A :=
  sum_nonneg (fun _ _ => h.nn _)

theorem mass_union {w : ℕ → ℝ} (h : Bounded w) (A B : Finset ℕ) :
    mass w (A ∪ B) ≤ mass w A + mass w B := by
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (mass_nonneg h _)

theorem mass_le {w : ℕ → ℝ} (h : Bounded w) (A : Finset ℕ) :
    mass w A ≤ A.card * (2:ℝ) := by
  simpa [mass] using (sum_le_sum (s:=A) fun i _ => (h i).2)

theorem card_le_mass {w : ℕ → ℝ} (h : Bounded w) (A : Finset ℕ) :
    (A.card:ℝ) ≤ mass w A := by
  simpa [mass] using (sum_le_sum (s:=A) fun i _ => (h i).1)

def extra (w : ℕ → ℝ) (m : ℕ) : ℝ := mass w (range m) - m

theorem extra_le {w : ℕ → ℝ} (h : Bounded w) (m : ℕ) :
    0 ≤ extra w m ∧ extra w m ≤ m := by
  have l := card_le_mass h (range m)
  have u := mass_le h (range m)
  rw [card_range] at l u
  unfold extra
  constructor <;> linarith

theorem mass_Ico {w : ℕ → ℝ} {i j : ℕ} (le : i ≤ j) :
    mass w (Finset.Ico i j) = ((j:ℝ)-i) + (extra w j - extra w i) := by
  unfold extra mass
  rw [sum_Ico_eq_sub _ le]
  ring

theorem extra_lipschitz {w : ℕ → ℝ} (h : Bounded w) (i j : ℕ) :
    |extra w i - extra w j| ≤ |(i:ℝ)-j| := by
  wlog le : j ≤ i generalizing i j
  · rw [abs_sub_comm,abs_sub_comm (i:ℝ)]
    exact this _ _ (le_of_not_ge le)
  have l := card_le_mass h (Finset.Ico j i)
  have u := mass_le h (Finset.Ico j i)
  rw [Nat.card_Ico,Nat.cast_sub le,mass_Ico le] at l u
  rw [abs_of_nonneg (show (0:ℝ) ≤ i-j by exact sub_nonneg.mpr (by exact_mod_cast le)),
    abs_le]
  constructor <;> linarith [show (j:ℝ) ≤ i by exact_mod_cast le]

variable (W : Window U H J x)
    (hw : ∀ᶠ n in (U : Filter ℕ), Bounded (w n))
    (sub : ∀ᶠ n in (U : Filter ℕ), D n ⊆ Finset.range (J n))

def stock (W : Window U H J x) (w : ℕ → ℕ → ℝ) (t : ℝ) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => extra (w n) (W.date t n) / H n)

def density (U : Ultrafilter ℕ) (H : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (D : ℕ → Finset ℕ) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => mass (w n) (D n) / H n)

include W hw in
theorem stock_date (t : ℝ) :
    Tendsto (fun n => extra (w n) (W.date t n) / H n) U (𝓝 (stock W w t)) := by
  apply ultra_sandwich (tendsto_const_nhds (x:=(0:ℝ))) W.duration
  filter_upwards [hw,W.grow_pos] with n h g
  obtain ⟨a,b⟩ := extra_le h (W.date t n)
  exact ⟨div_nonneg a g.le,div_le_div_of_nonneg_right
    (b.trans (Nat.cast_le.mpr (W.date_le t n))) g.le⟩

include W hw in
theorem stock_lim {i : ℕ → ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 W.T) (li : Lim U H i t) :
    Tendsto (fun n => extra (w n) (i n) / H n) U (𝓝 (stock W w t)) := by
  have l := stock_date W hw t
  have y : Tendsto (fun n => (extra (w n) (i n) - extra (w n) (W.date t n)) / H n)
      U (𝓝 0) := by
    have e := (li.sub (W.date_lim ht)).abs
    rw [sub_self,abs_zero] at e
    apply squeeze_zero_norm' _ e
    filter_upwards [W.grow_pos,hw] with n g h
    rw [Real.norm_eq_abs,abs_div,← sub_div,abs_div,abs_of_pos g]
    exact div_le_div_of_nonneg_right (extra_lipschitz h _ _) g.le
  simpa only [sub_div,sub_add_cancel,zero_add] using y.add l

include W hw sub in
theorem density_lim :
    Tendsto (fun n => mass (w n) (D n) / H n) U (𝓝 (density U H w D)) := by
  apply ultra_sandwich (tendsto_const_nhds (x:=(0:ℝ))) (W.duration.mul_const 2)
  filter_upwards [hw,W.grow_pos,sub] with n h g s
  refine ⟨div_nonneg (mass_nonneg h _) g.le,?_⟩
  rw [← mul_div_right_comm]
  apply div_le_div_of_nonneg_right _ g.le
  exact (mass_le h _).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card s).trans (card_range _).le)) (by norm_num))

def cellMass (W : Window U H J x) (w : ℕ → ℕ → ℝ) (L : Family) (n : ℕ) : ℝ :=
  weight (fun l r => mass (w n) (Finset.Ico (W.date l n) (W.date r n))/H n) L

def increment (f : ℝ → ℝ) (l r : ℝ) : ℝ := f r - f l

include W hw in
theorem cellMass_lim {a : ℝ} (ha : 0 ≤ a) (pack : Packed Q a W.T L) :
    Tendsto (cellMass W w L) U (𝓝 (len L + weight (increment (stock W w)) L)) := by
  induction L generalizing a with
  | nil =>
    simp only [len_nil,weight_nil,add_zero]
    exact tendsto_const_nhds
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at pack
    obtain ⟨al,lr,_,pr⟩ := pack
    have hl : l ∈ Set.Icc 0 W.T := ⟨ha.trans al,lr.trans pr.le⟩
    have hr : r ∈ Set.Icc 0 W.T := ⟨hl.1.trans lr,pr.le⟩
    have t := ((W.date_lim hr).sub (W.date_lim hl)).add
      ((stock_date W hw r).sub (stock_date W hw l))
    rw [len_cons,weight_cons,add_add_add_comm]
    apply (t.add (ih hr.1 pr)).congr'
    filter_upwards [W.grow_pos] with n g
    have le : W.date l n ≤ W.date r n :=
      min_le_min le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_right lr g.le))
    rw [cellMass,cellMass,weight_cons,mass_Ico le,add_div,sub_div,sub_div]

include W hw in
theorem cells_le (L : Family) : ∀ᶠ n in (U : Filter ℕ),
    mass (w n) (cells W n L) / H n ≤ cellMass W w L n := by
  filter_upwards [hw,W.grow_pos] with n h g
  induction L with
  | nil => simp [mass,cells,cellMass]
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [cells,cellMass,weight_cons]
    refine (div_le_div_of_nonneg_right (mass_union h _ _) g.le).trans ?_
    rw [add_div]
    exact add_le_add le_rfl ih

include W hw sub in
theorem density_selected (pack : Packed Q 0 W.T L) {r : ℝ}
    (small : volume.real (cluster U H D \ covered L) < r) :
    density U H w D ≤ len L + weight (increment (stock W w)) L + r*2 := by
  refine le_of_tendsto_of_tendsto (density_lim W hw sub)
    ((cellMass_lim W hw le_rfl pack).add_const (r*2)) ?_
  filter_upwards [hw,W.grow_pos,residual_count W sub pack small,cells_le W hw L]
    with n h g e b
  have incl : D n ⊆ cells W n L ∪ (D n \ cells W n L) := by
    intro i hi
    by_cases mem : i ∈ cells W n L
    · exact mem_union.mpr (Or.inl mem)
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hi,mem⟩))
  have l := (mass_mono h incl).trans ((mass_union h _ _).trans
    (add_le_add le_rfl (mass_le h _)))
  refine (div_le_div_of_nonneg_right l g.le).trans ?_
  rw [add_div,mul_div_right_comm]
  exact add_le_add b (mul_le_mul_of_nonneg_right e.le (by norm_num))

/-- Endpoint costs in bits, against the natural-log profile. -/
structure Charges (W : Window U H J x) (K : Set ℝ) (f : ℝ → ℝ) (u v : ℝ) : Prop where
  total : W.p W.T - low W.p 0 W.T ≤ (v-u)*Real.log 2
  first : ∀ t ∈ K, W.p t - low W.p 0 t ≤ (f t-u)*Real.log 2
  middle : ∀ s ∈ K, ∀ t ∈ K, s ≤ t → W.p t - low W.p s t ≤ (f t-f s)*Real.log 2
  last : ∀ t ∈ K, W.p W.T - low W.p t W.T ≤ (v-f t)*Real.log 2

include W in
theorem gaps_increment {K : Set ℝ} {f : ℝ → ℝ} {u v : ℝ} (h : Charges W K f u v)
    (pack : Packed (fun l r => Q l r ∧ l ∈ K ∧ r ∈ K) 0 W.T L) :
    gaps W.p 0 W.T L + weight (increment f) L * Real.log 2 ≤ (v-u)*Real.log 2 := by
  suffices ∀ a b, (∀ t ∈ K, a ≤ t → W.p t - low W.p a t ≤ (f t-b)*Real.log 2) →
      W.p W.T - low W.p a W.T ≤ (v-b)*Real.log 2 →
      Packed (fun l r => Q l r ∧ l ∈ K ∧ r ∈ K) a W.T L →
      gaps W.p a W.T L + weight (increment f) L * Real.log 2 ≤ (v-b)*Real.log 2 from
    this 0 u (fun _ ht _ => h.first _ ht) h.total pack
  clear pack
  induction L with
  | nil =>
    intro a b _ l _
    simpa only [gaps,weight_nil,zero_mul,add_zero] using l
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    intro a b next _ m
    rw [Packed] at m
    obtain ⟨al,_,⟨_,hl,hr⟩,pr⟩ := m
    have e := ih r (f r) (h.middle r hr) (h.last r hr) pr
    rw [gaps,weight_cons,increment]
    linarith [next l hl al]

include W hw sub in
theorem density_bound (budget : Budget W.p W.T Q W.p) (pos : 0 < W.h₀)
    (cov : ClassCover Q (cluster U H D)) {u v : ℝ}
    (charges : Charges W (cluster U H D) (stock W w) u v) :
    density U H w D ≤ W.p 0 / Real.log 2 + v-u := by
  obtain ⟨F,hF,hm,rel⟩ := cov
  by_contra! bad
  let ε := (density U H w D - (W.p 0 / Real.log 2 + v-u))/8
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨M,P,m⟩ := cover_packed W.T_nonneg (cluster_sub W sub)
    (cluster_closed W.cofinal H D).measurableSet hF hm rel he
  have t := budget _ _ le_rfl W.T_nonneg le_rfl pos M (P.mono fun _ _ _ _ _ h => h.1)
  have g := gaps_increment W charges P
  have e := density_selected W hw sub P (m.trans_lt (show ε < 2*ε by linarith))
  have l : len M + weight (increment (stock W w)) M ≤ W.p 0 / Real.log 2 + v-u := by
    apply (mul_le_mul_iff_left₀ log_two_pos).mp
    rw [sub_mul,add_mul (W.p 0 / _),div_mul_cancel₀ _ log_two_pos.ne']
    linarith
  unfold ε at e
  linarith

end Finite
end Crossings
