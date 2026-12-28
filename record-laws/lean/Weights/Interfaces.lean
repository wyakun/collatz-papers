module

public import Histories.WordValues
public import Weights.Conclusions
public import Weights.Subunit

/-! Translate the word, gap and measure conventions to the formulas in the
article. In particular the zero extension in childValue also covers gaps
that do not occur among the winning children. -/

@[expose] public section

namespace Collatz.Weights

open B2 Histories Rates Squares.Distances
open Finset Function Filter Real MeasureTheory
open scoped Topology ENNReal Classical

noncomputable section

variable {n x y z r a b m : ℕ} {c s q : ℝ}

theorem word_margin {w : List ℕ} (hx : Realizes w x) (hz : Realizes w z) :
    Histories.margin w.length x = Histories.margin w.length z := by
  have hu := word_endpoint hx hz
  have hv := hu.of_dvd (pow_dvd_pow 3 (Nat.sub_le w.length 1))
  simp only [Histories.margin, word_record hx hz, Histories.gain, dur,
    hx.2, hz.2, jump, table_period hu, table_period hv]

theorem unique_record_class (hx : x ∈ labels n) (hz : z ∈ labels n)
    (he : U^[n] x ≡ U^[n] z [MOD 3^n]) : x = z := by
  obtain ⟨ax,bx⟩ := mem_labels'.mp hx
  obtain ⟨az,bz⟩ := mem_labels'.mp hz
  exact row_unique ax az (rows_unique (mem_active.mp bx).1 (mem_active.mp bz).1 he)

theorem same_word (hx : x%2=1) (hy : y%2=1)
    (h : itinerary n x = itinerary n y) :
    (Win n x ↔ Win n y) ∧ Histories.margin n x = Histories.margin n y ∧
    U^[n] x ≡ U^[n] y [MOD 3^n] := by
  have xw : Realizes (itinerary n x) x := ⟨hx,by simp⟩
  have yw : Realizes (itinerary n x) y := ⟨hy, by simpa using h.symm⟩
  simpa only [itinerary_length] using
    And.intro (word_record xw yw) (And.intro (word_margin xw yw) (word_endpoint xw yw))

theorem winning_representative (hx : Win n x) :
    ∃ y ∈ labels n, itinerary n x = itinerary n y := by
  obtain ⟨y,hy,hw⟩ := least_start (positive_actual hx.1 n)
  have he : itinerary n x = itinerary n y := by simpa using hw.2.symm
  refine ⟨y,displayed_iff.mpr ⟨(same_word hx.1 hw.1 he).1.mp hx, ?_⟩,he⟩
  rwa [dur,← he]

theorem parent_same (hx : x%2=1) (hy : y%2=1)
    (h : itinerary n x = itinerary n y) : parent n x = parent n y :=
  rows_unique (parent_row hx _) (parent_row hy _) <| (parent_mod n x).symm.trans
    (((same_word hx hy h).2.2).trans (parent_mod n y))

theorem same_row_word (hx : Win n x) (hy : Win n y)
    (h : parent n x = parent n y) : itinerary n x = itinerary n y := by
  obtain ⟨u,hu,ex⟩ := winning_representative hx
  obtain ⟨v,hv,ey⟩ := winning_representative hy
  have pu := parent_same hx.1 (mem_labels.mp hu).1.1 ex
  have pv := parent_same hy.1 (mem_labels.mp hv).1.1 ey
  have e : u = v := unique_record_class hu hv (by
    apply (parent_mod n u).trans
    rw [← pu,h,pv]
    exact (parent_mod n v).symm)
  rw [ex,ey,e]

theorem gap_product (hx : x%2=1) (q : ℝ) (n : ℕ) :
    ((itinerary n x).map fun j => q * (1-q)^(j-1)).prod =
      wt q (bits x (dur n x)) := by
  rw [wt, count_bits, show oddCount x (dur n x) = n from (Starts.time_data hx n).2]
  induction n with
  | zero => simp [itinerary]
  | succ n ih =>
    have h := dur_ge hx n
    have he := Histories.exp_pos' (Histories.odd_iter hx n)
    have heq : dur n x + exponent (U^[n] x) - (n+1) =
        (dur n x - n) + (exponent (U^[n] x)-1) := by omega
    rw [itinerary_append,List.map_append, List.prod_append, ih, dur_succ, heq,
      pow_add, pow_succ]
    simp only [itinerary, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring

theorem survive_geometric (hn : 0 < n) (hc : 0 ≤ c) (q : ℝ) :
    survive q c n = ∑ x ∈ selected n c,
      ((itinerary n x).map fun j => q * (1-q)^(j-1)).prod := by
  rw [survive]
  simp_rw [prob_actual]
  rw [← sum_words hn hc (fun _ w => wt q w)]
  apply sum_congr rfl
  intro x hx
  exact (gap_product (mem_labels.mp (mem_selected.mp hx).1).1.1 q n).symm

theorem full_gap_cylinder (hq : Bias q) (hx : x%2=1) (n : ℕ) :
    (coins hq).real (cyl (bits x (dur n x + 1))) / q =
      ((itinerary n x).map fun j => q * (1-q)^(j-1)).prod := by
  have hg : oddCount x (dur n x) = n := (Starts.time_data hx n).2
  have ho : T^[dur n x] x % 2 = 1 := Starts.odd_at hx n
  have hh : oddCount x (dur n x + 1) = n + 1 := by simp [oddCount,ho,hg]
  rw [cyl_mass,gap_product hx,wt,count_bits,hh,wt,count_bits,hg,pow_succ]
  rw [show dur n x + 1 - (n+1) = dur n x - n by omega]
  rw [mul_right_comm, mul_div_cancel_right₀ _ hq.1.ne']

theorem stamps_strict {z : Ω} (hz : z ∈ remains c) (hc : 0 ≤ c)
    (hn : 0 < n) (hm : n < m) : stamp z n < stamp z m := by
  have hn' := stamp_hit hz hc hn
  have hm' := stamp_hit hz hc (hn.trans hm)
  obtain ⟨u,hu,h⟩ := hit_prefix hn hm.le (le_refl c) hm'
  have he := hit_unique hn hn' h
  apply lt_of_le_of_ne (he.le.trans hu)
  intro ht
  have e := hn'.1.1
  rw [ht, hm'.1.1] at e
  exact hm.ne e.symm

theorem infinite_ones {z : Ω} (hz : z ∈ remains c) (hc : 0 ≤ c) :
    ∃ᶠ i : ℕ in atTop, z i = true := by
  refine frequently_atTop.2 fun N => ?_
  have h := stamp_hit hz hc (Nat.succ_pos N)
  exact ⟨_, (Nat.le_succ N).trans (hit_time h), h.2⟩

def childValue (n r a : ℕ) : ℝ :=
  if h : ∃ x ∈ children n r, lastGap n x = a then
    Histories.margin (n+1) h.choose else 0

theorem childValue_eq {x : ℕ} (hx : x ∈ children n r) (ha : lastGap n x = a) :
    childValue n r a = Histories.margin (n+1) x := by
  have h : ∃ x ∈ children n r, lastGap n x = a := ⟨_,hx,ha⟩
  have hu := mem_children.mp h.choose_spec.1
  have hv := mem_children.mp hx
  have he : h.choose = x := child_unique hu.1 hv.1 (hu.2.trans hv.2.symm)
    (h.choose_spec.2.trans ha.symm)
  rw [childValue,dite_eq_left h,he]

theorem child_nonneg (n r a : ℕ) : 0 ≤ childValue n r a := by
  unfold childValue
  split
  · rename_i h
    exact (margin_bounds (mem_labels.mp (mem_children.mp h.choose_spec.1).1).1).1.le
  exact le_rfl

theorem child_order (hn : 0 < n) (hb : 0 < b)
    (hle : b ≤ a ∨ b = a+1 ∧ b%2=0) :
    childValue n r a ≤ childValue n r b := by
  by_cases h : ∃ x ∈ children n r, lastGap n x = a
  · obtain ⟨x,hx,ha⟩ := h
    obtain ⟨y,hy,hg,hw⟩ := earlier_child hn hx hb (by rwa [ha])
    rw [childValue_eq hx ha, childValue_eq hy hg]
    exact earlier_margin hn hx hy hw
  rw [childValue,dite_eq_right h]
  exact child_nonneg _ _ _

theorem child_pairs (hn : 0 < n) (r i : ℕ) :
    childValue n r (2*i+1) = childValue n r (2*i+2) ∧
    childValue n r (2*i+3) ≤ childValue n r (2*i+2) :=
  ⟨le_antisymm (child_order hn (by omega) (by omega))
                (child_order hn (by omega) (by omega)),
   child_order hn (by omega) (by omega)⟩

theorem split_child :
    itinerary (n+1) x = itinerary (n+1) y ↔
    itinerary n x = itinerary n y ∧ lastGap n x = lastGap n y := by
  rw [itinerary_append, itinerary_append]
  simp only [lastGap, itinerary]
  constructor
  · intro h
    have e := List.append_inj' h (by simp)
    exact ⟨e.1,by simpa using e.2⟩
  rintro ⟨h,g⟩
  rw [h,g]

theorem realized_child_value (hx : Win n x) :
    childValue n (parent n x) (lastGap n x) = Histories.margin (n+1) x := by
  by_cases hw : Win (n+1) x
  · obtain ⟨y,hy,he⟩ := winning_representative hw
    have hu := (mem_labels.mp hy).1.1
    have ha := split_child.mp he
    rw [← parent_same hu hx.1 ha.1.symm, ← ha.2.symm,
      (same_word hx.1 hu he).2.1]
    exact childValue_eq (mem_children.mpr ⟨hy,rfl⟩) rfl
  have h : ¬∃ y ∈ children n (parent n x), lastGap n y = lastGap n x := by
    rintro ⟨y,hy,hg⟩
    obtain ⟨hy,hp⟩ := mem_children.mp hy
    have hu := (mem_labels.mp hy).1
    have he := same_row_word (hu.prefix hx.depth) hx hp
    exact hw ((same_word hu.1 hx.1 (split_child.mpr ⟨he,hg⟩)).1.mp hu)
  rw [childValue,dite_eq_right h, Histories.margin,ite_eq_right hw]

theorem row_sum_full (n : ℕ) :
    (∑' x, mass n x) =
      ∑ y ∈ rows n, log (((y:ℝ) - table (n-1) y) / (y - table n y)) := by
  rw [← board_tsum,board]
  exact sum_congr rfl fun _ hy => inc_eq (mem_rows.mp hy).2 n

theorem sum_abs_mass (hs : 0 < s) (ht : Summable (topLabel s)) (n : ℕ) :
    Summable (fun x => |mass n x - Histories.atom x| ^ s) := by
  apply Summable.of_norm_bounded ht
  intro x
  obtain ⟨m,hm⟩ := (stable_mass x).exists
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),← hm]
  apply rpow_le_rpow (abs_nonneg _) _ hs.le
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (mass_nn m _)).trans (mass_peak _ _),
    (sub_le_self _ (mass_nn n _)).trans (mass_peak _ _)⟩

theorem sum_change (ht : Summable (invLabel s)) (n : ℕ) :
    Summable (weightedChange s n) := by
  apply Summable.of_norm_bounded ht
  intro x
  by_cases hx : occurs x
  · rw [invLabel,ite_eq_left hx,weightedChange]
    split
    · rw [norm_zero]; positivity
    rw [Real.norm_of_nonneg (by positivity)]
  have he : x ∈ labels n ↔ (x:Two) ∈ tree :=
    iff_of_false (fun hn => hx ⟨n,hn⟩) (mt (permanent_occurs x) hx)
  rw [weightedChange,ite_eq_left he,norm_zero]
  exact inv_nn _ _

theorem sum_norm_later {f : ℕ → ℝ} (hf : Later n f) :
    Summable f ∧ Summable (fun x => |mass n x - f x|) := by
  exact ⟨hf.summable, ((mass_summable n).sub hf.summable).abs⟩

theorem exit_before_negative {R t b : ℝ} (hr : 0 ≤ R) (ht : 0 < t) (hu : t ≤ 1)
    (hs : t * (R+1) ≤ 1) (hb : 1 ≤ t*b) (n : ℕ) :
    prob Rates.slope (fun w : Bits n => ∃ i ≤ n,
      b ≤ R + level w i ∧ ∀ j < i, 0 ≤ R + level w j) ≤
        8*(R+1)*t*exp (t^2*n-t*b) := by
  have hb' : 0 ≤ b := by nlinarith
  have e : (fun w : Bits n => ∃ i ≤ n,
      b ≤ R + level w i ∧ ∀ j < i, 0 ≤ R + level w j) = Crossing.reach R b := by
    funext w
    apply propext
    constructor
    · rintro ⟨i,hi,hh,h⟩
      refine ⟨i,hi,hh,?_⟩
      intro j hj
      rcases hj.eq_or_lt with rfl|h'
      · exact hb'.trans hh
      exact h j h'
    rintro ⟨i,hi,hh,h⟩
    exact ⟨i,hi,hh,fun j hj => h j hj.le⟩
  rw [e]
  exact Crossing.reach_prob ht.le hu hb hr hs n

theorem PathLaw.both_large {ν : Measure Ω} {C B : ℝ} (H : PathLaw ν c C) (hb : bigB ≤ B) :
    Measure.mkMetric (fine B) (risingSet c) = ∞ ∧
      Measure.mkMetric (fine B) tree = ∞ := by
  exact ⟨H.large H.rises hb, H.large (H.rises.mono fun _ hz => rising_sub H.margin.le hz) hb⟩

theorem gauge_zero (a b B : ℝ) : fine B 0 = 0 ∧ smaller a b 0 = 0 := by
  simp [fine,smaller,Real.zero_rpow theta_pos.ne']

theorem plunged_as_completed (hq : Bias q) (n S : ℕ) (c b : ℝ) :
    (coins hq).real (hit n c S ∩ {z | b ≤ dip (takeBits S z)}) / q =
      prob q (plunged n c b (S := S)) := by
  have he : hit n c S ∩ {z | b ≤ dip (takeBits S z)} =
      watch (plunged n c b (S := S)) ∩ shift S ⁻¹' watch (fun w => w = single true) := by
    ext z
    have hz : takeBits 1 (shift S z) = single true ↔ z S = true := by
      constructor
      · exact fun h => congrFun h 0
      intro hh
      ext j
      fin_cases j
      exact hh
    change (B2.actual n c (takeBits S z) ∧ z S = true) ∧ b ≤ dip (takeBits S z) ↔
      plunged n c b (takeBits S z) ∧ takeBits 1 (shift S z) = single true
    rw [dip_iff,plunged,hz]
    tauto
  have hp : prob q (fun w => w = single true) = q := by
    rw [← watch_mass hq]
    change (coins hq).real (cyl (single true)) = q
    rw [cyl_mass]
    simp [wt,count,single,ones_succ]
  rw [he,watch_split,hp,mul_div_cancel_right₀ _ hq.1.ne']

theorem PathLaw.countable_zero {ν : Measure Ω} {C : ℝ} (H : PathLaw ν c C)
    {A : Set Two} (hA : A.Countable) : ν (address ⁻¹' A) = 0 := by
  let hp := H.probability
  apply (measure_preimage_eq_zero_iff_of_countable hA).mpr
  intro x _
  by_contra hx
  have H' := H.thin (show (0:ℝ) < 1 by norm_num) (le_refl bigB)
  obtain ⟨z,hz,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hx (ae_restrict_of_ae H')
  apply hx
  apply le_zero_iff.mp
  apply ge_of_tendsto (fine_zero bigB_pos)
  filter_upwards [hh] with n hn
  rw [one_mul, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hn
  refine le_trans (measure_mono ?_) hn
  intro w hw
  have e : w = z := address_injective ((show address w = x from hw).trans
    (show address z = x from hz).symm)
  exact congrArg (takeBits n) e

theorem run_div_bias (hn : 0 < n) (hc : 0 ≤ c) (hq : Bias q) :
    (coins hq).real (run n c) / q = survive q c n := by
  rw [run_mass hq hn hc,mul_div_cancel_left₀ _ hq.1.ne']

theorem remains_zero {z : Ω} (hz : z ∈ remains c) (hc : 0 ≤ c) :
    z ∈ remains 0 := by
  exact Set.mem_iInter.mpr fun n =>
    run_mono (Nat.succ_pos n) le_rfl hc (Set.mem_iInter.mp hz n)

theorem all_moments_explicit (I : Grid.Certificate) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < p → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (∑ x ∈ labels n,
        (2:ℝ)^(-theta * dur n x) * exp (ε * (log 3*dip (bits x (dur n x))) +
          t*max ((n:ℝ)*log 3-dur n x*log 2) 0)) ≤ C * (1/(√(n+1:ℝ))^3) := by
  obtain ⟨ε,he,h⟩ := all_moments I
  refine ⟨ε,he,fun t ht hu => ?_⟩
  obtain ⟨C,hC,H⟩ := h t ht hu
  refine ⟨C,hC,fun n => ?_⟩
  have hprice (i : ℕ) : (2:ℝ)^(-theta * i) = price theta ^ i := by
    rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), price_eq]
  simp_rw [hprice, ← logGain_eq]
  exact H n

end
end Collatz.Weights
