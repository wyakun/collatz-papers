module
public import Crossings.Finite.Prefix
public import Crossings.Finite.Uniform
public import Crossings.Geometry.Gain

/-! Small rational paths through a parity word and their finite
speed constraint from §6.2. The witness b below represents n₀+C,
where C is the translation common to a shadow interval. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {N x : ℕ → ℕ} {β : ℕ → ℝ}
    {κ ξ c d h : ℝ} {b : ℕ → ℚ}

/-- Equation (6.2), with denominators on the output side cleared. -/
def SmallWord {L : ℕ} (w : Bits L) (κ : ℝ) : Prop :=
  ∃ r r' : ℚ, ratHeight r ≤ κ*L ∧ ratHeight r' ≤ κ*L ∧
    (2:ℚ)^L * r' = 3^ones w * r + intercept L w

theorem small_word_iff (x L : ℕ) (κ : ℝ) : SmallWord (word L x) κ ↔
    ∃ r : ℚ, ratHeight r ≤ κ*L ∧ ratHeight ((r+ps x L)/px x L) ≤ κ*L := by
  have e (r r' : ℚ) :
      (2:ℚ)^L * r' = 3^ones (word L x) * r + intercept L (word L x) ↔
        r' = (r+ps x L)/px x L := by
    rw [ps_word,px]
    field_simp
  simp only [SmallWord,e]
  constructor
  · rintro ⟨r,r',a,b,rfl⟩
    exact ⟨r,a,b⟩
  · rintro ⟨r,a,b⟩
    exact ⟨r,_,a,b,rfl⟩

def WordBound (x N : ℕ) (κ ξ η : ℝ) : Prop :=
  ∀ i L, i+L ≤ N → SmallWord (word L (step^[i] x)) κ →
    ξ * L - η * N ≤ (even (step^[i] x) L : ℝ)

theorem WordBound.mono {x N : ℕ} {η η' : ℝ}
    (a : WordBound x N κ ξ η) (l : η ≤ η') : WordBound x N κ ξ η' :=
  fun i L h m => (sub_le_sub_left (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)) _).trans
    (a i L h m)

def NoLong (x N : ℕ) (κ η : ℝ) : Prop :=
  ∀ i L, i+L ≤ N → η * N ≤ L → ¬ SmallWord (word L (step^[i] x)) κ

theorem NoLong.bound {x N : ℕ} {η : ℝ} (h : NoLong x N κ η) (le : ξ ≤ 1) :
    WordBound x N κ ξ η := by
  intro i L l s
  have lt : (L:ℝ) < η * N := lt_of_not_ge (fun e => h i L l e s)
  exact (sub_nonpos.mpr ((mul_le_of_le_one_left (Nat.cast_nonneg _) le).trans lt.le)).trans
    (Nat.cast_nonneg _)

def ShadowValue (W : Window U H N x) (h : ℝ) (b : ℕ → ℚ) : Prop :=
  Tendsto (fun n => ratHeight (along (x n) (-(b n)) (W.I h n)) / H n)
    (U : Filter ℕ) (𝓝 0)

def Common (W : Window U H N x) (S : ℝ → ℝ → Prop) : Prop :=
  ∀ c d, c < d → Set.Icc c d ⊆ W.removed S →
    ∃ b, ∀ h ∈ Set.Icc c d, ShadowValue W h b

theorem ShadowValue.move {W : Window U H N x} (hb : ShadowValue W h b)
    {j : ℕ → ℕ} (lim : Lim U H j (W.q h)) :
    Tendsto (fun n => ratHeight (along (x n) (-(b n)) (j n)) / H n)
      (U : Filter ℕ) (𝓝 0) := by
  have t := ((lim.sub (W.I_lim h)).abs.mul_const (Real.log 4)).add hb
  rw [sub_self,abs_zero,zero_mul,zero_add] at t
  apply Tendsto.squeeze' tendsto_const_nhds t
  · filter_upwards [W.grow_pos] with n g
    exact div_nonneg (Arithmetic.ht_nonneg _) g.le
  · filter_upwards [W.grow_pos] with n g
    have e := div_le_div_of_nonneg_right (along_height (x n) (-(b n)) (j n) (W.I h n)) g.le
    simpa only [add_div,← sub_div,abs_div,abs_of_pos g,mul_div_right_comm _ (Real.log 4)] using e

theorem ShadowValue.actual {W : Window U H N x} (hb : ShadowValue W h b)
    {j : ℕ → ℕ} (lim : Lim U H j (W.q h))
    {r : ℕ → ℝ} {l : ℝ} (hr : Tendsto (fun n => r n / H n) U (𝓝 l)) (hl : 0 < l) :
    ∀ᶠ n in (U : Filter ℕ), ratHeight (along (x n) (-(b n)) (j n)) ≤ r n := by
  filter_upwards [(hb.move lim).eventually_lt hr hl,W.grow_pos] with n hn g
  exact ((div_lt_div_iff_of_pos_right g).mp hn).le

theorem small_crossing {W : Window U H N x}
    (hc : c ∈ W.band) (hd : d ∈ W.band) (lt : c < d)
    (u : ShadowValue W c b) (v : ShadowValue W d b) (hk : 0 < κ) :
    ∀ᶠ n in (U : Filter ℕ), SmallWord
      (word (W.I d n - W.I c n) (step^[W.I c n] (x n))) κ := by
  have pos := mul_pos hk (sub_pos.mpr (W.q_strict hc hd lt))
  have t : Tendsto (fun n => κ * ((W.I d n - W.I c n : ℕ):ℝ) / H n)
      (U : Filter ℕ) (𝓝 (κ*(W.q d - W.q c))) := by
    simpa only [mul_div_assoc] using
      (Window.lim_sub (W.I_lim d) (W.I_lim c) (W.I_mono lt.le)).const_mul κ
  filter_upwards [u.actual (W.I_lim c) t pos,v.actual (W.I_lim d) t pos,
    W.I_mono lt.le] with n hu hv le
  refine ⟨_,_,hu,hv,?_⟩
  simpa only [Nat.add_sub_of_le le] using
    along_word (x n) (-(b n)) (W.I c n) (W.I d n-W.I c n)

theorem crossing_speed {W : Window U (size N) N x}
    (hc : c ∈ W.band) (hd : d ∈ W.band) (lt : c < d)
    (u : ShadowValue W c b) (v : ShadowValue W d b) (hk : 0 < κ)
    (hβ : Tendsto β (U : Filter ℕ) (𝓝 0))
    (word : ∀ᶠ n in (U : Filter ℕ), WordBound (x n) (N n) κ ξ (β n)) :
    d-c ≤ (gamma*(1-ξ)-1)*(W.q d-W.q c)*Real.log 2 := by
  apply W.e_speed hc hd lt.le
  have t := ((Window.lim_sub (W.I_lim d) (W.I_lim c) (W.I_mono lt.le)).const_mul ξ).sub
    (cap_lim W hβ)
  rw [sub_zero] at t
  refine le_of_tendsto_of_tendsto t (W.e_gap_lim lt.le) ?_
  filter_upwards [word,small_crossing hc hd lt u v hk,W.grow_pos,W.I_mono lt.le]
    with n hn sm g le
  have h := hn _ _ (by rw [Nat.add_sub_of_le le]; exact W.I_le _ _) sm
  simpa only [cap,sub_div,mul_div_assoc] using div_le_div_of_nonneg_right h g.le

theorem speed_one (hξ : ξ ≤ 1-1/gamma) : 1 ≤ gamma*(1-ξ) := by
  have g := gamma_range.1
  have e := (div_le_iff₀ (by linarith : 0 < gamma)).mp
    (show 1/gamma ≤ 1-ξ by linarith)
  linarith

theorem speed_endpoint : gamma * (1 - (1-1/gamma)) = 1 := by
  rw [sub_sub_cancel,mul_one_div,div_self (by linarith [gamma_range.1] : gamma ≠ 0)]

def speedHyp (L κ ξ : ℝ) : LevelHyp :=
  fun x N _ _ β => bits x ≤ L * N ∧ WordBound x N κ ξ β

theorem speed_bound {k s : ℕ} {C : Format} {τ L : ℝ}
    (hk : 0 < k) (hξ : ξ ≤ 1-1/gamma) (ht : 0 < τ)
    (l : LevelLimit k C s false (gamma*(1-ξ)) (speedHyp L κ ξ)) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀, LevelBound k C s false (gamma*(1-ξ)) τ
      (speedHyp L κ ξ) β N₀ :=
  uniform_level hk (speed_one hξ) ht (L:=L) (fun _ h _ => h.1) l

/-- The endpoint conclusion used for the random example. -/
def FullLength (k : ℕ) (C : Format) (s : ℕ) (L κ : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ β : ℝ, 0 < β ∧ ∃ N₀,
    ∀ N ≥ N₀, ∀ x : ℕ, 0 < x → ∀ a b, Band x N a b → bits x ≤ L*N →
      NoLong x N κ β → ∀ B : Finset ℂ, B.card ≤ s →
      (max (b - a - τ*N) 0)^k ≤ (levelCount k C B x N a b β : ℝ)

theorem speed_full {k s : ℕ} {C : Format} {L : ℝ} (hk : 0 < k)
    (h : LevelLimit k C s false (gamma * (1 - (1-1/gamma))) (speedHyp L κ (1-1/gamma))) :
    FullLength k C s L κ := by
  intro τ ht
  obtain ⟨β,pos,N₀,l⟩ := speed_bound hk le_rfl ht h
  refine ⟨β,pos,N₀,?_⟩
  intro N ng x hx a b band hs hn B hb
  have g := gamma_range.1
  have bnd := hn.bound (ξ:=1-1/gamma) (sub_le_self _
    (div_nonneg zero_le_one (by linarith)))
  simpa only [gain,speed_endpoint,div_one,Bool.false_eq_true,ite_false] using
    l N ng x hx a b band ⟨hs,bnd⟩ B hb


end Finite
end Crossings
