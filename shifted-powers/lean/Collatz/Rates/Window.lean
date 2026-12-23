module

public import Collatz.Rates.Layers
public import Collatz.Rates.Zeros

/-!
# A window of suffix lengths

For every tilt below the arithmetic slope the window has a positive
margin independent of time. Only the first moment is needed.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers Filter

variable {q c : ℝ} {d t N n k : ℕ}

noncomputable def need (d t : ℕ) := t - zeros d - bar t

/-- At this length the expected number of zeros clears the target, while
on the whole padded interval the target still exceeds the barrier density. -/
structure Window (d : ℕ) (q : ℝ) (t N : ℕ) (c : ℝ) : Prop where
  pos : 0 < c
  fit : bar t + zeros d ≤ t
  len : 0 < N
  room : N + d + zeros d ≤ t
  mean : (need d t:ℝ) + N*c ≤ N*(1-q)
  drift : (1-slope+c)*((N:ℝ)+d) ≤ need d t

noncomputable def margin (q : ℝ) := (slope-q)/40

lemma margin_pos (h : q < slope) : 0 < margin q := by
  unfold margin
  linarith

theorem window_exists (hq : Tilt q) (hqs : q < slope)
    (ht : (d:ℝ) + zeros d + 2 ≤ (t:ℝ)*margin q) :
    ∃ N, Window d q t N (margin q) := by
  let c := margin q
  change (d:ℝ) + zeros d + 2 ≤ (t:ℝ)*c at ht
  have hc : 0 < c := margin_pos hqs
  have hs : slope = q + 40*c := by unfold c margin; ring
  have hb : 10*c ≤ 1/2 := by linarith [hq.1,slope_bounds.2]
  have hd := Nat.cast_nonneg (α := ℝ) d
  have hr := Nat.cast_nonneg (α := ℝ) (zeros d)
  have ht0 := Nat.cast_nonneg (α := ℝ) t
  have ht1 : 0 ≤ t*c := mul_nonneg ht0 hc.le
  have ht2 : 10*(t:ℝ)*c ≤ t/2 := by linarith only [mul_le_mul_of_nonneg_left hb ht0]
  have ht3 : 2 ≤ (t:ℝ)*c := by linarith only [ht,hd,hr]
  let N := ⌊(t:ℝ) - 10*t*c⌋₊
  have hn : (N:ℝ) ≤ (t:ℝ) - 10*t*c := Nat.floor_le (by linarith)
  have hn' : (t:ℝ) - 10*t*c < N+1 := Nat.lt_floor_add_one _
  have hpos : (0:ℝ) < N := by linarith only [ht2,ht3,hn']
  have hroom : (N:ℝ)+d+zeros d ≤ t := by linarith only [ht,hn,ht1]
  have hm := mul_le_mul_of_nonneg_right slope_bounds.2.le ht0
  have hf : (bar t:ℝ) + zeros d ≤ t := by
    linarith only [ht,ht2,hd,hm,bar_le t]
  have fit : bar t + zeros d ≤ t := by exact_mod_cast hf
  have he : (need d t:ℝ) = (t:ℝ) - zeros d - bar t := by
    unfold need
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  refine ⟨N,hc,fit,by exact_mod_cast hpos,by exact_mod_cast hroom,?_,?_⟩
  · rw [he]
    have h1 := mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ t by linarith) hc.le
    have h2 := mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ t by linarith) hq.bias.1.le
    have h3 := congrArg (fun y => (t:ℝ)*y) hs
    linarith only [bar_gt t,hn',h1,h2,h3,ht3,hr]
  rw [he]
  have h1 := mul_le_mul_of_nonneg_right (show (N:ℝ)+d ≤ t by linarith) hc.le
  have h2 := mul_le_mul_of_nonneg_right slope_bounds.2.le
    (show 0 ≤ (t:ℝ) - (N+d) by linarith)
  linarith only [bar_le t,ht,hn,h1,h2,hd,hr,ht1]

theorem windows_eventually (hq : Tilt q) (hqs : q < slope) (d : ℕ) :
    ∀ᶠ t in Filter.atTop, ∃ N, Window d q t N (margin q) := by
  have hc := margin_pos hqs
  obtain ⟨n,hn⟩ := exists_nat_gt (((d:ℝ)+zeros d+2)/margin q)
  filter_upwards [Filter.eventually_ge_atTop n] with t ht
  exact window_exists hq hqs ((div_le_iff₀ hc).mp (hn.le.trans (by exact_mod_cast ht)))

lemma Window.padding (hw : Window d q t N c) (hd : 0 < d)
    (hn : n < N) (hs : need d t ≤ n) :
    ∃ k < stop d t, n < free d k t ∧ free d k t ≤ n+d := by
  let u := t - zeros d - (n+1)
  have hr := hw.room
  have hf := hw.fit
  have hu : u + zeros d + (n+1) = t := by unfold u; omega
  have he := Nat.mod_add_div u d
  have hh := Nat.mod_lt u hd
  unfold need at hs
  refine ⟨u/d,(stop_iff hd).mpr (by omega), ?_⟩
  unfold free
  omega

lemma Window.density (hw : Window d q t N c) (hL : n ≤ N+d) :
    (1-slope+c)*n ≤ need d t := by
  have hs := slope_bias.compl.1
  have hc := hw.pos
  exact (mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ N+(d:ℝ) by exact_mod_cast hL)
    (by positivity)).trans hw.drift

end Collatz.Rates
