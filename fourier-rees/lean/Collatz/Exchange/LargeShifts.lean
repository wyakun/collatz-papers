module

public import Collatz.SparseMoment.Main

/-!
# A compact-density block estimate with independent bounds for the shifts

The matching is chosen
before both shifts. Input words have length d, s ones, first bit one.
The only external mathematical inputs of uniform are the two explicit Diophantine bounds.
The cutoff controls the frequencies, not the count of residue cells.

This file reuses the compact segment proof of Collatz.Exchange. No change
to the sparse estimates, existing Range, or existing Exchange is needed.
-/

@[expose] public section

namespace Collatz.Exchange.LargeShifts

open Filter Topology Function Finset Rates Real
open Classical Fourier GapLaw Precision Matching Conditioning
noncomputable section

variable {p v α B C A γ : ℝ} {s r h l e D b : ℕ}

/-- The old Range is always used at the unshifted grid. -/
def Good (α B : ℝ) (r s : ℕ) :=
  ∀ p v : ℝ, α ≤ p → ∀ e D b : ℕ, Range p v s r D 0 e →
    ∀ x : Bits (2*D), Admissible p D b x →
    ∀ h l : ℕ, (h:ℝ) ≤ B*s → (l:ℝ) ≤ B*s →
      Subspace.Separated (RunCost.segment (grid (b+h) (e+l) x) (first D)) (span D) s v

/-- Adding shifts costs at most their sum in the height bound, and
does not decrease either lower bound in the separation theorem. -/
theorem separation (ext : Subspace.External.Schlickewei23)
    (hα : 0 < α) (B : ℝ) (r : ℕ) : ∀ᶠ s in atTop, Good α B r s := by
  filter_upwards [Subspace.linear_compact ext (σ_pos r) (10+6/α+2*B)] with s hs
  intro p v hp e D b g x hx h l hh hl
  let f := fun j => first D + j
  have hf : Monotone f := fun _ _ h₁ => Nat.add_le_add_left h₁ _
  have hm := (g.heights hx (show first D ≤ D by unfold first; omega)).1
  have hmono : height (b+0) x (first D) ≤ height (b+h) x (first D) := by
    unfold height
    omega
  have hinc : height (b+h) x (first D) ≤ height (b+0) x (first D)+h := by
    unfold height
    omega
  have hdep : depth (e+l) (first D+span D) = depth e (first D+span D)+l := by
    unfold depth
    omega
  have hlen : depth (e+l) (first D+span D)-depth (e+l) (first D) =
      depth e (first D+span D)-depth e (first D) := by
    unfold depth
    omega
  have hb : (height (b+h) x (first D):ℝ)+depth (e+l) (first D+span D) ≤
      (10+6/α+2*B)*s := by
    have hi := Nat.cast_le (α := ℝ) |>.mpr hinc
    rw [Nat.cast_add] at hi
    rw [hdep,Nat.cast_add]
    linarith only [compact_height g hα hp hx,hi,hh,hl]
  have hd := compact_length g
  rw [← hlen] at hd
  exact hs v g.width 3 2 (Or.inr ⟨rfl,rfl⟩)
    (fun j => height (b+h) x (f j)) (fun j => depth (e+l) (f j))
    ((height_dec _ _).comp_monotone hf) ((depth_inc _).comp hf) (span D)
    (show σ r*s ≤ height (b+h) x (first D) by
      linarith only [g.scale,g.low,hm,Nat.cast_le (α := ℝ) |>.mpr hmono])
    hd hb

theorem moment (g : Range p v s r D 0 e) (hp : α ≤ p) (hs : Good α B r s)
    (hh : (h:ℝ) ≤ B*s) (hl : (l:ℝ) ≤ B*s)
    {β : ℝ} (hγ : 0 < γ) (hg : gate p β γ ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 1 ≤ (r:ℝ)) (hb : C+C*A ≤ (r:ℝ)-1)
    (hd : ∃ U : ℤ → Bits (2*D) → ℝ, Discount p β h (e+l) D b U C ∧
      ∀ x, Admissible p D b x →
        Code (grid (b+h) (e+l) x) (D/3) (fun k => U k x) C) :
    MomentBound p γ r h (e+l) D b (band (cutoff v s)) (coefficient A C C r * loss A s) := by
  obtain ⟨U,h₁,h₂⟩ := hd
  rw [← price_factor]
  have hpos : 0 < σ r*s := by linarith [g.scale]
  refine segment_bound g.bias hγ hg hC (by positivity) hr h₁ ?_
  intro x hx
  obtain ⟨book,label,cost,hin,he,hc,hm,hu⟩ := h₂ x hx
  refine Moment.separated_block (narrow_band v s) (hs p v hp e D b g x hx h l hh hl)
    book label cost (fun k => U k x) hpos hA hb (fun k _ => hin k)
    ?_ (fun k _ => hc k) ?_ hu
  · intro k _ l' _ hkl j hj
    have ht := (internal hj).2
    exact he k l' hkl (first D+j) (by omega)
  intro k _ j hj hj'
  have ht := internal hj
  exact (log_le_log hpos (compact_paid g)).trans (hm k _ ht.1 ht.2 hj')

/-- n free bits, s-1 free ones. The matching does not read the shifts. -/
theorem rows (ext : Subspace.External.Schlickewei23) (dense : Compact)
    (B : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hA : 0 < A) :
    ∃ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop,
      ∀ n p, Row p n s → α ≤ p → p ≤ 1-α → ∀ (hs : 0 < s) (ht : s ≤ n+1),
        ∀ h l : ℕ, (h:ℝ) ≤ B*s → (l:ℝ) ≤ B*s →
          positive hs ht (selection n r (piece n)) h l (cutoff (width r) s) δ γ ≤ C * loss A s := by
  have hβ := factor_pos hγ
  obtain ⟨M,hM,hm⟩ := dense α (2*α*α*(1-exp (-2*γ))) hα (by positivity)
  obtain ⟨r,hr,hrm,_⟩ := large_order (A+2) M (by norm_num : (0:ℝ)<1)
  have hr' : 0 < r := by exact_mod_cast (show (0:ℝ)<r by linarith)
  let L := coefficient (A+2) M M r
  have hL : 0 < L := coefficient_pos (by linarith : 0 ≤ M) (by linarith : 0 < M) _ _
  refine ⟨r,4*(2*L+16*r),by positivity,?_⟩
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.mp hm
  have ht : Tendsto (fun s : ℕ => σ r * (s:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (σ_pos r)
  filter_upwards [separation ext hα B r,eventually_long r D₀,price_bound r A hL,
    ht.eventually (eventually_ge_atTop 2),eventually_ge_atTop (2*2^(r+1))]
    with s hsep hd₀ hprice hsize hs
  intro n p hw hp hu _ _ h l hh hl
  apply le_trans _ hprice
  apply positive_bound hw hs hr' hγ
  intro i hi b _
  have hk : Fits (width r) s 0 0 :=
    (show (Rees.K 0 0:ℝ) ≤ 1 by norm_num [Rees.K,Rees.M,Rees.N]).trans
      (radius_large (width_pos r).le s)
  have g := limits hw hs hsize (width_le _) hk hi
  have hd := hD₀ _ (hd₀ p _ _ _ _ g) p hp hu h ((piece n i).start+0+2+l) b
  rw [show (piece n i).start+l+2 = (piece n i).start+0+2+l by omega]
  exact moment g hp hsep hh hl hγ (gate_compact hγ hα hp hu)
    (by positivity) (by linarith) hr hrm hd

lemma smaller {d s : ℕ} (hs : 0 < s) (ht : s ≤ d) (J : Finset ℕ) (h l : ℕ)
    (hv : 0 < v) (hsd : α*d ≤ (s:ℝ)) (γ : ℝ) :
    positive hs ht J h l (cutoff (v*α) d) δ γ ≤
      positive hs ht J h l (cutoff v s) δ γ := by
  have hr : radius (v*α) d ≤ radius v s := by
    rw [radius_eq,radius_eq,mul_assoc]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hsd hv.le)
  have hf : cutoff (v*α) d ≤ cutoff v s :=
    Nat.succ_le_succ (Nat.floor_mono hr)
  have hi : (cutoff (v*α) d:ℤ) ≤ cutoff v s := by exact_mod_cast hf
  unfold positive
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [band,mem_erase,mem_Ioo] at hk ⊢
    exact ⟨hk.1,by omega,by omega⟩
  exact fun _ _ _ => charge_nonneg hs ht _ _ _ _

/-- A single deterministic matching for *all*
initial exponents up to B times the block length, and any fixed γ>0.
The output radius is exponential in the full length d. -/
theorem uniform (ext : Subspace.External.Schlickewei23) (logs : Separation.External.BLS)
    {ε : ℝ} (hε : 0 < ε) (hB : 0 < B) (hγ : 0 < γ) (hA : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∀ s : ℕ, ε*d ≤ (s:ℝ) → (s:ℝ) ≤ (1-ε)*d →
        ∀ (hs : 0 < s) (ht : s ≤ d), ∃ J, DisjointPairs d J ∧
          ∀ h l : ℕ, (h:ℝ) ≤ B*d → (l:ℝ) ≤ B*d →
            positive hs ht J h l (cutoff v d) δ γ ≤ C * loss A d := by
  have ha : 0 < ε/2 := by positivity
  obtain ⟨r,C,hC,hw⟩ := rows ext (RealDecay.records logs) (B/ε) ha hγ hA
  have hv := width_pos r
  refine ⟨width r*ε,C/ε^A,by positivity,by positivity,?_⟩
  obtain ⟨S,hS⟩ := eventually_atTop.mp hw
  have hd : Tendsto (fun d : ℕ => ε * (d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [hd.eventually (eventually_ge_atTop (S:ℝ)),
    hd.eventually (eventually_ge_atTop 2),eventually_ge_atTop 2] with d hD h2 h2'
  intro s hlo hhi hs ht
  have H := hS s (by exact_mod_cast hD.trans hlo)
  have hsd : s < d := by
    exact_mod_cast (show (s:ℝ) < d by linarith)
  have hs2 : 2 ≤ s := by exact_mod_cast h2.trans hlo
  have hshift {a : ℕ} (h : (a:ℝ) ≤ B*d) : (a:ℝ) ≤ B/ε*s := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hε]
    exact (mul_le_mul_of_nonneg_right h hε.le).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hlo hB.le])
  have hcost : C * loss A s ≤ C/ε^A * loss A d := by
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ ε*(d:ℝ)) hlo hA.le
    rw [Real.mul_rpow hε.le (by positivity)] at hpow
    calc
      _ = C / (s:ℝ)^A := by rw [GapLaw.loss,mul_one_div]
      _ ≤ C / (ε^A * (d:ℝ)^A) := div_le_div_of_nonneg_left hC.le (by positivity) hpow
      _ = _ := by unfold GapLaw.loss; field_simp
  cases d with
  | zero => omega
  | succ n =>
    have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let p := ((s:ℝ)-1)/n
    have hmean : p*n+1 = s := by unfold p; rw [div_mul_cancel₀ _ np.ne']; ring
    rw [Nat.cast_succ] at hlo hhi h2
    have hl : ε/2 ≤ p := by
      apply le_of_mul_le_mul_right _ np
      linarith only [hlo,h2,hmean,hε]
    have hu : p ≤ 1-ε/2 := by
      apply le_of_mul_le_mul_right _ np
      linarith only [hmean,hhi,hε,mul_pos hε np]
    have row : Row p n s := ⟨⟨ha.trans_le hl,by linarith⟩,hs2,by omega,hmean⟩
    refine ⟨_,disjoint (pieces n r),?_⟩
    intro h l hh hl'
    exact (smaller hs ht _ h l hv (show ε*((n+1:ℕ):ℝ) ≤ s by simpa using hlo) γ).trans
      ((H n p row hl hu hs ht h l (hshift hh) (hshift hl')).trans hcost)

end
end Collatz.Exchange.LargeShifts
