module

public import Records.Layout

/-! One matching family on all raw words, with a common linear precision budget. The width and inverse power saving follow from geometric hypotheses. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open GapLaw (radius radius_pos loss)
open Rees

variable {l d n : ℕ} {cs : List Cut} {J : MatchingAt} {η K B v δ ε : ℝ}

def Layout.Room (η K : ℝ) (n : ℕ) :
    {l : ℕ} → {cs : List Cut} → Layout l cs → Prop
  | _,_,.nil _ => True
  | _,_,.ext g _ => g.Room η K n
  | _,_,@Layout.block m cs g d i => g.Room η K n ∧
    (∀ j ∈ cs, j.b ≤ m) ∧ η*n ≤ d ∧ m+d ≤ i.b ∧ (i.b:ℝ) ≤ K*n ∧
    (i.h:ℝ) ≤ K*n ∧ 0 < i.width ∧ i.width ≤ 1

lemma Layout.width (g : Layout l cs) (h : g.Room η K n) : 0 < volume cs ∧ volume cs ≤ 1 := by
  induction g with
  | nil => simp [volume]
  | ext g d ih => exact ih h
  | block g d i ih =>
    obtain ⟨hg,_,_,_,_,_,hw,hu⟩ := h
    have ht := ih hg
    exact ⟨mul_pos hw ht.1,(mul_le_of_le_one_right hw.le ht.2).trans hu⟩

lemma FibreAt.raise (h : FibreAt J B v δ d) (he : δ ≤ ε) : FibreAt J B v ε d := by
  intro s hs hc
  obtain ⟨hd,ht⟩ := h s hs hc
  refine ⟨hd,?_⟩
  intro h p hh hp
  obtain ⟨u,e,he',hm,hc'⟩ := ht h p hh hp
  exact ⟨u,e,he',hm.trans he,hc'⟩

lemma Layout.ready (g : Layout l cs) (h : g.Room η K n)
    (hη : 0 < η) (hK : 0 < K) (hn : 0 < n) (hv : 0 < v)
    (hf : ∀ d : ℕ, η*n ≤ d → FibreAt J (2*K/η) v δ d)
    (hw : 1/radius (min v (1/3600)*η) n ≤ volume cs) :
    g.Ready J (2*K/η) v δ := by
  induction g with
  | nil => trivial
  | ext g d ih => exact ih h hw
  | @block m cs g d i ih =>
    obtain ⟨hg,ho,hd,hb,hc,hh,hi,hu⟩ := h
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hb
    have ht := g.width hg
    rw [show volume (i::cs)=i.width*volume cs by simp [volume]] at hw
    have h₁ := hw.trans (mul_le_of_le_one_left ht.1.le hu)
    have h₂ := hw.trans (mul_le_of_le_one_right hi.le ht.2)
    have h₃ : 2*K*n ≤ 2*K/η*d := by
      calc
        _ = 2*K/η*(η*n) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    have hp' : 0 < (d:ℝ) := (by positivity : 0 < η*(n:ℝ)).trans_le hd
    rw [hp] at hc
    push_cast at hc
    refine ⟨ih hg h₁,hf _ hd,ho,by exact_mod_cast hp',?_,(from_volume hv hd _ h₂).1,hu,
      p,hp,?_⟩
    · push_cast
      linarith only [hc,hh,h₃,hp',Nat.cast_nonneg (α := ℝ) p]
    linarith only [hc,h₃,hp',Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) p]

theorem Layout.for_count (g : Layout l cs) (h : g.Ready J B v δ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (o : Sides)
    {F : Bits l → Prop} (hF : g.Accepts J F) (hn : ∀ x, F x → count x = n) :
    |prob slope (fun x => F x ∧ ∀ i ∈ cs, o.test i n (num x)) - volume cs * prob slope F| ≤
      volume cs * ((2:ℝ)^cs.length-1) * δ := by
  have he : (fun x => F x ∧ ∀ i ∈ cs, o.test i n (num x)) =
      (fun x => F x ∧ checks o cs 0 0 x) := by
    funext x
    apply propext
    by_cases hx : F x
    · simp [checks,hn x hx]
    simp [hx]
  rw [he,mul_assoc]
  exact (g.law h hd o hF 0 0).trans
    (mul_le_mul_of_nonneg_left (Fourier.Ordered.power_error hd hu _) (g.volume_pos h).le)

def Valid (J : MatchingAt) := ∀ d s, Matching.DisjointPairs (d+1) (J d s)

def safe (J : MatchingAt) : MatchingAt :=
  fun d s => if Matching.DisjointPairs (d+1) (J d s) then J d s else ∅

lemma safe_valid (J : MatchingAt) : Valid (safe J) := by
  intro d s
  unfold safe
  split
  · assumption
  simp [Matching.DisjointPairs]

lemma FibreAt.safe_family (h : FibreAt J B v δ d) : FibreAt (safe J) B v δ d := by
  intro s hs hc
  have hf := h s hs hc
  have he : safe J d s = J d s := ite_eq_left hf.1
  rw [he]
  exact hf

theorem grouped_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hη : 0 < η) (hK : 0 < K) {A : ℝ} (hA : 0 < A) :
    ∃ J : MatchingAt, Valid J ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ {l : ℕ} {cs : List Cut} (g : Layout l cs),
        g.Room η K n → 1/radius c n ≤ volume cs →
        ∀ (o : Sides) (F : Bits l → Prop), g.Accepts J F →
        (∀ x, F x → count x=n) →
        |prob slope (fun x => F x ∧ ∀ i ∈ cs, o.test i n (num x)) - volume cs * prob slope F| ≤
          volume cs * ((2:ℝ)^cs.length-1) * (C * loss A n) := by
  obtain ⟨J,v,C,hv,hC,H⟩ := choose_fibres lines logs (show 0 < 2*K/η by positivity)
    hA
  obtain ⟨D,hD⟩ := eventually_atTop.mp H
  obtain ⟨N,hN⟩ := exists_nat_gt ((D:ℝ)/η)
  have hC' : 0 < C/η^A := by positivity
  refine ⟨safe J,safe_valid J,min v (1/3600)*η,C/η^A,by positivity,hC',?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    Precision.make_small hA one_pos (C/η^A)] with n hn hp hq
  intro l cs g h hw o F hF hcount
  have hf (d : ℕ) (hd : η*n ≤ d) : FibreAt J (2*K/η) v (C/η^A*loss A n) d := by
    have h₁ := (div_le_iff₀ hη).mp (hN.le.trans (by exact_mod_cast hn : (N:ℝ) ≤ n))
    rw [mul_comm] at h₁
    apply (hD d (by exact_mod_cast h₁.trans hd)).raise
    have h₂ : 0 < (d:ℝ) := (by positivity : 0 < η*(n:ℝ)).trans_le hd
    rw [loss,loss]
    calc
      _ ≤ C * (1/(η*n)^A) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hd hA.le)
      _ = _ := by rw [Real.mul_rpow hη.le (Nat.cast_nonneg _)]; ring
  exact g.for_count (g.ready h hη hK hp hv (fun d hd => (hf d hd).safe_family) hw)
    (mul_pos hC' (GapLaw.loss_pos _ hp)).le hq o hF hcount

end
end Collatz.B2
