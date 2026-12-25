module

public import Collatz.Fourier.Sample

/-!
# Successive tests under independent finite disintegrations

In each stage we first record an observation, then draw a letter
conditionally on it. The test at that stage may read the earlier
letters. The weight may couple *all* observations. No lower bound
on its mean or upper bound on an individual relative error is used.
-/

@[expose] public section

namespace Collatz.Fourier.Ordered

open Finset Classical

noncomputable section

variable {X : Type}

lemma mean_scale (P : Sample X) (a : ℝ) (f : X → ℝ) :
    P.mean (fun x => a * f x) = a * P.mean f := by
  rw [Sample.mean,Sample.mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma mean_difference (P : Sample X) (f g : X → ℝ) :
    P.mean (fun x => f x - g x) = P.mean f - P.mean g := by
  simp only [Sample.mean,mul_sub,sum_sub_distrib]

lemma mean_bound (P : Sample X) {f g b : X → ℝ}
    (h : ∀ x, |f x - g x| ≤ b x) :
    |P.mean f - P.mean g| ≤ P.mean b := by
  rw [← mean_difference,Sample.mean,Sample.mean]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x hx
  rw [abs_mul,abs_of_nonneg (P.nonneg x hx)]
  exact mul_le_mul_of_nonneg_left (h x) (P.nonneg x hx)

lemma masked (P : Sample X) (test : X → Prop)
    {f : X → ℝ} {L R : ℝ} (h : ∀ x, |f x - L| ≤ R) :
    |P.mean (fun x => if test x then f x else 0) - L * P.prob test| ≤ R * P.prob test := by
  rw [Sample.prob,← mean_scale,← mean_scale]
  apply mean_bound
  intro x
  by_cases ht : test x
  · simpa [ht] using h x
  · simp [ht]

structure Stage (X : Type) where
  Obs : Type
  outer : Sample Obs
  inner : Obs → Sample X
  err : Obs → ℝ
  nn : ∀ t, 0 ≤ err t
  width : ℝ
  pos : 0 < width
  test : List X → X → Prop
  control : ∀ t hist, |(inner t).prob (test hist) - width| ≤ width * err t

/-- Each component is the nonempty cell index of the corresponding stage. -/
def Trace : List (Stage X) → Type
  | [] => Unit
  | b :: bs => b.Obs × Trace bs

/-- The history is stored most recent letter first. -/
def success : (bs : List (Stage X)) → Trace bs → List X → ℝ
  | [], _, _ => 1
  | b :: bs, t, hist =>
      (b.inner t.1).mean fun x =>
        if b.test hist x then success bs t.2 (x :: hist) else 0

def volume : List (Stage X) → ℝ
  | [] => 1
  | b :: bs => b.width * volume bs

def growth : (bs : List (Stage X)) → Trace bs → ℝ
  | [], _ => 1
  | b :: bs, t => (1 + b.err t.1) * growth bs t.2

def factor : List (Stage X) → ℝ
  | [] => 1
  | b :: bs => (1 + b.outer.mean b.err) * factor bs

def avg : (bs : List (Stage X)) → (Trace bs → ℝ) → ℝ
  | [], f => f ()
  | b :: bs, f => b.outer.mean fun t => avg bs fun u => f (t,u)

theorem volume_pos (bs : List (Stage X)) : 0 < volume bs := by
  induction bs with
  | nil => exact one_pos
  | cons b bs ih => exact mul_pos b.pos ih

theorem growth_ge (bs : List (Stage X)) (t : Trace bs) : 1 ≤ growth bs t := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (b.nn t.1)) (ih t.2)

/-- First integrate the last test. Continue in reverse order for each
fixed trace, without making a positivity assumption on 1 - err. -/
theorem pointwise (bs : List (Stage X)) (t : Trace bs) (hist : List X) :
    |success bs t hist - volume bs| ≤ volume bs * (growth bs t - 1) := by
  induction bs generalizing hist with
  | nil => simp [success,volume,growth]
  | cons b bs ih =>
    let P := b.inner t.1
    let q := P.prob (b.test hist)
    let L := volume bs
    let G := growth bs t.2
    have hL : 0 < L := volume_pos _
    have hG : 0 ≤ G-1 := sub_nonneg.mpr (growth_ge _ _)
    have hq : |q-b.width| ≤ b.width * b.err t.1 := b.control t.1 hist
    have hu : q ≤ b.width * (1 + b.err t.1) := by linarith [(abs_le.mp hq).2]
    have hf : |success (b::bs) t hist - L*q| ≤ L*(G-1)*q :=
      masked P (b.test hist) (f := fun x => success bs t.2 (x::hist))
        (fun x => ih t.2 (x::hist))
    calc
      _ ≤ |success (b::bs) t hist - L*q| + |L*q - b.width*L| :=
        abs_sub_le _ _ _
      _ = |success (b::bs) t hist - L*q| + L * |q-b.width| := by
        rw [show L*q - b.width*L = L*(q-b.width) by ring,abs_mul,abs_of_pos hL]
      _ ≤ L*(G-1)*(b.width*(1+b.err t.1)) + L * (b.width*b.err t.1) :=
        add_le_add (hf.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg hL.le hG)))
          (mul_le_mul_of_nonneg_left hq hL.le)
      _ = b.width*L * ((1+b.err t.1)*G-1) := by ring

theorem avg_bound (bs : List (Stage X)) (f g b : Trace bs → ℝ)
    (h : ∀ t, |f t - g t| ≤ b t) :
    |avg bs f - avg bs g| ≤ avg bs b := by
  induction bs with
  | nil => exact h ()
  | cons a bs ih =>
    rw [avg,avg,avg]
    apply mean_bound
    intro t
    exact ih _ _ _ (fun u => h (t,u))

theorem avg_scale (bs : List (Stage X)) (a : ℝ) (f : Trace bs → ℝ) :
    avg bs (fun t => a * f t) = a * avg bs f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [avg,avg,← mean_scale]
    exact congrArg b.outer.mean (funext fun t => ih (fun u => f (t,u)))

theorem avg_const (bs : List (Stage X)) (a : ℝ) :
    avg bs (fun _ => a) = a := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [avg,ih,Sample.mean_const]

theorem avg_sub (bs : List (Stage X)) (f g : Trace bs → ℝ) :
    avg bs (fun t => f t - g t) = avg bs f - avg bs g := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [avg,avg,avg,← mean_difference]
    exact congrArg b.outer.mean (funext fun t => ih (fun u => f (t,u)) (fun u => g (t,u)))

theorem avg_growth (bs : List (Stage X)) :
    avg bs (growth bs) = factor bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [avg,factor]
    have he (t : b.Obs) :
        avg bs (fun u => growth (b::bs) (t,u)) = factor bs * (1+b.err t) := by
      simp only [growth,avg_scale,ih]
      rw [mul_comm]
    simp only [he,mean_scale,Sample.mean_add,Sample.mean_const]
    rw [mul_comm]

theorem avg_error (bs : List (Stage X)) :
    avg bs (fun t => growth bs t - 1) = factor bs - 1 := by
  rw [avg_sub,avg_growth,avg_const]

/-- A signed weight on the complete observation tuple can be inserted
after all tests. Its mean need not be bounded away from zero. -/
theorem weighted (bs : List (Stage X)) (f : Trace bs → ℝ)
    (hf : ∀ t, |f t| ≤ 1) (hist : List X) :
    |avg bs (fun t => f t * success bs t hist) - volume bs * avg bs f| ≤
      volume bs * (factor bs - 1) := by
  rw [← avg_scale,← avg_error,← avg_scale]
  apply avg_bound
  intro t
  rw [show f t * success bs t hist - volume bs * f t =
    f t * (success bs t hist - volume bs) by ring,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf t)).trans (pointwise bs t hist)

/-- Evaluate the weighted probability by drawing both parts of each
stage before proceeding to the next stage. -/
def run : (bs : List (Stage X)) → (Trace bs → ℝ) → List X → ℝ
  | [], f, _ => f ()
  | b :: bs, f, hist => b.outer.mean fun t => (b.inner t).mean fun x =>
      if b.test hist x then run bs (fun u => f (t,u)) (x::hist) else 0

lemma commute {Y : Type} (P : Sample X) (Q : Sample Y) (f : X → Y → ℝ) :
    P.mean (fun x => Q.mean (f x)) = Q.mean (fun y => P.mean fun x => f x y) := by
  simp only [Sample.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_mean (bs : List (Stage X)) (P : Sample X) (f : Trace bs → X → ℝ) :
    avg bs (fun t => P.mean (f t)) = P.mean (fun x => avg bs fun t => f t x) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [avg]
    rw [commute P b.outer (fun x t => avg bs fun u => f (t,u) x)]
    exact congrArg b.outer.mean (funext fun t => ih (fun u => f (t,u)))

theorem run_eq (bs : List (Stage X)) (f : Trace bs → ℝ) (hist : List X) :
    run bs f hist = avg bs (fun t => f t * success bs t hist) := by
  induction bs generalizing hist with
  | nil => simp [run,avg,success]
  | cons b bs ih =>
    rw [run,avg]
    apply congrArg b.outer.mean
    funext t
    simp only [success,← mean_scale]
    rw [avg_mean]
    apply congrArg (b.inner t).mean
    funext x
    by_cases hx : b.test hist x
    · simp only [hx,ite_true,ih]
    · simp only [hx,ite_false,mul_zero,avg_const]

theorem successive (bs : List (Stage X)) (f : Trace bs → ℝ)
    (hf : ∀ t, |f t| ≤ 1) (hist : List X) :
    |run bs f hist - volume bs * avg bs f| ≤ volume bs * (factor bs - 1) := by
  rw [run_eq]
  exact weighted bs f hf hist

theorem factor_le (bs : List (Stage X)) {E : ℝ} (he : 0 ≤ E)
    (h : ∀ b ∈ bs, b.outer.mean b.err ≤ E) :
    factor bs ≤ (1+E)^bs.length := by
  induction bs with
  | nil => simp [factor]
  | cons b bs ih =>
    have hb : 0 ≤ b.outer.mean b.err :=
      (b.outer.mean_const 0).symm.le.trans (b.outer.mean_mono (fun t _ => b.nn t))
    rw [factor,List.length_cons,pow_succ']
    exact mul_le_mul_of_nonneg_left (ih (fun c hc => h c (List.mem_cons_of_mem b hc)))
      (by positivity : 0 ≤ 1+b.outer.mean b.err) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith [h b List.mem_cons_self]) (by positivity))

lemma power_error {E : ℝ} (he : 0 ≤ E) (hu : E ≤ 1) (n : ℕ) :
    (1+E)^n - 1 ≤ ((2:ℝ)^n - 1)*E := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+E by positivity) (by linarith : 1+E ≤ 2) n
    rw [pow_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right h he]

/-- In particular, any fixed number of independent stages costs only a
constant multiple of a common bound on the mean relative error. -/
theorem uniform (bs : List (Stage X)) (f : Trace bs → ℝ)
    (hf : ∀ t, |f t| ≤ 1) (hist : List X)
    {E : ℝ} (he : 0 ≤ E) (hu : E ≤ 1) (h : ∀ b ∈ bs, b.outer.mean b.err ≤ E) :
    |run bs f hist - volume bs * avg bs f| ≤
      volume bs * (((2:ℝ)^bs.length - 1) * E) :=
  (successive bs f hf hist).trans (mul_le_mul_of_nonneg_left
    ((sub_le_sub_right (factor_le bs he h) 1).trans (power_error he hu _)) (volume_pos bs).le)

end

end Collatz.Fourier.Ordered
