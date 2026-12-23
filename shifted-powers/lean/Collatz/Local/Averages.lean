module

public import Collatz.Local.Residues

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

/-- Observable determined by the residue to a specified depth. -/
def Reads (t : ℕ) (F : R → ℝ) := ∀ ⦃x y⦄, Agree t x y → F x = F y

/-- Sum over representatives, normalized by the mass of a depth n+k ball. -/
def grid (F : R → ℝ) (n : ℕ) (x : R) (k : ℕ) : ℝ :=
  (∑ i ∈ range (2^k), F (x+2^n*(i:R))) / 2^(n+k)

def avg (F : R → ℝ) (t n : ℕ) (x : R) := grid F n x t

variable {F : R → ℝ} {t n j k : ℕ} {x y : R}

lemma sum_even_odd (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (2*m), g i = (∑ i ∈ range m, g (2*i)) +
      ∑ i ∈ range m, g (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

lemma grid_split (F : R → ℝ) (n : ℕ) (x : R) (k : ℕ) :
    grid F n x (k+1) = grid F (n+1) x k + grid F (n+1) (x+2^n) k := by
  unfold grid
  rw [pow_succ' 2 k, sum_even_odd, ← add_div, show n+(k+1)=n+1+k by omega]
  congr 1
  apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro i _ <;>
    push_cast <;> congr 1 <;> ring

lemma grid_stable (h : Reads t F) (hj : t ≤ n+j) (hk : j ≤ k) :
    grid F n x k = grid F n x j := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hle ih =>
    have he : ∀ i : ℕ, F (x+2^n*((2^k+i:ℕ):R)) = F (x+2^n*(i:R)) := by
      intro i
      apply h
      apply Agree.mono (n := n+k) _ (by omega)
      push_cast
      rw [show x + 2^n * (2^k+(i:R)) = (x+2^n*(i:R))+2^(n+k)*1 by ring]
      exact agree_add _ _ _
    rw [← ih]
    unfold grid
    rw [pow_succ 2 k, mul_two, sum_range_add, Nat.add_succ, pow_succ]
    simp only [he]
    ring

lemma grid_repr (h : Reads t F) (hj : t ≤ n+j) (ha : Agree n x y) :
    grid F n x j = grid F n y j := by
  induction j generalizing n x y with
  | zero =>
    simpa [grid] using congrArg (fun a : ℝ => a / 2^n) (h (ha.mono (by omega)))
  | succ j ih =>
    rw [grid_split, grid_split]
    obtain ⟨u, rfl⟩ := ha.offset
    rcases agree_one u with hu|hu
    · have he : Agree (n+1) (y+2^n*u) y := by
        simpa only [mul_zero, add_zero] using (agree_shift y u 0 n 1).mpr hu
      rw [ih (by omega : t ≤ n+1+j) he, ih (by omega : t ≤ n+1+j)
        (show Agree (n+1) (y+2^n*u+2^n) (y+2^n) by
          unfold Agree at *
          rw [map_add, he, ← map_add])]
    · have he : Agree (n+1) (y+2^n*u) (y+2^n) := by
        simpa only [mul_one] using (agree_shift y u 1 n 1).mpr hu
      have hh : Agree (n+1) (y+2^n*u+2^n) y := by
        apply Agree.trans (y := y+2^n+2^n)
        · unfold Agree at *
          rw [map_add, map_add _ (y+2^n), he]
        rw [show y+2^n+2^n = y+2^(n+1)*1 by ring]
        exact agree_add _ _ _
      rw [ih (by omega : t ≤ n+1+j) he, ih (by omega : t ≤ n+1+j) hh, add_comm]

theorem avg_split (h : Reads t F) (n : ℕ) (x : R) :
    avg F t n x = avg F t (n+1) x + avg F t (n+1) (x+2^n) := by
  unfold avg
  rw [← grid_stable h (show t ≤ n+t by omega) (Nat.le_succ t), grid_split]

theorem avg_repr (h : Reads t F) (ha : Agree n x y) : avg F t n x = avg F t n y :=
  grid_repr h (by omega) ha

theorem avg_layer (h : Reads t F) (n : ℕ) (x : R) (k : ℕ) :
    avg F t n x = ∑ i ∈ range (2^k), avg F t (n+k) (x+2^n*(i:R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [avg_split h, Nat.add_succ]
    push_cast
    rw [show x+2^n*(2^k+(i:R)) = x+2^n*(i:R)+2^(n+k) by ring]
    rfl

lemma avg_nonneg (h : ∀ y, 0 ≤ F y) (t n : ℕ) (x : R) : 0 ≤ avg F t n x :=
  div_nonneg (sum_nonneg fun _ _ => h _) (by positivity)

theorem avg_const {c : ℝ} (hc : ∀ y, Agree n y x → F y = c) (t : ℕ) :
    avg F t n x = c / 2^n := by
  unfold avg grid
  rw [sum_congr rfl (g := fun _ => c) (fun (i : ℕ) _ => hc _ (agree_add x i n)), sum_const,
    card_range, nsmul_eq_mul, pow_add]
  push_cast
  field_simp

theorem avg_le {c : ℝ} (hc : ∀ y, F y ≤ c) (t n : ℕ) (x : R) :
    avg F t n x ≤ c / 2^n := by
  rw [← avg_const (F := fun _ => c) (n := n) (x := x) (fun _ _ => rfl) t]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => hc _) (by positivity)

theorem avg_parent (h : Reads t F) (hp : ∀ y, 0 ≤ F y) (hm : j ≤ n)
    (ha : Agree j y x) : avg F t n y ≤ avg F t j x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [← avg_repr h ha, avg_layer h j y k]
  simpa using (single_le_sum (s := range (2^k))
    (f := fun i : ℕ => avg F t (j+k) (y+2^j*(i:R))) (fun _ _ => avg_nonneg hp _ _ _)
    (mem_range.mpr (by positivity : 0 < 2^k)))

lemma avg_root (h : Reads t F) (hp : ∀ y, 0 ≤ F y) (n : ℕ) (x : R) :
    avg F t n x ≤ avg F t 0 0 := avg_parent h hp (Nat.zero_le _) (agree_zero _ _)

lemma avg_positive (h : Reads t F) (hp : ∀ y, 0 ≤ F y) (hy : Agree n y x)
    (hf : 0 < F y) : 0 < avg F t n x := by
  apply lt_of_lt_of_le _ (avg_parent h hp (Nat.le_add_right n t) hy)
  rw [avg_const (fun z hz => h (hz.mono (by omega : t ≤ n+t)))]
  positivity

lemma agree_appr (x : R) (t : ℕ) : Agree t x (x.appr t) := by
  rw [agree_dvd]
  simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using appr_spec t x

def Iso (u : R → R) := ∀ x y n, Agree n (u x) (u y) ↔ Agree n x y

def Zoom (f : R → R) (x : R) (n m : ℕ) :=
  ∃ u : R → R, Iso u ∧ ∀ v : R, f (x+2^n*v) = f x + 2^m * u v

lemma Iso.perm {u : R → R} (h : Iso u) (t : ℕ) :
    ∃ e : Equiv.Perm (Fin (2^t)), ∀ i, Agree t (u i.val) (e i).val := by
  let b : Fin (2^t) → Fin (2^t) := fun i => ⟨(u i.val).appr t, appr_lt _ _⟩
  have ha (i) : Agree t (u (Fin.val i)) (b i).val := agree_appr _ _
  have hb : Function.Bijective b := by
    refine (Fintype.bijective_iff_injective_and_card b).mpr ⟨?_,rfl⟩
    intro i j he
    have ht := ha i
    rw [he] at ht
    exact Fin.ext ((agree_nat_lt i.isLt j.isLt).mp
      ((h _ _ t).mp (ht.trans (ha j).symm)))
  exact ⟨Equiv.ofBijective b hb, ha⟩

theorem Zoom.avg_eq {f : R → R} {m : ℕ} (hz : Zoom f x n m) (h : Reads t F) :
    avg (F ∘ f) t n x = (2^m * avg F t m (f x)) / 2^n := by
  obtain ⟨u,hu,ht⟩ := hz
  obtain ⟨e, he⟩ := hu.perm t
  have heq : ∑ i ∈ range (2^t), (F ∘ f) (x+2^n*(i:R)) =
      ∑ i ∈ range (2^t), F (f x+2^m*(i:R)) := by
    rw [Finset.sum_range, Finset.sum_range]
    apply Fintype.sum_equiv e
    intro i
    rw [Function.comp_apply, ht]
    exact h (((agree_shift _ _ _ m t).mpr (he i)).mono (by omega))
  unfold avg grid
  rw [heq, pow_add, pow_add]
  field_simp

theorem Zoom.maps {f : R → R} {m : ℕ} (hz : Zoom f x n m) (ha : Agree n y x) :
    Agree m (f y) (f x) := by
  obtain ⟨u,hu,ht⟩ := hz
  obtain ⟨v,rfl⟩ := ha.offset
  rw [ht]
  exact agree_add _ _ _

end

end Collatz.Local
