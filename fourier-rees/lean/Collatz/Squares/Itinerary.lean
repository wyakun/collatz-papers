module

public import Collatz.Squares.Endpoints

/-!
# Exact exponent words on translated odd trajectories

Each entry of the itinerary is the actual exponent of two removed by U.
Translation preserves the list entry by entry, as well as its sum.
-/

@[expose] public section

namespace Collatz.Squares.Distances

def exponent (x : ℕ) := (3*x+1).factorization 2

def itinerary : ℕ → ℕ → List ℕ
  | 0, _ => []
  | s+1, x => exponent x :: itinerary s (U x)

@[simp] theorem itinerary_length (s x : ℕ) : (itinerary s x).length = s := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp [itinerary,ih]

lemma exponent_eq (x : ℕ) : 2^exponent x * U x = 3*x+1 :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

lemma odd_part (x : ℕ) : U x % 2 = 1 := by
  have h : ¬2 ∣ U x := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3*x+1 ≠ 0)
  omega

lemma step_values {x y a : ℕ} (h : 2^a*y = 3*x+1) (ho : y%2 = 1) :
    U x = y ∧ exponent x = a := by
  have hnd : ¬2 ∣ y := by omega
  unfold U exponent
  rw [← h,Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hnd]
  rw [Nat.factorization_mul (by positivity) (by omega)]
  rw [Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]
  exact ⟨rfl,rfl⟩

theorem itinerary_append (s t x : ℕ) :
    itinerary (s+t) x = itinerary s x ++ itinerary t (U^[s] x) := by
  induction s generalizing x with
  | zero => simp [itinerary]
  | succ s ih =>
    rw [Nat.succ_add,itinerary,ih,itinerary,Function.iterate_succ_apply]
    rfl

/-- The two facts about an orbit segment needed by the translation rule. -/
def Cylinder (s n x z : ℕ) : Prop :=
  U^[s] x = z ∧ (itinerary s x).sum = n

lemma cylinder_nil (x : ℕ) : Cylinder 0 0 x x := ⟨rfl,rfl⟩

lemma cylinder_add {s n s' n' x y z : ℕ} (h : Cylinder s n x y)
    (h' : Cylinder s' n' y z) : Cylinder (s+s') (n+n') x z := by
  constructor
  · rw [Nat.add_comm s, Function.iterate_add_apply, h.1, h'.1]
  · rw [itinerary_append,h.1,List.sum_append,h.2,h'.2]

lemma cylinder_one {x y a : ℕ} (h : 2^a * y = 3*x+1)
    (ho : y % 2 = 1) : Cylinder 1 a x y := by
  have hv := step_values h ho
  exact ⟨hv.1,by simp [itinerary,hv.2]⟩

lemma cylinder_ones (n : ℕ) : Cylinder n (2*n) 1 1 := by
  induction n with
  | zero => exact cylinder_nil 1
  | succ n ih =>
    rw [Nat.mul_succ]
    exact cylinder_add ih (cylinder_one (by decide) (by decide))

/-- The simultaneous affine orbit equation and invariance of the full word. -/
theorem translate (s x k : ℕ) :
    let n := (itinerary s x).sum
    U^[s] (x+2^n*(2*k)) = U^[s] x+3^s*(2*k) ∧
      itinerary s (x+2^n*(2*k)) = itinerary s x := by
  induction s generalizing x k with
  | zero => simp [itinerary]
  | succ s ih =>
    let a := exponent x
    let n := (itinerary s (U x)).sum
    let j := 2^n*k
    let y := U x + 2*(3*j)
    have he : 2^a*y = 3*(x+2^(a+n)*(2*k))+1 := by
      unfold y j
      rw [mul_add,show 2^a*U x = 3*x+1 from exponent_eq x,pow_add]
      ring
    have ho : y%2 = 1 := by unfold y; have := odd_part x; omega
    obtain ⟨hy,ha⟩ := step_values he ho
    have ht := ih (U x) (3*k)
    change U^[s] (U x + 2^n*(2*(3*k))) = _ ∧
      itinerary s (U x + 2^n*(2*(3*k))) = _ at ht
    rw [show U x + 2^n*(2*(3*k)) = y by unfold y j; ring] at ht
    have hn : (itinerary (s+1) x).sum = a+n := by
      rw [itinerary,List.sum_cons]
    dsimp only
    rw [hn, Function.iterate_succ_apply, Function.iterate_succ_apply U s x]
    simp only [itinerary,hy,ha,ht.1,ht.2]
    rw [pow_succ]
    exact ⟨by ring,rfl⟩

lemma cylinder_shift {s n x z : ℕ} (h : Cylinder s n x z) (k : ℕ) :
    Cylinder s n (x+2^n*(2*k)) (z+3^s*(2*k)) ∧
      itinerary s (x+2^n*(2*k)) = itinerary s x := by
  have ht := translate s x k
  dsimp only at ht
  rw [h.1,h.2] at ht
  exact ⟨⟨ht.1,by rw [ht.2,h.2]⟩,ht.2⟩

end Collatz.Squares.Distances
