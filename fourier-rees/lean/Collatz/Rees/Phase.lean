module

public import Collatz.Rees.Coordinates
public import Collatz.Rees.Swap

/-!
# Exchange phases on both enlarged circles

The changes in the reduced source and the reduced target are
determined up to a *common* integer after scaling. The displayed
residues below are the signed representatives at the enlarged
moduli, with the left and right powers in the two reading orders.
-/

@[expose] public section

namespace Collatz.Rees

lemma common_shift {a b : ℕ} (hc : a.Coprime b) (hb : 0 < b)
    {x y u v : ℤ} (h : (a:ℤ)*y - b*x = a*v - b*u) :
    ∃ q : ℤ, y = v + b*q ∧ x = u + a*q := by
  have hd : (b:ℤ) ∣ (a:ℤ)*(y-v) := ⟨x-u,by linarith only [h]⟩
  have hg : (b:ℤ).gcd a = 1 := by rw [Int.gcd_natCast_natCast]; exact hc.symm
  obtain ⟨q,hq⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hd hg
  refine ⟨q,by linarith only [hq],?_⟩
  have hb' : (b:ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  apply mul_left_cancel₀ hb'
  linarith only [h,congrArg (fun z : ℤ => a*z) hq]

lemma ratio_shift {a b x y : ℕ} {d q : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : (y:ℤ) - x = a*d + (↑(a*b):ℤ)*q) :
    (y:ℝ) / ↑(a*b) - (x:ℝ) / ↑(a*b) = (d:ℝ) / b + q := by
  have h₁ : 0 < (a:ℝ) := by exact_mod_cast ha
  have h₂ : 0 < (b:ℝ) := by exact_mod_cast hb
  have e : (y:ℝ) - x = a*(d:ℝ) + (↑(a*b):ℝ)*q := by exact_mod_cast h
  rw [Nat.cast_mul] at e ⊢
  field_simp
  linarith only [e]

namespace Schedule

variable {F G : Schedule} {s i : ℕ}

def dx (F G : Schedule) (s h p : ℕ) : ℤ := (G.source s h p:ℤ) - F.source s h p

def dy (F G : Schedule) (s h p : ℕ) : ℤ := (G.target s h p:ℤ) - F.target s h p

lemma Swap.linear (e : Swap F G s i) (h p : ℕ) :
    (↑(N (F.E s)*N p):ℤ) * F.dy G s h p -
    (↑(M s*M h):ℤ) * F.dx G s h p = (M (s-(i+1)):ℤ)*N (F.E i) := by
  have hF := congrArg (fun n : ℕ => (n:ℤ)) (F.enlarged_pair s h p)
  have hG := congrArg (fun n : ℕ => (n:ℤ)) (G.enlarged_pair s h p)
  rw [e.length] at hG
  simp only [Nat.cast_add,Nat.cast_mul] at hF hG
  rw [dx,dy,Nat.cast_mul,Nat.cast_mul]
  linarith only [hF,hG,e.change_B]

lemma Swap.left_factor (e : Swap F G s i) (p : ℕ) :
    N (F.E s)*N p = N (F.E i) * N (G.L s i + p + 1) := by
  rw [F.split s i e.inside.le,e.remaining,mul_assoc,← N_add,
    show G.L s i + 1 + p = G.L s i + p + 1 by omega]

lemma Swap.right_factor (e : Swap F G s i) (h : ℕ) :
    M s * M h = M (s-(i+1)) * M (i+1+h) := by
  rw [M_split e.inside,mul_assoc,← M_add]

theorem Swap.shift (e : Swap F G s i) (h p : ℕ) :
    ∃ q : ℤ,
      F.dy G s h p = M (s-(i+1)) * deltaW (i+1+h) (G.L s i + p) +
        (↑(M s*M h):ℤ)*q ∧
      F.dx G s h p = N (F.E i) * deltaZ (i+1+h) (G.L s i + p) +
        (↑(N (F.E s)*N p):ℤ)*q := by
  apply common_shift (F.enlarged_coprime s h p) (Nat.mul_pos (M_pos _) (M_pos _))
  rw [e.linear,e.left_factor p,e.right_factor h,Nat.cast_mul,Nat.cast_mul]
  have hh := congrArg (fun z : ℤ => M (s-(i+1)) * (N (F.E i):ℤ) * z)
    (exchange_unit (by omega : 0 < i+1+h) (G.L s i + p))
  linarith only [hh]

/-- Exchange phases for frequency one. Multiplying by an arbitrary
integer gives the phases of that character modulo one. -/
theorem Swap.phases (e : Swap F G s i) (h p : ℕ) :
    ∃ q : ℤ,
      G.Y s h p - F.Y s h p =
        (deltaW (i+1+h) (G.L s i + p):ℝ) / M (i+1+h) + q ∧
      G.X s h p - F.X s h p =
        (deltaZ (i+1+h) (G.L s i + p):ℝ) / N (G.L s i + p + 1) + q := by
  obtain ⟨q,hW,hZ⟩ := e.shift h p
  rw [dy,e.right_factor] at hW
  rw [dx,e.left_factor] at hZ
  refine ⟨q,?_,?_⟩
  · rw [Y,Y,← Nat.cast_mul,e.right_factor]
    exact ratio_shift (M_pos _) (M_pos _) hW
  rw [X,X,e.length,← Nat.cast_mul,e.left_factor]
  exact ratio_shift (N_pos _) (N_pos _) hZ

end Schedule

end Collatz.Rees
