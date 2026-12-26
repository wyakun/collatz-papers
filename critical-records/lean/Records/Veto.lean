module

public import Records.Period
public import Mathlib.Data.Nat.Find

/-! Section 6. A shortest veto and a large-gain suffix. A finite
telescoping inequality suffices for the inverse-square weights. -/

@[expose] public section

namespace Collatz.B2

variable {x y n k m : ℕ} {g b t f c H : ℝ}

theorem Path.split_first (h : Path x y (n+1) g b) :
    ∃ z p q r, Path x z 1 p q ∧ Path z y n r (b-g/3) := by
  generalize he : n+1 = j at h
  induction h generalizing n with
  | nil => omega
  | @snoc z y k a p c hp hy ha e ih =>
    have hk : k = n := by omega
    subst k
    cases n with
    | zero =>
      cases hp
      refine ⟨y,_,_,1,(Path.nil _ (by assumption)).snoc hy ha e,?_⟩
      rw [show up a 0-1*scale a/3=0 by unfold up scale; ring]
      exact .nil _ hy
    | succ n =>
      obtain ⟨u,p₁,q₁,r,h₁,h₂⟩ := ih rfl
      refine ⟨u,p₁,q₁,r*scale a,h₁,?_⟩
      rw [show up a c-p*scale a/3=up a (c-p/3) by unfold up scale; ring]
      exact h₂.snoc hy ha e

def LargeSuffix (x y k m n : ℕ) (H : ℝ) :=
  ∃ z r p q g b, m < r ∧ r ≤ k ∧
    Path x z (k-r) p q ∧ Path z y r g b ∧ H ≤ g*(1+((n-r:ℕ):ℝ))^2

lemma telescope {d : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hh : g*d^2 < H) :
    H/(d+1)+g/3 ≤ H/d := by
  have hp : 0 < d := by linarith
  field_simp
  nlinarith only [hh,mul_le_mul_of_nonneg_left
    (show d ≤ d^2 by nlinarith) hg.le, mul_pos hg (sq_pos_of_pos hp)]

lemma large_suffix (hx : Path x y k g b) (hk : k ≤ n) (hh : 0 < H)
    (hb : table m y + H/(1+((n-k:ℕ):ℝ)) < b) :
    LargeSuffix x y k m n H := by
  induction k generalizing x b g with
  | zero =>
    have := hx.le_table (Nat.zero_le m)
    linarith only [this,hb,show 0 < H/(1+((n-0:ℕ):ℝ)) by positivity]
  | succ k ih =>
    have hm : m < k+1 := by
      by_contra! h
      exact (not_lt_of_ge (hx.le_table h)) (lt_of_le_of_lt (le_add_of_nonneg_right
        (by positivity)) hb)
    by_cases h : H ≤ g*(1+((n-(k+1):ℕ):ℝ))^2
    · refine ⟨x,k+1,1,0,g,b,hm,le_rfl,?_,hx,h⟩
      rw [Nat.sub_self]
      exact .nil _ hx.start_odd
    obtain ⟨z,p,q,r,h₁,h₂⟩ := hx.split_first
    have h₃ := telescope (by simp : (1:ℝ) ≤ 1+((n-(k+1):ℕ):ℝ))
      hx.gain_pos (lt_of_not_ge h)
    have hb' : table m y + H/(1+((n-k:ℕ):ℝ)) < b-g/3 := by
      rw [show n-k=n-(k+1)+1 by omega,Nat.cast_add,Nat.cast_one,← add_assoc]
      linarith only [hb,h₃]
    obtain ⟨w,j,p',q',r',b',hm',hk',hu,hv,he⟩ := ih h₂ (by omega) hb'
    refine ⟨w,j,p*p',q*p'+q',r',b',hm',by omega,?_,hv,he⟩
    rw [show k+1-j=1+(k-j) by omega]
    exact h₁.append hu

def Defeat (n y : ℕ) (g b t : ℝ) (k : ℕ) :=
  ∃ z p c, Path z y k p c ∧ Veto n g b t k c

/-- The extracted suffix need not veto. The path from the original
veto start to the suffix start is retained for later cancellation. -/
theorem shortest_suffix (hw : ¬ Wins y n g b t) (ht : 0 ≤ t) (hg : 0 < g)
    (hh : 0 < H) (hm : table m y + t*g + 2*H < b) :
    ∃ x k p c z r p' q' f b',
      Path x y k p c ∧ Veto n g b t k c ∧ k ≤ n ∧
      (∀ j < k, ¬Defeat n y g b t j) ∧
      m < r ∧ r ≤ k ∧ Path x z (k-r) p' q' ∧ Path z y r f b' ∧
      H ≤ f*(1+((n-r:ℕ):ℝ))^2 ∧ b' ≤ b+f/3 := by
  classical
  have hex : ∃ k, Defeat n y g b t k := by
    by_contra! hn
    exact hw (fun z k p c hp hv => hn k ⟨z,p,c,hp,hv⟩)
  let k := Nat.find hex
  obtain ⟨x,p,c,hp,hv⟩ := (show Defeat n y g b t k from Nat.find_spec hex)
  have hk : k ≤ n := by rcases hv with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have hs : ∀ j < k, ¬ Defeat n y g b t j := fun _ hj => Nat.find_min hex hj
  have hb : table m y+H/(1+((n-k:ℕ):ℝ)) < c := by
    have ht' := mul_nonneg ht hg.le
    have hu := div_le_self hh.le (by simp : (1:ℝ) ≤ 1+((n-k:ℕ):ℝ))
    rcases hv with ⟨_,h|h⟩|⟨_,h⟩ <;> linarith only [h,hm,ht',hu,hh]
  obtain ⟨z,r,p',q',f,b',hr,hr',h₁,h₂,h₃⟩ := large_suffix hp hk hh hb
  refine ⟨x,k,p,c,z,r,p',q',f,b',hp,hv,hk,hs,hr,hr',h₁,h₂,h₃,?_⟩
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨u,p₁,hu⟩ := h₂.drop_first
    by_contra! h
    exact hs r (by omega) ⟨u,p₁,_,hu,Or.inl ⟨by omega,Or.inl (by linarith)⟩⟩

end Collatz.B2
