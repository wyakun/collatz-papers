module

public import Records.Cap

/-! A finite certificate for a bound at an odd endpoint. The last branch also certifies every larger gap by monotonicity. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Examples

variable {n k y x z p r q g a : ℕ} {f m : ℝ}

def accepts : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, g,p,r,q => enough 0 g p r q
  | n+1,y,g,p,r,q =>
    enough (n+1) g p r q ||
      (enough 0 g p r q &&
        (decide (y%3=0) ||
         (enough n (2^(n+4)*g) (2^(n+4)*p) (2^(n+4)*r+q) (3*q) &&
           (List.range (n+4)).all (fun a =>
             if 0<a ∧ 2^a*y%3=1 then
               accepts n (prev y a) (2^a*g) (2^a*p) (2^a*r+q) (3*q)
             else true))))

theorem certified (h : accepts n y g p r q = true)
    (hp : Path x y k f m) (hk : k ≤ n) : safe g p r q f m := by
  induction n generalizing x y k f m g p r q with
  | zero =>
    have hh := path_bound hp hk
    exact by_cap h hh.1 hh.2
  | succ n ih =>
    rw [accepts,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨h₀,h⟩
    · have hh := path_bound hp hk
      exact by_cap h hh.1 hh.2
    cases hp with
    | nil =>
      exact by_cap h₀ (by simp) (by simp)
    | @snoc z _ k a f m hp _ ha he =>
      obtain ⟨hl,hz⟩ := step_legal ha he
      have hy := unit_end he
      rw [Bool.or_eq_true,decide_eq_true_eq,or_iff_right hy,Bool.and_eq_true,
        List.all_eq_true] at h
      have hk' : k ≤ n := by omega
      rcases lt_or_ge a (n+4) with hu|hu
      · have ht := h.2 a (List.mem_range.mpr hu)
        unfold legal at hl
        rw [ite_eq_left hl,hz] at ht
        exact step_safe (ih ht hp hk')
      have hh := path_bound hp hk'
      exact longer (step_safe (by_cap h.1 hh.1 hh.2)) hp.gain_pos.le hp.intercept.1 hu

theorem upper (hy : y%2=1) (hq : 0 < q) (h : accepts n y 0 p 0 q = true) :
    table n y ≤ (p:ℝ)/q := by
  obtain ⟨X,k,g,hk,hp⟩ := table_attains hy n
  rcases certified h hp hk with h|h
  · have := hp.gain_pos
    norm_num at h
    exact ((show 0 ≤ (q:ℝ)*g by positivity).not_gt h).elim
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa using h.2

/-- At a positive gain bound the second comparison matters only at a tie. -/
theorem gain_first (hg : 0 < g) (hq : 0 < q)
    (h : accepts n y g p 0 q = true) (hp : Path x y k f m) (hk : k ≤ n) :
    f < (g:ℝ)/q ∨ f = (g:ℝ)/q ∧ m ≤ (p:ℝ)/q := by
  have hq' : 0 < (q:ℝ) := by positivity
  rw [lt_div_iff₀ hq',eq_div_iff hq'.ne',le_div_iff₀ hq',mul_comm f,mul_comm m]
  rcases certified h hp hk with h|⟨h,h'⟩
  · exact Or.inl h
  exact (h.resolve_left hg.ne').lt_or_eq.imp_right (fun he => ⟨he,by simpa using h'⟩)

end Examples

end
end Collatz.B2
