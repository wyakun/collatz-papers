module

public import Records.Replace

/-! The first substitution leaves a fixed run of zeros. Two free parts
on opposite sides suffice. Middle bits may be integrated in either order
after the short pieces next to the inserted zeros are fixed. -/

@[expose] public section

namespace Collatz.B2

open Finset Rates Rees Exchange Classical

noncomputable section

variable {a b d e r l k u D : ℕ} {B v : ℝ} {cs ts : List Cut}

lemma cost_append (cs ts : List Cut) : cost (ts ++ cs) = cost ts * cost cs := by
  simp only [cost,volume,List.map_append,List.prod_append,List.length_append,pow_add]
  ring

/-- Early cuts can see some fixed bits of the second word. Only the
last, still free, segment of that word must be invisible to them. -/
lemma two_free (hf : ∀ j ≥ D, FreeAt B v j)
    (h₁ : Fits B v D 0 0 a cs) (h₂ : Fits B v D u u d ts)
    (ho : ∀ i ∈ cs, i.b ≤ u ∨ d = 0)
    (s c t k Z n : ℕ) (ht : t ≤ u)
    (P : Bits a → Bits d → Prop)
    (hp : ∀ x y, P x y → count x = s ∧ count y = k ∧
      n = s+c ∧ n = t+k ∧ cell (ts ++ cs) n (Z + M c*num x + N u*num y)) :
    E slope (fun x => prob slope (P x)) ≤ cost (ts ++ cs) := by
  rw [cost_append]
  apply le_trans _ (mul_le_mul_of_nonneg_left (peel hf h₁ c s Z) h₂.cost_nonneg)
  conv_rhs => rw [prob,← E_mul]
  apply E_mono slope_bias
  intro x
  split
  · rw [mul_one]
    apply le_trans _ (peel hf (h₂.lower ht) 0 k (Z+M c*num x))
    apply prob_mono slope_bias
    intro y hy
    obtain ⟨_,h,_,hn,he⟩ := hp x y hy
    refine ⟨h,?_⟩
    intro i hi
    rw [show M 0 = 1 by rfl,mul_one,Nat.add_zero,← hn]
    exact he _ (List.mem_append.mpr (Or.inl hi))
  · rename_i h
    rw [mul_zero]
    apply le_of_eq
    apply prob_empty
    intro y hy
    obtain ⟨hx,_,hn,_,he⟩ := hp x y hy
    apply h
    refine ⟨hx,?_⟩
    intro i hi
    have ht' := he i (List.mem_append.mpr (Or.inr hi))
    have hd : ∃ z, N u * num y = N i.b * z := by
      rcases ho i hi with h|h
      · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h
        exact ⟨N j*num y,by rw [hj,N_add,mul_assoc]⟩
      subst d
      have hz : num y = 0 := by
        obtain ⟨z,rfl⟩ := realize y
        rw [num_bits,offset]
      exact ⟨0,by rw [hz,mul_zero,mul_zero]⟩
    obtain ⟨j,hj⟩ := hd
    rw [Cut.hit,hj,Interior.invisible] at ht'
    rw [zero_add,← hn,show N 0 = 1 by rfl,one_mul]
    exact ht'

def padded (cs : List Cut) (r l k Z : ℕ) (x : Bits a) (y : Bits d) :=
  count x = l ∧ count y = k ∧
  cell cs (l+k) (Z + M k*num x + N (a+r)*num y)

lemma padded_middle (hf : ∀ j ≥ D, FreeAt B v j)
    (h₁ : Fits B v D 0 0 a cs)
    (h₂ : Fits B v D (a+b+r+e) (a+b+r+e) d ts)
    (ho : ∀ i ∈ cs, i.b ≤ a+b+r+e ∨ d = 0)
    (hl : l ≤ a+b) (k Z : ℕ) (p : Bits b) (q : Bits e) :
    E slope (fun x : Bits a => prob slope (fun y : Bits d =>
      padded (ts ++ cs) r l k Z (Fin.append x p) (Fin.append q y))) ≤ cost (ts ++ cs) := by
  let W := Z + M k * N a * num p + N (a+b+r)*M (k-count q)*num q
  apply two_free hf h₁ h₂ ho (l-count p) (count p+k) (l+count q) (k-count q) W (l+k)
    (by have := count_le q; omega)
  intro x y h
  obtain ⟨hx,hy,he⟩ := h
  rw [count_append] at hx hy
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rw [num_append,num_append,show count y=k-count q by omega] at he
  have hh : W + M (count p+k) * num x + N (a+b+r+e)*num y =
      Z + M k*(M (count p)*num x+N a*num p) +
        N (a+b+r)*(M (k-count q)*num q+N e*num y) := by
    unfold W
    rw [M_add,N_add (a+b+r)]
    ring
  rwa [hh]

theorem padded_bound (hf : ∀ j ≥ D, FreeAt B v j)
    (h₁ : Fits B v D 0 0 a cs)
    (h₂ : Fits B v D (a+b+r+e) (a+b+r+e) d ts)
    (ho : ∀ i ∈ cs, i.b ≤ a+b+r+e ∨ d = 0)
    (hl : l ≤ a+b) (k Z : ℕ) :
    E slope (fun x : Bits (a+b) => prob slope (fun y : Bits (e+d) =>
      padded (ts ++ cs) r l k Z x y)) ≤ cost (ts ++ cs) := by
  rw [E_append]
  let f (x : Bits a) (p : Bits b) (q : Bits e) (y : Bits d) : ℝ :=
    if padded (ts ++ cs) r l k Z (Fin.append x p) (Fin.append q y) then 1 else 0
  simp only [prob,E_append e d]
  change E slope (fun x => E slope (fun p => E slope (fun q => E slope (f x p q)))) ≤ _
  rw [E_swap (fun x p => E slope (fun q => E slope (f x p q)))]
  rw [← E_const (n := b) slope (cost _)]
  apply E_mono slope_bias
  intro p
  rw [E_swap (fun x q => E slope (f x p q)),← E_const (n := e) slope (cost _)]
  apply E_mono slope_bias
  intro q
  exact padded_middle hf h₁ h₂ ho hl k Z p q

end
end Collatz.B2
