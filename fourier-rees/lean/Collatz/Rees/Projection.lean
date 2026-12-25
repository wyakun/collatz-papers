module

public import Collatz.Rees.Least
public import Collatz.Rees.Coordinates

/-!
# The two preimages of an actual odd endpoint

The even branch shifts the source by N and the target by M.
At fixed total the two canonical estimates therefore give a
factor two with the same relative error.
-/

@[expose] public section

namespace Collatz.Rees

open Finset Function

def back (a d m : ℕ) := a + m - d%m

lemma back_iff {m : ℕ} (hm : 0 < m) (a d x : ℕ) :
    x + d ≡ a [MOD m] ↔ x ≡ back a d m [MOD m] := by
  have hh : d%m ≤ a + m := (Nat.mod_lt d hm).le.trans (Nat.le_add_left _ _)
  have he : back a d m + d ≡ a [MOD m] := by
    apply ((Nat.mod_modEq d m).symm.add_left _).trans
    rw [back,Nat.sub_add_cancel hh]
    simp [Nat.ModEq]
  exact ⟨fun h => (h.trans he.symm).add_right_cancel' _,fun h => (h.add_right _).trans he⟩

lemma odd_projection {p b : ℕ} (hp : 0 < p) (hb : b%2 = 1)
    (s u : ℕ) :
    (u ≡ b [MOD N p] → Schedule.fixBit u = 0) ∧
    (u + M s ≡ b [MOD N p] → Schedule.fixBit u = 1) := by
  have hd : 2 ∣ N p := dvd_pow_self _ hp.ne'
  have ht := M_odd s
  constructor
  · intro h
    have he : u%2 = 1 := Eq.trans (h.of_dvd hd) hb
    simp [Schedule.fixBit,he]
  intro h
  have he : (u+M s)%2 = 1 := Eq.trans (h.of_dvd hd) hb
  simp [Schedule.fixBit,show u%2 = 0 by omega]

namespace Schedule

def event (F : Schedule) (s h p a b : ℕ) :=
  F.n s ≡ a [MOD M h] ∧ F.u s ≡ b [MOD N p]

theorem preimages (F : Schedule) {s h p a b S : ℕ} (hp : 0 < p) (hb : b%2 = 1)
    (hs : F.E s = S) :
    (F.initial s ≡ a [MOD M h] ∧ F.final s ≡ b [MOD N p]) ↔
    F.event s h p a b ∨ F.event s h p (back a (N S) (M h)) (back b (M s) (N p)) := by
  rw [initial,final,hs,event,event,← back_iff (M_pos _),← back_iff (N_pos _)]
  have h₀ := odd_projection hp hb s (F.u s)
  by_cases he : F.u s%2 = 0
  · have hn : ¬F.u s ≡ b [MOD N p] := by
      intro h
      simpa [fixBit,he] using h₀.1 h
    simp [hn,fixBit,he]
  have hn : ¬F.u s + M s ≡ b [MOD N p] := by
    intro h
    simpa [fixBit,he] using h₀.2 h
  simp [hn,fixBit,he]

theorem disjoint (F : Schedule) {s h p a b S : ℕ} (hp : 0 < p) (hb : b%2 = 1)
    (ha : F.event s h p a b) :
    ¬F.event s h p (back a (N S) (M h)) (back b (M s) (N p)) := by
  intro ht
  have h₀ := odd_projection hp hb s (F.u s)
  have h1 := h₀.1 ha.2
  have h2 := h₀.2 ((back_iff (N_pos _) _ _ _).mpr ht.2)
  omega

open Classical in
/-- A finite weighted version. The hypotheses give an additive error e
at each canonical pair. Set c = 1/K and e equal to c times the
desired relative error. -/
theorem joint_error {I : Type*} (A : Finset I) (F : I → Schedule) (w : I → ℝ)
    {s S h p a b : ℕ} (hs : 0 < s) (hp : 0 < p) (hb : b%2 = 1)
    (h0 : ∀ i ∈ A, (F i).E 0 = 0) (ht : ∀ i ∈ A, (F i).E s = S)
    {c e : ℝ} (hc : ∀ x y, |(∑ i ∈ A, if (F i).event s h p x y then w i else 0) - c| ≤ e) :
    |(∑ i ∈ A, if (F i).initial s ≡ a [MOD M h] ∧ U^[s] ((F i).initial s) ≡ b [MOD N p]
      then w i else 0) - 2*c| ≤ 2*e := by
  let a' := back a (N S) (M h)
  let b' := back b (M s) (N p)
  have heq : (∑ i ∈ A, if (F i).initial s ≡ a [MOD M h] ∧
      U^[s] ((F i).initial s) ≡ b [MOD N p] then w i else 0) =
      (∑ i ∈ A, if (F i).event s h p a b then w i else 0) +
      (∑ i ∈ A, if (F i).event s h p a' b' then w i else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have he := (F i).preimages (h := h) (a := a) hp hb (ht i hi)
    rw [(actual_pair (h0 i hi) hs).2.2]
    by_cases hf : (F i).event s h p a b
    · have hg : ¬(F i).event s h p a' b' := (F i).disjoint hp hb hf
      simp [he,hf,show ¬(F i).event s h p (back a (N S) (M h)) (back b (M s) (N p)) from hg,a',b']
    simp [he,hf,a',b']
  rw [heq,two_mul,two_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hc a b) (hc a' b'))

end Schedule

end Collatz.Rees
