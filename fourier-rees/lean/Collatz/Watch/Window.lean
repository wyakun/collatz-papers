module

public import Collatz.Watch.Segment

/-!
# Prefix tests and factorization on the stopping event
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

variable {D H n u e r : ℕ} {k : ℤ} {β a : ℝ}

lemma Agree.shorter {g g' : Grid} {k l : ℤ} {i j : ℕ} (h : Agree g g' k l j) (hij : i ≤ j) :
    Agree g g' k l i :=
  ⟨fun _ hi => h.moduli _ (hi.trans hij),fun _ hi => h.points _ (hi.trans hij)⟩

lemma compare_first (hr : r < 2*H) (β a : ℝ) (u e : ℕ) (k : ℤ)
    (x : Bits (2*length r)) (y : Bits n) :
    atRadius r (fun z => initial β a H k (grid u e z)) u e H k (Fin.append x y) =
      atRadius r (fun z => initial β a H k (grid u e z)) u e H k x := by
  have hh := prefix_eq u e k x y
  have he := (hh.shorter (beyond r).le).at_cut (H := H)
  by_cases hx : cut (grid u e x) k H = r
  · simp only [atRadius,initial,he.mpr hx,hx,ite_true,ite_eq_left hr,hh.seen_eq]
  simp only [atRadius,ite_eq_right hx,ite_eq_right (mt he.mp hx)]

lemma compare_whole (hr : r < 2*H) (ht : 3*H ≤ D) (β a : ℝ) (u e : ℕ) (k : ℤ)
    (x : Bits (2*length r)) (y : Bits n) :
    atRadius r (fun z => whole β a D H k (grid u e z)) u e H k (Fin.append x y) =
      atRadius r (fun z => initial β a H k (grid u e z)) u e H k x *
        whole β a (D-length r) (H-length r) k (grid (u-count x) (e+2*length r) y) := by
  rw [← compare_first hr β a u e k x y]
  by_cases he : cut (grid u e (Fin.append x y)) k H = r
  · have hl := (room hr).trans ht
    have hh := seen_add (grid u e (Fin.append x y)) k (length r) (D-length r)
    rw [Nat.add_sub_of_le hl,restart] at hh
    simp only [atRadius,whole,initial,he,ite_true,ite_eq_left hr,pay he hr,restart,hh,Nat.cast_add]
    rw [← exp_add]
    ring_nf
  simp only [atRadius,ite_eq_right he,zero_mul]

end

end Collatz.Watch
