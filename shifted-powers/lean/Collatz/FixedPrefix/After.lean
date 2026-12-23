module

public import Collatz.Local.Words
public import Collatz.FixedPrefix.Totals

@[expose] public section

namespace Collatz.FixedPrefix

open Filter Topology Finset Classical Powers Rates SquareProfile SquareProfile.Condition Bridge Bridge.Line

noncomputable section

variable {n t : ℕ}

/-- Probability of an event for a fixed binary word followed by independent fair bits. -/
def after (c : Condition) (u : Bits n) (t : ℕ) :=
  fair (L := t-n) (fun v => event c (Fin.append u v))

lemma joined (hn : 0 < n) (u : Bits n) (c : Condition)
    (hs : c = safe → Safe u) (ht : n ≤ t) :
    after c u t = chance c n (count u) t := by
  unfold after chance fair
  apply sum_congr rfl
  intro v _
  have he : event c (Fin.append u v) ↔ keep c n (count u) t v := by
    cases c with
    | high => simp only [event,high_iff,count_append,keep,holds,and_true,Nat.add_sub_of_le ht]
    | safe =>
      convert viable hn u v (hs rfl) safe using 1
      rw [Nat.add_sub_of_le ht]
  simp only [he]

theorem nonviable (u : Bits n) (hs : ¬Safe u) :
    after safe u t = 0 := by
  unfold after fair
  exact sum_eq_zero (fun v _ => ite_eq_right (fun h => hs (Local.good_append u v h)))

theorem word_endpoint (hn : 0 < n) (u : Bits n) :
    Tendsto (fun t : ℕ => Real.sqrt t * (time t * after high u t) -
      density slope * ((Z slope ^ count u)⁻¹ / B slope ^ n) *
        (Z slope ^ phase t / (1-Z slope))) atTop (𝓝 0) := by
  apply (fixed_high (count_le u)).congr'
  filter_upwards [eventually_ge_atTop n] with t ht
  rw [joined hn u high (by simp) ht, price_eq (count_le u),high_right]

theorem word_survival (hn : 0 < n) (u : Bits n) (hs : Safe u) :
    Tendsto (fun t : ℕ => Real.sqrt t ^ 3 * (time t * after safe u t) -
      density slope * ((Z slope ^ count u)⁻¹ / B slope ^ n) * standard.flip.U (start n (count u)) *
        ∑' h : ℕ, Z slope ^ ((h:ℝ)+phase t) * standard.U (h+phase t)) atTop (𝓝 0) := by
  have hp : 0 ≤ start n (count u) := sub_nonneg.mpr (by rw [safe_iff] at hs; exact (hs n hn le_rfl).le)
  apply (fixed_survival (count_le u) hp).congr'
  filter_upwards [eventually_ge_atTop n] with t ht
  rw [joined hn u safe (fun _ => hs) ht]

end

end Collatz.FixedPrefix
