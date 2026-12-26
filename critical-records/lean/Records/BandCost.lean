module

public import Records.BandTransport

/-! The count of displacements is combined with the exact ratio of the two product weights before summing over any length difference. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {S j d m r : ℕ} {y z K : ℝ}

lemma shift_poly (d r : ℕ) : db d ≤ ((r:ℝ)+4)^2*db (d+r) := by
  apply (shift_back d r).trans
  apply mul_le_mul_of_nonneg_right _ (decay_pos _).le
  calc
    _ ≤ rt r^4 := pow_le_pow_right₀ (one_le_rt _) (by decide)
    _ ≤ _ := by
      rw [show 4=2*2 by decide,pow_mul,rt_sq]
      gcongr
      norm_num

lemma image_cost (hy : 1 ≤ y) (hz : 0 ≤ z) (hu : z ≤ (r:ℝ)) (d : ℕ) :
    prob slope (pinned ((r:ℝ)+1) (newEnd r y z) (S := d)) ≤
      constantB*((r:ℝ)+4)*(2*y*(r+4))*(((r:ℝ)+4)^2*db (d+r)) := by
  have h : 0 ≤ (r:ℝ)+1+newEnd r y z := by
    unfold newEnd
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) slope_bias.1.le]
  apply (pinned_cost (by positivity) h _).trans
  have hc := constantB_pos
  have hd := decay_pos (d+r)
  have hl := decay_pos d
  have hm : (r:ℝ)+1+newEnd r y z+2 ≤ 2*y*(r+4) := by
    unfold newEnd
    nlinarith [mul_le_mul_of_nonneg_left slope_bias.2.le (Nat.cast_nonneg (α := ℝ) r),
      mul_nonneg (sub_nonneg.mpr hy) (Nat.cast_nonneg (α := ℝ) r)]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hc.le) hm
    (by linarith) (by positivity)) (shift_poly d r) hl.le (by positivity)

def tollC (K : ℝ) := (2*K+5)*constantB^2*2

lemma tollC_pos (hK : 0 ≤ K) : 0 < tollC K := by
  have := constantB_pos
  unfold tollC
  positivity

lemma rival_mass (hK : 0 ≤ K) (hy : 1 ≤ y) (j d r : ℕ) :
    prob slope (rival K y j d (S := j+(d+r))) ≤
      tollC K*y*db j*db (d+r)*(((r:ℝ)+4)^6*rho^r) := by
  let C := (2*K+5)*(5/2:ℝ)^r*((1-slope)^r*
    (constantB*((r:ℝ)+4)*(2*y*(r+4))*(((r:ℝ)+4)^2*db (d+r))))
  have hd := decay_pos (d+r)
  have hj := decay_pos j
  have hc := constantB_pos
  have hs := slope_bias.compl.1
  have hy' : 0 ≤ y := by linarith
  have hp : 0 ≤ C := by unfold C; positivity
  have head : prob slope (clipped 0 r (j := j)) ≤ ((r:ℝ)+4) *
      (constantB*1*((r:ℝ)+4)*db j) := by
    apply (clipped_mass le_rfl (Nat.cast_nonneg _) _).trans
    rw [zero_add,zero_add]
    gcongr <;> norm_num
  apply le_trans _ ((mul_le_mul_of_nonneg_left head hp).trans _)
  · rw [prob,E_append,prob,← E_mul]
    apply E_mono slope_bias
    intro u
    by_cases hu : clipped 0 r u
    · rw [ite_eq_left hu,mul_one]
      let P := subEvent (d := d) (newEnd r y (level u j)) (r := r)
      have hm (Δ : ℤ) (_ : Δ ∈ shifts K r) :=
        (sub_price Δ (newEnd r y (level u j)) d r).trans
          (mul_le_mul_of_nonneg_left (image_cost hy
            (by simpa [level] using hu.1 _ le_rfl) hu.2 d) (pow_nonneg hs.le r))
      change prob slope (fun v : Bits (d+r) => rival K y j d (Fin.append u v)) ≤ _
      apply le_trans (prob_mono slope_bias (P := fun v : Bits (d+r) => rival K y j d (Fin.append u v))
        (R := fun v => ∃ Δ ∈ shifts K r, P Δ v)
        (fun _ h => (rival_image hK h).2))
      exact (union_price (shifts K r) P hm).trans
        (mul_le_mul_of_nonneg_right (shifts_card hK r) (by positivity))
    rw [ite_eq_right hu,mul_zero]
    have hn (v : Bits (d+r)) : ¬ rival K y j d (Fin.append u v) :=
      fun h => hu (rival_image hK h).1
    simp [hn]
  exact le_of_eq (by unfold tollC C rho; rw [mul_pow (5/2:ℝ)]; ring)

lemma unions {ι : Type} (s : Finset ι) (P : ι → Bits S → Prop) :
    prob slope (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prob slope (P i) := by
  simpa only [false_or,prob_false,zero_add] using
    or_union_bound s (fun _ : Bits S => False) P

lemma threat_mass (hK : 0 ≤ K) (hy : 1 ≤ y) (hj : j ≤ S) :
    prob slope (threat K y j (S := S)) ≤
      tollC K*y*db j*db (S-j)*series 6 rho := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  let P (r : ℕ) := rival K y j (m-r) (S := j+m)
  apply le_trans _ ((unions (range (m+1)) P).trans _)
  · apply prob_mono slope_bias
    rintro x ⟨d,h⟩
    have hd := rival_length h (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left] at hd
    exact ⟨m-d,mem_range.mpr (by omega),by unfold P; rwa [Nat.sub_sub_self hd]⟩
  have hc := tollC_pos hK
  have hl := decay_pos j
  have hm := decay_pos m
  have hb : 0 < y := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (series_le 6 rho_bounds.1.le rho_bounds.2 (range (m+1))) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hr))
  unfold P
  rw [Nat.add_sub_cancel_left,Nat.add_comm r d]
  exact rival_mass hK hy _ _ _

def threats (K y : ℝ) (L : ℕ) (x : Bits S) := ∃ j ∈ interior L S, threat K y j x

def threatC (K : ℝ) := tollC K * series 6 rho * 16

theorem threats_mass (hK : 0 ≤ K) (hy : 1 ≤ y) (L S : ℕ) :
    prob slope (threats K y L (S := S)) ≤ threatC K * remainder L * y * db S := by
  apply (unions (interior L S) (threat K y)).trans
  apply le_trans (sum_le_sum fun j hj => threat_mass hK hy (interior_le hj))
  have hc := tollC_pos hK
  have hh := series_pos 6 rho_bounds.1 rho_bounds.2
  have hb : 0 < y := by linarith
  apply le_trans _ ((mul_le_mul_of_nonneg_left (central_sum S L)
    (show 0 ≤ tollC K * y * series 6 rho by positivity)).trans _)
  · rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  exact le_of_eq (by unfold threatC; ring)

end Band

end
end Collatz.B2
