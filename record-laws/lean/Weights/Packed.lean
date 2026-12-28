module

public import Weights.Short

/-! The compact format orders units by slot and stores just
the terminal interval of rows for each column. All bit positions
are measured from the least significant bit. -/

@[expose] public section

namespace Collatz.Weights
namespace Grid

open Finset Function B2
open scoped Classical

noncomputable section

variable {n y k i r a : ℕ}

lemma stop_exists (u : ℕ) : ∃ j : ℕ, j = 1152 ∨ active (j+1) (residue u) 0 :=
  ⟨1152,Or.inl rfl⟩

def startRow (u : ℕ) := Nat.find (stop_exists u)

lemma start_le (u : ℕ) : startRow u ≤ 1152 :=
  Nat.find_min' (stop_exists u) (.inl rfl)

theorem start_iff (u : ℕ) (hi : i < 1152) :
    startRow u ≤ i ↔ active (i+1) (residue u) 0 := by
  constructor
  · intro h
    have hs : startRow u = 1152 ∨ active (startRow u+1) (residue u) 0 :=
      Nat.find_spec (stop_exists u)
    exact active_up (hs.resolve_left (h.trans_lt hi).ne) (Nat.succ_le_succ h)
  intro h
  exact Nat.find_min' (stop_exists u) (.inr h)

def colBase (u : ℕ) := ∑ j ∈ range u, (1152-startRow j)

lemma base_step (u : ℕ) : colBase (u+1) = colBase u + (1152-startRow u) := by
  rw [colBase,sum_range_succ,colBase]

lemma base_mono : Monotone colBase := by
  apply monotone_nat_of_le_succ
  intro j
  rw [base_step]
  exact Nat.le_add_right _ _

abbrev Site := {p : Fin 1152 × Fin nUnits // active (p.1.val+1) (residue p.2) 0}

def serial (x : Site) := colBase x.val.2 + (x.val.1.val-startRow x.val.2)

lemma serial_bounds (x : Site) :
    colBase x.val.2 ≤ serial x ∧ serial x < colBase (x.val.2.val+1) := by
  have h := (start_iff _ x.val.1.isLt).mpr x.property
  have hg := x.val.1.isLt
  rw [base_step,serial]
  omega

lemma serial_lt (x : Site) : serial x < colBase nUnits :=
  (serial_bounds x).2.trans_le (base_mono x.val.2.isLt)

lemma serial_strict {x y : Site} (h : x.val.2.val < y.val.2.val) : serial x < serial y :=
  (serial_bounds x).2.trans_le ((base_mono h).trans (serial_bounds y).1)

theorem serial_injective : Injective serial := by
  intro x y h
  have e : x.val.2.val = y.val.2.val :=
    le_antisymm (le_of_not_gt fun he => h.symm.not_lt (serial_strict he))
      (le_of_not_gt fun he => h.not_lt (serial_strict he))
  refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext e))
  have hx := (start_iff _ x.val.1.isLt).mpr x.property
  have hy := (start_iff _ y.val.1.isLt).mpr y.property
  rw [serial,serial,e] at h
  rw [e] at hx
  omega

lemma serial_onto (hk : k < colBase nUnits) : ∃ x : Site, serial x = k := by
  suffices h : ∀ u ≤ nUnits, k < colBase u → ∃ x : Site, serial x = k from
    h _ le_rfl hk
  intro u
  induction u with
  | zero => simp [colBase]
  | succ u ih =>
    intro hu hk'
    rcases lt_or_ge k (colBase u) with he|he
    · exact ih (Nat.le_of_succ_le hu) he
    rw [base_step] at hk'
    let j := k-colBase u+startRow u
    have hj : j < 1152 := by unfold j; omega
    have ha := (start_iff u hj).mp (show startRow u ≤ j by unfold j; omega)
    let x : Site := ⟨(⟨j,hj⟩,⟨u,hu⟩),ha⟩
    exact ⟨x,show colBase u+(j-startRow u) = k by unfold j; omega⟩

abbrev Field := Fin (2^22)

def joinFields : ℕ → (ℕ → Field) → ℕ
  | 0, _ => 0
  | n+1, f => (f 0).val + 2^22*joinFields n (fun i => f (i+1))

def extractField (z j : ℕ) : Field :=
  ⟨z / 2^(22*j) % 2^22, Nat.mod_lt _ (by decide)⟩

lemma fields_bound (f : ℕ → Field) (n : ℕ) : joinFields n f < 2^(22*n) := by
  induction n generalizing f with
  | zero => simp [joinFields]
  | succ n ih =>
    have ht := ih (fun i => f (i+1))
    have h₀ := (f 0).isLt
    rw [joinFields,Nat.mul_succ,add_comm (22*n),pow_add]
    omega

lemma extract_join (f : ℕ → Field) (hi : i < n) :
    extractField (joinFields n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      apply Fin.ext
      change joinFields (n+1) f / 2^(22*0) % 2^22 = _
      rw [joinFields,Nat.mul_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (f 0).isLt]
    | succ i =>
      rw [← show extractField (joinFields n (fun j => f (j+1))) i = f (i+1)
        from ih _ (Nat.lt_of_succ_lt_succ hi)]
      apply Fin.ext
      simp only [extractField,joinFields,Nat.mul_succ,add_comm (22*i),pow_add,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2^22),
        Nat.div_eq_of_lt (f 0).isLt,zero_add]

def digitList (w : ShortTable) : ℕ → Field :=
  Function.extend serial (fun x => w x.val.1 x.val.2 x.property) (fun _ => 0)

def code22 (w : ShortTable) := joinFields (colBase nUnits) (digitList w)

def parse22 (z : ℕ) : ShortTable :=
  fun i u h => extractField z (serial ⟨(i,u),h⟩)

theorem code22_lt (w : ShortTable) : code22 w < 2^(22*colBase nUnits) :=
  fields_bound _ _

theorem parse22_code22 (w : ShortTable) : parse22 (code22 w) = w := by
  funext i u h
  let x : Site := ⟨(i,u),h⟩
  exact (extract_join (digitList w) (serial_lt x)).trans
    (serial_injective.extend_apply (fun s => w s.val.1 s.val.2 s.property) _ x)

theorem packed_iff :
    (∃ w : ShortTable, ShortCheck w) ↔
      ∃ z < 2^(22*colBase nUnits), ShortCheck (parse22 z) := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨code22 w,code22_lt w,by rwa [parse22_code22]⟩
  rintro ⟨z,_,h⟩
  exact ⟨_,h⟩

theorem packed_suffices (z : ℕ) (h : ShortCheck (parse22 z)) : Certificate :=
  ⟨_,(short_iff _).mp h⟩

end
end Grid
end Collatz.Weights
