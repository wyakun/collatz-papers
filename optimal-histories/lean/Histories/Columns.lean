module

public import Histories.ExactBlocks
public import Histories.Parent

/-! Materialized integer columns on their own periods. Raw prices translate by an additive term. All reads below are from the finite vectors. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def column (n : ℕ) : Vector ℕ (3^n) := Vector.ofFn fun i => row n (2*i.val+1)

def slot (n y : ℕ) : Fin (3^n) :=
  ⟨(y%(2*3^n))/2,by
    have := Nat.mod_lt y (by positivity : 0 < 2*3^n)
    omega⟩

def readColumn (n : ℕ) (v : Vector ℕ (3^n)) (y : ℕ) : ℕ :=
  v[(slot n y).val] + 2^(3*n)*(y-y%(2*3^n))

def fromColumns (k : ℕ) (p : Vector ℕ (3^k)) (q : Vector ℕ (3^(k+1))) (t : ℕ × ℕ) :=
  readBlock k (readColumn k p) (readColumn (k+1) q) t

open Classical

theorem row_translate (hy : y%2=1) (n : ℕ) :
    row n y = row n (y%(2*3^n)) + 2^(3*n)*(y-y%(2*3^n)) := by
  let z := y%(2*3^n)
  have hz : z%2=1 := by rw [show z=y%(2*3^n) by rfl,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _),hy]
  have hm : y ≡ z [MOD 3^n] := Nat.ModEq.of_dvd (dvd_mul_left _ 2) (Nat.mod_mod _ _).symm
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add,row_exact hy,row_exact hz,table_period hm,Nat.cast_mul,
    Nat.cast_sub (Nat.mod_le _ _),Nat.cast_pow,Nat.cast_ofNat]
  unfold z
  ring

theorem readColumn_eq (hy : y%2=1) (n : ℕ) : readColumn n (column n) y = row n y := by
  have he : 2*(slot n y).val+1 = y%(2*3^n) := by
    have h : y%(2*3^n)%2=1 := by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _),hy]
    unfold slot
    dsimp only
    omega
  rw [readColumn,column,Vector.getElem_ofFn]
  change row n (2*(slot n y).val+1) + _ = _
  rw [he]
  exact (row_translate hy n).symm

variable {p q : ℕ → ℕ}

lemma column_active (hp : ∀ y, y%2=1 → p y = row k y)
    (hq : ∀ y, y%2=1 → q y = row (k+1) y) : visibleRows k p q = active (k+1) := by
  rw [← visible_eq,visibleRows,visibleRows]
  apply filter_congr
  intro y hy
  have ho : y%2=1 := (mem_filter.mp hy).2
  rw [hp _ ho,hq _ ho]

theorem column_support (hp : ∀ y, y%2=1 → p y = row k y)
    (hq : ∀ y, y%2=1 → q y = row (k+1) y) : supportOf k p q = labels (k+1) := by
  rw [← support_eq k,supportOf,supportOf,column_active hp hq,visible_eq]
  apply image_congr
  intro y hy
  have ho := (mem_rows.mp (mem_active.mp hy).1).2
  rw [readStart,readStart,hq _ ho]

lemma column_block (hp : ∀ y, y%2=1 → p y = row k y)
    (hq : ∀ y, y%2=1 → q y = row (k+1) y) (t : ℕ × ℕ) :
    block k p q t = block k (row k) (row (k+1)) t := by
  rw [block,block,column_active hp hq,visible_eq]
  apply filter_congr
  intro y hy
  have ho := (mem_rows.mp (mem_active.mp hy).1).2
  rw [blockTag,blockTag,column_support hp hq,support_eq,readStart,readStart,hq _ ho]

theorem two_columns (k : ℕ) (t : ℕ × ℕ) :
    fromColumns k (column k) (column (k+1)) t = readBlock k (row k) (row (k+1)) t := by
  have hp := fun y (hy : y%2=1) => readColumn_eq hy k
  have hq := fun y (hy : y%2=1) => readColumn_eq hy (k+1)
  simp only [fromColumns,readBlock,column_block hp hq]
  have ho {y} (hy : y ∈ block k (row k) (row (k+1)) t) : y%2=1 :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
  apply Prod.ext
  · exact prod_congr rfl fun y hy => congrArg (8 * ·) (hp _ (ho hy))
  exact prod_congr rfl fun y hy => hq _ (ho hy)

open scoped Topology

theorem finite_column_recovery :
    Tendsto (fun k => ∑' t,
      |(let R := fromColumns k (column k) (column (k+1)) t
        log ((R.1:ℝ) / R.2)) - limitArray t|) atTop (𝓝 0) := by
  simp only [two_columns]
  exact executable_recovery

end
end Collatz.Histories
