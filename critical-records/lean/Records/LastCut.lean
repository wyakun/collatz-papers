module

public import Records.Digits

/-! The source class, terminal class and translated real slice form a single half-open circle test. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open Matching IntegerWindow
variable {n S h p X j k t l : ℕ} {w : Bits S} {z a b : ℝ}

structure Request where
  Z : ℝ
  Y : ℝ
  h : ℕ
  a : ℕ
  ds : List Digit

def Request.left (A : Request) (S : ℕ) := A.Z / N S
def Request.right (A : Request) (S : ℕ) := (A.Z+A.Y) / N S
def Request.parts (A : Request) (S : ℕ) := tiles (A.left S) (A.right S)
def Request.part (A : Request) (S j : ℕ) := span (A.left S) (A.right S) j

def box (n S h p a b : ℕ) := (box_exists n S h p a b).choose

def Request.index (A : Request) (n S p b j : ℕ) := box n S A.h p
  (back A.a (N S*j) (M A.h)) (back b (M n*j) (N p))

def Request.last (A : Request) (n S p b j : ℕ) : Cut :=
  ⟨S+p,A.h,-((A.index n S p b j+clip (A.left S) j)/K A.h p),
    A.part S j/K A.h p⟩

def Request.cuts (A : Request) (n S p b j : ℕ) :=
  A.last n S p b j :: A.ds.map Digit.cut

lemma base_angle (hn : 0 < n) (hw : marks w ∈ words n S) (h p : ℕ) :
    Interior.angle (n+h) (S+p) (num w) =
      (schedule S (marks w)).X n h p := by
  let F := schedule S (marks w)
  have ht : F.E n = S := terminal hw
  have he : F.B n = num w := schedule_num hw
  have hr : Interior.residue (n+h) (S+p) (num w) = F.source n h p := by
    apply F.source_unique
    · rw [ht,← N_add]
      exact Nat.mod_lt _ (N_pos _)
    rw [ht,← N_add,← M_add,he]
    exact Nat.modEq_zero_iff_dvd.mp (Interior.residue_spec (by omega) _ _)
  change _ = F.X n h p
  rw [Interior.angle,hr,Schedule.X,ht,N_add,Nat.cast_mul]

lemma part_iff (hk : 0 < (k:ℝ)) (hl : l < k) (ht : t < k)
    (hz : 0 ≤ z) (hz' : z < 1) (ha : 0 ≤ a) (hb : b ≤ 1) :
    Sample.rotate ((l+z)/k) (-((t+a)/k)) < (b-a)/k ↔ l=t ∧ a ≤ z ∧ z < b := by
  have hl' : (l:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hl
  have ht' : (t:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt ht
  rw [show (b-a)/k = (t+b)/k-(t+a)/k by ring,half_open (by positivity)
    ((div_lt_one hk).mpr (by linarith)) (by positivity) ((div_le_one hk).mpr (by linarith)),
    div_le_div_iff_of_pos_right hk,div_lt_div_iff_of_pos_right hk]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ : l < t+1 := by exact_mod_cast (show (l:ℝ) < t+1 by linarith)
    have h₄ : t < l+1 := by exact_mod_cast (show (t:ℝ) < l+1 by linarith)
    have h : l=t := by omega
    subst l
    exact ⟨rfl,by linarith,by linarith⟩
  rintro ⟨rfl,h₁,h₂⟩
  constructor <;> linarith

theorem last_iff (A : Request) (n S p b j : ℕ) {w : Bits S}
    (hn : 0 < n) (hw : marks w ∈ words n S) :
    half.test (A.last n S p b j) n (num w) ↔
    lift n S j (marks w) ∈ starts n S A.h p A.a b A.Z A.Y := by
  let F := schedule S (marks w)
  have hf : F.E n = S := terminal hw
  have hspec := (box_exists n S A.h p (back A.a (N S*j) (M A.h))
    (back b (M n*j) (N p))).choose_spec
  have hu := hspec.2 F hf
  obtain ⟨hz,hz'⟩ := Side.left.within F n
  rw [choice_iff hn hw]
  change Sample.rotate (Interior.angle (n+A.h) (S+p) (num w))
    (-((A.index n S p b j+clip (A.left S) j)/K A.h p)) <
    (clip (A.right S) j - clip (A.left S) j)/K A.h p ↔
    F.event n A.h p _ _ ∧ IntegerWindow.segment (A.left S) (A.right S) j (Side.left.coordinate F n)
  rw [base_angle hn hw,Schedule.X_eq,hu]
  exact part_iff (K_real _ _) (F.center_lt _ _ _) hspec.1 hz hz' (clip_nn _ _) (clip_le _ _)

end Starts

end
end Collatz.B2
