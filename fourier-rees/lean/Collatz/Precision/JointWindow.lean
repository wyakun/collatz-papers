module

public import Collatz.SparseMoment.Main
public import Collatz.Precision.Conditional

/-!
# Joint interval tests, actual endpoints and future parity words

The two external statements are given in Subspace/External.lean (places
infinity, 2 and 3) and Separation/External.lean (a linear form in logarithms).
-/

@[expose] public section

namespace Collatz.Precision.JointWindow

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical
noncomputable section

variable {I : Type*} {s S n h p q F : ℕ} {ε u v A C l w R : ℝ}

/-- A canonical source and endpoint residue together with one real interval. -/
def test (s h p a b : ℕ) (side : Side) (J : ℝ → Prop) (G : Schedule) :=
  G.event s h p a b ∧ J (side.coordinate G s)

lemma offset (side : Side) (G : Schedule) (hs : 0 < s) (h p : ℕ) :
    |G.Y s h p - (G.center s h p + side.coordinate G s)/K h p| ≤
      1/((N s:ℝ)*K h p) := by
  cases side
  · rw [Side.coordinate, ← G.X_eq, abs_of_pos (G.compare hs h p).1]
    exact (G.compare hs h p).2.le
  rw [Side.coordinate, ← G.Y_eq, sub_self, abs_zero]
  positivity

/-- Finite estimate. Both moduli remain in the circle while we cut the slice. -/
theorem slice (P : Sample I) (G : I → Schedule) (hs : 0 < s)
    (ht : ∀ i ∈ P.labels, (G i).E s = S)
    (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ)) (he : P.error (signal G s h p) F ≤ 1)
    (a b : ℕ) (side : Side) (hl : 0 ≤ l) (hw : 0 ≤ w) (hb : l+w ≤ 1)
    (J : ℝ → Prop) (jin : ∀ z, l < z → z < l+w → J z)
    (jout : ∀ z, J z → l ≤ z ∧ z ≤ l+w) :
    |P.prob (fun i => test s h p a b side J (G i)) - w/K h p| ≤
      w/K h p * P.error (signal G s h p) F + 4*(1/((N s:ℝ)*K h p)) + 7/R := by
  obtain ⟨t,hk,ho⟩ := box_exists s S h p a b
  exact slice_bound P (signal G s h p) (fun i => side.coordinate (G i) s)
    (fun i => (G i).center s h p) (fun i => (G i).event s h p a b)
    hR hF he (K_real h p) hk (by positivity) hl hw hb
    (fun i _ => ⟨(G i).center_lt _ _ _, (side.within _ _).1, (side.within _ _).2,
      offset side (G i) hs h p⟩)
    (fun i hi => ho (G i) (ht i hi)) J jin jout

lemma splitK (h p q : ℕ) : (K h (p+q):ℝ) = (K h p:ℝ) * N q := by
  simp only [K, N_add, Nat.cast_mul, mul_assoc]

lemma normal (h p q : ℕ) : (K h (p+q):ℝ) * (1/(N q:ℝ)/K h p) = 1 := by
  rw [splitK]
  have hk := K_real h p
  have hn := N_real q
  field_simp

lemma costs (s h p q : ℕ) (R : ℝ) :
    (K h (p+q):ℝ) * (4*(1/((N s:ℝ)*K h p)) + 7/R) =
      4*((N q:ℝ)/N s) + 7*((K h (p+q):ℝ)/R) := by
  rw [mul_add]
  apply congrArg₂ (·+·)
  · rw [splitK]
    have hk := K_real h p
    have hn := N_real s
    field_simp
  ring

theorem fixed (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : Fits v s h (p+q)) (a b : ℕ) (side : Side)
    (hl : 0 ≤ l) (hu : l + 1/N q ≤ 1) (J : ℝ → Prop)
    (jin : ∀ z, l < z → z < l+1/N q → J z)
    (jout : ∀ z, J z → l ≤ z ∧ z ≤ l+1/N q) :
    |(K h (p+q):ℝ) * value hs n (test s h p a b side J) - 1| ≤ (C+11)*loss A s := by
  have hp : Fits v s h p :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_left (M h) (N_mono (Nat.le_add_right p q)))).trans hk
  have hq : Fits v s h q :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_left (M h) (N_mono (Nat.le_add_left q p)))).trans hk
  have ht := slice (GapLaw.uniform s hs n) (schedule (s+n)) hs
    (S := s+n) (fun _ hw => terminal hw) t.smooth t.cubeFits (t.one hs hn hp)
    a b side hl (by positivity) hu J jin jout
  have he := mul_le_mul_of_nonneg_left ht (K_real h (p+q)).le
  rw [← show ∀ y, |(K h (p+q):ℝ)*y| = (K h (p+q):ℝ)*|y| from
    fun y => by rw [abs_mul,abs_of_pos (K_real _ _)],mul_sub,normal] at he
  refine he.trans ?_
  rw [add_assoc,mul_add,← mul_assoc,normal,one_mul,costs]
  have hb := t.band hs n hn h p hp
  unfold FourierError at hb
  linarith [t.grid_cost hk,t.displacement hq]

/-- Uniform relative error under either gap law. The only extra mathematical
inputs are precisely the two external statements of the original Rees theorem.
The real coordinate can be chosen on either side, one side at a time. -/
theorem joint_window (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p q, Fits v s h (p+q) → ∀ (a b : ℕ) (side : Side) (l : ℝ) (J : ℝ → Prop),
          0 ≤ l → l + 1/N q ≤ 1 →
          (∀ z, l < z → z < l+1/N q → J z) →
          (∀ z, J z → l ≤ z ∧ z ≤ l+1/N q) →
          |(K h (p+q):ℝ) * prob hs d (test s h p a b side J) - 1| ≤ C * loss A s := by
  obtain ⟨u,v,C,hv,hC,ht⟩ := available he ha (SparseMoment.band lines logs)
  refine ⟨v,(C+11)+1,hv,by positivity,?_⟩
  filter_upwards [ht] with s hready hs d hd h p q hk a b side l J hl hu jin jout
  obtain ⟨F,R,t⟩ := hready
  exact t.average he hs hd hk (Fits.one h (p+q)) le_rfl (by positivity : 0 ≤ C+11)
    (P := test s h p a b side J) (fun _ hn => fixed t hs hn hk a b side hl hu J jin jout)

/-- The true pair, with the extra lift bit exposed. The real coordinate
still refers to the canonical pair. -/
def actualTest (s h p a b j : ℕ) (side : Side) (J : ℝ → Prop) (G : Schedule) :=
  Schedule.fixBit (G.u s) = j ∧ Actual s h p a b G ∧ J (side.coordinate G s)

lemma lift_event (G : Schedule) (hs : 0 < s) (h₀ : G.E 0 = 0)
    (hS : G.E s = S) (hp : 0 < p) (h a b j : ℕ) (hb : b%2 = 1) (hj : j < 2)
    (side : Side) (J : ℝ → Prop) :
    actualTest s h p a b j side J G ↔
      test s h p (back a (N S*j) (M h)) (back b (M s*j) (N p)) side J G := by
  unfold actualTest Actual test Schedule.event
  rw [(Schedule.actual_pair h₀ hs).2.2, Schedule.initial, Schedule.final, hS,
    ← back_iff (M_pos _), ← back_iff (N_pos _)]
  constructor
  · rintro ⟨hj',hab,hJ⟩
    rw [hj'] at hab
    exact ⟨hab,hJ⟩
  · rintro ⟨⟨hx,hy⟩,hJ⟩
    have he : (G.u s + M s*j)%2 = 1 :=
      Eq.trans (hy.of_dvd (show 2 ∣ N p from dvd_pow_self _ hp.ne')) hb
    have hfix := (Schedule.parity_lift _ _ _).mp he
    rw [Nat.mod_eq_of_lt hj] at hfix
    exact ⟨hfix.symm, by rw [← hfix]; exact ⟨hx,hy⟩, hJ⟩

lemma lift_value (hs : 0 < s) (n : ℕ) (hp : 0 < p) (h a b j : ℕ) (hb : b%2 = 1)
    (hj : j < 2) (side : Side) (J : ℝ → Prop) :
    value hs n (actualTest s h p a b j side J) =
      value hs n (test s h p (back a (N (s+n)*j) (M h)) (back b (M s*j) (N p)) side J) := by
  unfold value Sample.prob Sample.mean
  apply sum_congr rfl
  intro W hw
  have hit := lift_event (schedule (s+n) W) hs (first hw) (terminal hw) hp h a b j hb hj side J
  simp only [hit]

/-- An actual joint law at linear precision, for either value of the lift
bit. In particular the normalization is K, not K/2, since the bit is fixed. -/
theorem actual_window (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p q, Fits v s h (p+q) → 0 < p →
          ∀ (a b j : ℕ), b%2 = 1 → j < 2 → ∀ (side : Side) (l : ℝ) (J : ℝ → Prop),
          0 ≤ l → l + 1/N q ≤ 1 →
          (∀ z, l < z → z < l+1/N q → J z) →
          (∀ z, J z → l ≤ z ∧ z ≤ l+1/N q) →
          |(K h (p+q):ℝ) * prob hs d (actualTest s h p a b j side J) - 1| ≤ C * loss A s := by
  obtain ⟨u,v,C,hv,hC,ht⟩ := available he ha (SparseMoment.band lines logs)
  refine ⟨v,(C+11)+1,hv,by positivity,?_⟩
  filter_upwards [ht] with s hready hs d hd h p q hk hp a b j hb hj side l J hl hu jin jout
  obtain ⟨F,R,t⟩ := hready
  apply t.average he hs hd hk (Fits.one h (p+q)) le_rfl (by positivity : 0 ≤ C+11)
  intro n hn
  rw [lift_value hs n hp h a b j hb hj side J]
  exact fixed t hs hn hk _ _ side hl hu J jin jout

/-- Information exposed before asking about any future bits. -/
def given (s h a j : ℕ) (side : Side) (J : ℝ → Prop) (G : Schedule) :=
  Schedule.fixBit (G.u s) = j ∧ start s h a G ∧ J (side.coordinate G s)

lemma given_eq (hs : 0 < s) (h a j : ℕ) (side : Side) (J : ℝ → Prop) :
    actualTest s h 1 a 1 j side J = given s h a j side J := by
  unfold actualTest given
  rw [initial_event hs]

lemma oddCode {m : ℕ} (w : Bits m) :
    ∃ b : ℕ, b%2 = 1 ∧ ∀ y : ℕ, y%2 = 1 →
      (bits (T y) m = w ↔ y ≡ b [MOD N (m+1)]) := by
  let word : Bits (m+1) := Fin.cons true w
  obtain ⟨b,hb⟩ := (parity_bijective _).surjective word
  change bits b.val (m+1) = word at hb
  have hzero : b.val%2 = 1 := by
    have h0 := congrFun hb 0
    change decide (b.val%2 = 1) = true at h0
    exact of_decide_eq_true h0
  have htail : bits (T b.val) m = w := by
    funext i
    have hi := congrFun hb i.succ
    rw [show word i.succ = w i by simp [word]] at hi
    rw [← hi]
    simp [bits, iterate_succ_apply]
    rfl
  refine ⟨b.val,hzero,fun y hy => ?_⟩
  rw [N,← bits_iff,bits_succ_iff,htail,hy,hzero,and_iff_right rfl]

lemma code_event {m b : ℕ} {w : Bits m} (hs : 0 < s)
    (hc : ∀ y : ℕ, y%2 = 1 → (bits (T y) m = w ↔ y ≡ b [MOD N (m+1)]))
    (h a j : ℕ) (side : Side) (J : ℝ → Prop) :
    (fun G : Schedule => given s h a j side J G ∧ bits (T (U^[s] (G.initial s))) m = w) =
      actualTest s h (m+1) a b j side J := by
  funext G
  apply propext
  have ho : U^[s] (G.initial s) % 2 = 1 := end_is_odd hs G
  rw [hc _ ho]
  unfold given actualTest start Actual
  tauto

/-- Relative error for every specified future shortcut word, after exposing
a lift bit, the starting ternary class and a short interval on either side. -/
theorem future_word (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h m q, Fits v s h (m+1+q) →
          ∀ (a j : ℕ), j < 2 → ∀ (side : Side) (l : ℝ) (J : ℝ → Prop),
            0 ≤ l → l + 1/N q ≤ 1 →
            (∀ z, l < z → z < l+1/N q → J z) →
            (∀ z, J z → l ≤ z ∧ z ≤ l+1/N q) →
            0 < prob hs d (given s h a j side J) ∧
            ∀ w : Bits m,
              |prob hs d (fun G => given s h a j side J G ∧
                bits (T (U^[s] (G.initial s))) m = w) / prob hs d (given s h a j side J)
                - 1/N m| ≤ C * loss A s * (1/N m) := by
  obtain ⟨v,C,hv,hC,ht⟩ := actual_window lines logs he ha
  refine ⟨v,4*C,hv,by positivity,?_⟩
  filter_upwards [ht,make_small ha (by norm_num : (0:ℝ)<1/2) C] with s ht' hu
  intro hs d hd h m q hk a j hj side l J hl hr jin jout
  have hk₁ : Fits v s h (1+q) := by
    have hlower : K h (1+q) ≤ K h (m+1+q) :=
      Nat.mul_le_mul_left _ (N_mono (by omega))
    exact (Nat.cast_le.mpr hlower).trans hk
  have hy := ht' hs d hd h 1 q hk₁ one_pos a 1 j rfl hj side l J hl hr jin jout
  rw [given_eq hs] at hy
  refine ⟨denominator (K_real _ _) hu hy,fun w => ?_⟩
  obtain ⟨b,hb,hc⟩ := oddCode w
  have hx := ht' hs d hd h (m+1) q hk (by omega) a b j hb hj side l J hl hr jin jout
  have hcst : (K h (1+q):ℝ) * N (m+1) / 2 = K h (m+1+q) := by
    rw [splitK,splitK]
    simp only [K,N_add,Nat.cast_mul,show N 1 = 2 by rfl,Nat.cast_ofNat]
    ring
  rw [← hcst] at hx
  have ht'' := relative_ratio (K_real _ _) (N_real _) hu hy hx
  rw [show (2:ℝ)/N (m+1) = 1/N m by
    rw [N_add,Nat.cast_mul,show N 1 = 2 by rfl,Nat.cast_ofNat]
    have hm := N_real m
    field_simp] at ht''
  rw [code_event hs hc,mul_assoc 4 C]
  exact ht''

end
end Collatz.Precision.JointWindow
