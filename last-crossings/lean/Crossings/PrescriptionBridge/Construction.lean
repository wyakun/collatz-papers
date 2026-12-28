module
public import Crossings.PrescriptionBridge.Initial
public import Crossings.Tail.Periodic

/-! The finite block test in the actual integer window, including uniqueness. -/
@[expose] public section
noncomputable section
namespace Crossings.PrescriptionBridge
open Function Filter Set Geometry MeasureTheory
open scoped Topology

variable {x : ℕ → ℕ} {l m : ℕ} {F Z : Set ℝ} {U : Ultrafilter ℕ}

/-- The prescribed integer is unique in the stipulated dyadic interval. -/
theorem Realized.unique (r : Realized x l m Z) (lp : 0 < l) (n y : ℕ)
    (lo : 2^(duration l n) ≤ y) (hi : y < 2^(duration l n + 1))
    (w : ∀ j < 4^n, word l (step^[l*j] y) = block l m (schedule Z n j)) :
    y = x n := by
  have words : word (duration l n) y = word (duration l n) (x n) := by
    funext i
    let j := i.val/l
    let k : Fin l := ⟨i.val%l,Nat.mod_lt _ lp⟩
    have hj : j < 4^n := (Nat.div_lt_iff_lt_mul lp).mpr
      (by rw [Nat.mul_comm]; exact i.isLt)
    have eq := congrArg Fin.val (congrFun ((w j hj).trans (r.uses n j hj).symm) k)
    change step^[k.val] (step^[l*j] y) % 2 =
      step^[k.val] (step^[l*j] (x n)) % 2 at eq
    have e : k.val + l*j = i.val := Nat.mod_add_div _ _
    rw [← iterate_add_apply,← iterate_add_apply,e] at eq
    exact Fin.ext eq
  have h := (word_iff _ _ _).mp words
  obtain ⟨los,his⟩ := r.size n
  rw [pow_succ] at hi his
  change y % 2^(duration l n) = x n % 2^(duration l n) at h
  rw [Nat.mod_eq_sub_mod lo,Nat.mod_eq_sub_mod los,
    Nat.mod_eq_of_lt (by omega : y-2^(duration l n) < 2^(duration l n)),
    Nat.mod_eq_of_lt (by omega : x n-2^(duration l n) < 2^(duration l n))] at h
  omega

/-- One common denominator q. Bounds on y are imposed at inputs only. -/
def Test (l m x : ℕ) (a b : ℝ) (k n : ℕ) : Prop :=
  ∃ (q : ℤ) (y : ℕ → ℤ), IsCoprime (↑(2^l : ℕ) : ℤ) q ∧
    q.natAbs < (2^l)^(4^(n-k)) ∧
    ∀ i, inside a b n i →
      (↑(2^l : ℕ) : ℤ) * y (i+1) = (↑(3^m : ℕ) : ℤ) * y i +
        q * intercept l (word l (step^[l*i] x)) ∧
      2 * (y i).natAbs < (2^l)^(4^(n-k))

variable {a b : ℝ}

theorem Realized.test_eq (r : Realized x l m Z) (hm : 2 ≤ m) (hl : m < l)
    (hb : b ≤ 1) (k n : ℕ) :
    Test l m (x n) a b k n ↔ (alphabet hm hl).Small Z a b k n := by
  have bound {i : ℕ} (hi : inside a b n i) : i < 4^n := by
    have e : (i:ℝ) < 4^n := (lt_add_one _).trans (hi.2.trans_le
      (mul_le_of_le_one_left (by positivity) hb))
    exact_mod_cast e
  unfold Test Alphabet.Small
  refine exists_congr fun q => exists_congr fun y => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  rw [r.uses n i (bound hi)]
  rfl

/-- Both eventual alternatives in Lemma 6.5 hold before choosing any
nonprincipal ultrafilter. The interval may have an endpoint at 0 or 1. -/
theorem Realized.block_test (r : Realized x l m (closure F))
    (hm : 2 ≤ m) (hl : m < l) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ((∀ t ∈ Ioo a b, t ∉ F) → ∀ k, ∀ᶠ n in atTop, k ≤ n ∧ Test l m (x n) a b k n) ∧
    ((∃ t ∈ Ioo a b, t ∈ F) → ∃ k, ∀ᶠ n in atTop, k ≤ n ∧ ¬ Test l m (x n) a b k n) := by
  constructor
  · intro dis k
    have s : closure F ⊆ (Ioo a b)ᶜ :=
      closure_minimal (fun _ ht hg => dis _ hg ht) isOpen_Ioo.isClosed_compl
    have g := empty_window (alphabet hm hl) (closure F) (a:=a) (b:=b)
      (fun _ hg ht => s ht hg) k
    filter_upwards [eventually_ge_atTop k,g] with n kn t
    exact ⟨kn,(r.test_eq hm hl hb k n).mpr t⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨k,hk⟩ := marked_window (alphabet hm hl) isClosed_closure ha ht.1 ht.2
      (subset_closure h)
    refine ⟨k,?_⟩
    filter_upwards [eventually_ge_atTop k,hk] with n kn no
    exact ⟨kn,fun h => no ((r.test_eq hm hl hb k n).mp h)⟩

theorem Realized.block_test_iff (r : Realized x l m (closure F))
    (hm : 2 ≤ m) (hl : m < l) (ha : 0 ≤ a) (hb : b ≤ 1)
    (inf : (U : Filter ℕ) ≤ atTop) :
    (∀ k, ∀ᶠ n in (U : Filter ℕ), Test l m (x n) a b k n) ↔ ∀ t ∈ Ioo a b, t ∉ F := by
  obtain ⟨yes,no⟩ := r.block_test hm hl ha hb
  constructor
  · intro h t ht tF
    obtain ⟨k,hk⟩ := no ⟨t,ht,tF⟩
    obtain ⟨_,pass,_,fail⟩ := ((h k).and (hk.filter_mono inf)).exists
    exact fail pass
  · exact fun h k => ((yes h k).filter_mono inf).mono fun _ hn => hn.2

theorem three_blocks :
    block 3 2 none = ![0,1,1] ∧
    block 3 2 (some false) = ![1,0,1] ∧
    block 3 2 (some true) = ![1,1,0] ∧
    Tail.fixed 3 2 = -10 ∧ Tail.phase 3 2 0 = -10 ∧
    Tail.phase 3 2 1 = -5 ∧ Tail.phase 3 2 2 = -7 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  norm_num [Tail.fixed,Tail.phase,block,hole,intercept,ones,Fin.sum_univ_succ]
  change (-((3:ℚ) ^ (∑ x : Fin 2,
    (if x.val < 3 ∧ ¬x.val = 0 then (1:Fin 2) else 0).val) * 10) + 2) / 4 = -7
  norm_num [Fin.sum_univ_two]

theorem Initial.fraction {z : ℝ} (r : Initial x l m z) (W : Orbit U l x) :
    volume.real (W.G W.Shadow) / volume.real W.band = z := by
  have e : volume.real W.band = velocity l m * Real.log 2 := by
    rw [Window.band,Real.volume_real_Ioo_of_le W.h₀_le_θ,
      (r.exact W).low,(r.exact W).terminal]
    ring
  rw [r.mass W,e,mul_assoc, mul_div_cancel_right₀ _ (mul_pos r.rises log_two_pos).ne']

/-- The discarded levels themselves are exactly the complementary times
in the same coordinates. There are no unaccounted discontinuities. -/
theorem Exact.removed (W : Orbit U l x) (e : Exact W m F)
    (hv : 0 < velocity l m) :
    W.removed W.Shadow = level l m '' (Ioo 0 1 \ F) := by
  ext h
  constructor
  · intro hR
    have hb : h ∈ W.band := by
      obtain ⟨a,b,ha,hb,hh,_⟩ := hR
      exact ⟨ha.1.trans hh.1,hh.2.trans hb.2⟩
    rw [e.band] at hb
    obtain ⟨t,ht,rfl⟩ := hb
    refine ⟨t,⟨ht,fun f => ?_⟩,rfl⟩
    have good : level l m t ∈ W.G W.Shadow := by rw [e.survives]; exact mem_image_of_mem _ f
    exact good.2.1 hR
  · rintro ⟨t,⟨ht,nf⟩,rfl⟩
    have hb : level l m t ∈ W.band := by rw [e.band]; exact mem_image_of_mem _ ht
    by_contra no
    have g : level l m t ∈ W.G W.Shadow := ⟨hb,no,e.continuous _ hb⟩
    rw [e.survives] at g
    obtain ⟨u,hu,eq⟩ := g
    exact nf ((levels hv).injective eq ▸ hu)

theorem nonprincipal_iff (U : Ultrafilter ℕ) :
    (∀ n, U ≠ pure n) ↔ (U : Filter ℕ) ≤ atTop := by
  constructor
  · intro h
    rcases U.le_cofinite_or_eq_pure with co | ⟨n,e⟩
    · exact co.trans_eq Nat.cofinite_eq_atTop
    · exact (h n e).elim
  · rintro g n rfl
    have e := (eventually_gt_atTop n).filter_mono g
    simp at e

/-- The integer realization, finite obstruction and both limiting sets for
one sequence and every nonprincipal ultrafilter on the depths. -/
theorem construction (l m : ℕ) (lp : 0 < l) (h : 1/gamma < (m:ℝ)/l)
    (upper : (m:ℝ)/l < 1) {F : Set ℝ} (sub : F ⊆ Ioo 0 1)
    (closed : IsClosed ((Subtype.val : Ioo (0:ℝ) 1 → ℝ) ⁻¹' F)) :
    ∃ x : ℕ → ℕ, Realized x l m (closure F) ∧
      (∀ n, ∃! y : ℕ, 2^(duration l n) ≤ y ∧ y < 2^(duration l n + 1) ∧
        ∀ j < 4^n, word l (step^[l*j] y) = block l m (schedule (closure F) n j)) ∧
      ∀ U : Ultrafilter ℕ, (∀ n, U ≠ pure n) →
        ∃ W : Orbit U l x, Exact W m F ∧
          W.removed W.Shadow = level l m '' (Ioo 0 1 \ F) ∧
          ∀ a b : ℝ, 0 ≤ a → b ≤ 1 →
            ((∀ k, ∀ᶠ n in (U : Filter ℕ), Test l m (x n) a b k n) ↔
              ∀ t ∈ Ioo a b, t ∉ F) := by
  obtain ⟨hl,rise,hv⟩ := slope lp h upper
  obtain ⟨_,_,x,r,win,valid⟩ := theorem_6_4 l m lp h upper sub closed
  refine ⟨x,r,fun n => ⟨x n,⟨(r.size n).1,(r.size n).2,r.uses n⟩,?_⟩,?_⟩
  · rintro y ⟨lo,hi,w⟩
    exact r.unique lp n y lo hi w
  intro U hu
  have inf := (nonprincipal_iff U).mp hu
  obtain ⟨W⟩ := win U inf
  exact ⟨W,valid W,(valid W).removed W hv,
    fun _ _ ha hb => r.block_test_iff (slope_requires_two hl rise) hl ha hb inf⟩

end Crossings.PrescriptionBridge
