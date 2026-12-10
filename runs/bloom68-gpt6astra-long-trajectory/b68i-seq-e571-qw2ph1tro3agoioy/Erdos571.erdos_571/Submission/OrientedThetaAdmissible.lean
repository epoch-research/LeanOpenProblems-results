import Submission.OrientedThetaCounting

/-!
# Admissible paths and physical packing

Goodness is constant on a fibre of ADMISSIBLE paths.  The fixed-role count
and the packing bounds below apply to ANY retained subfamily, not only to a
complete endpoint fibre.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.OrientedTheta
open SimpleGraph Finset RootedPacking StationaryTree TreeCut

/-- A monotone, deliberately wasteful version of Janzer's path thresholds.
It dominates the maximum-product recurrence and retains F₁=1, F₂=1+2L. -/
noncomputable def threshold (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => 1 + 2*L*(n+1)^2*(threshold L (n+1))^2

theorem threshold_pos (L n : ℕ) : 0 < threshold L n := by
  rcases n with _ | _ | n <;> simp only [threshold] <;> omega

theorem threshold_mono {L : ℕ} (hL : 0 < L) : Monotone (threshold L) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | n
  · simp [threshold]
  · have hp := threshold_pos L (n+1)
    have hn : 1 ≤ (n+1)^2 := one_le_pow₀ (by omega)
    have hcoef : 1 ≤ 2*L*(n+1)^2 := by nlinarith
    change threshold L (n+1) ≤ 1+2*L*(n+1)^2*(threshold L (n+1))^2
    nlinarith [Nat.mul_le_mul_right ((threshold L (n+1))^2) hcoef,
      Nat.le_self_pow (by omega : 2 ≠ 0) (threshold L (n+1))]

@[simp] theorem threshold_one (L : ℕ) : threshold L 1 = 1 := rfl
@[simp] theorem threshold_two (L : ℕ) : threshold L 2 = 1+2*L := by simp [threshold]

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Recursive goodness. Lengths zero and one are harmless base cases. -/
noncomputable def Good (F : ℕ → ℕ) : (n : ℕ) → Path G n → Prop
  | 0, _ => True
  | 1, _ => True
  | n+2, p =>
    (∀ (k : ℕ), 0 < k → k < n+2 → ∀ (r : ℕ) (h : r+k ≤ n+2),
      Good F k (p.subpath k r h)) ∧
    ((univ : Finset (Path G (n+2))).filter (fun q =>
      q.first = p.first ∧ q.last = p.last ∧
      ∀ (k : ℕ), 0 < k → k < n+2 → ∀ (r : ℕ) (h : r+k ≤ n+2),
        Good F k (q.subpath k r h))).card ≤ F (n+2)
termination_by n => n

def Admissible (F : ℕ → ℕ) (n : ℕ) (p : Path G n) : Prop :=
  ∀ (k : ℕ), 0 < k → k < n → ∀ (r : ℕ) (h : r+k ≤ n), Good G F k (p.subpath k r h)

def admFibre (F : ℕ → ℕ) (n : ℕ) (x y : V) : Finset (Path G n) :=
  univ.filter (fun p => p.first = x ∧ p.last = y ∧ Admissible G F n p)

def goodFibre (F : ℕ → ℕ) (n : ℕ) (x y : V) : Finset (Path G n) :=
  univ.filter (fun p => p.first = x ∧ p.last = y ∧ Good G F n p)

def Bad (F : ℕ → ℕ) (n : ℕ) (p : Path G n) : Prop :=
  Admissible G F n p ∧ ¬ Good G F n p

@[simp] theorem mem_admFibre (F : ℕ → ℕ) (n : ℕ) (x y : V) (p : Path G n) :
    p ∈ admFibre G F n x y ↔ p.first = x ∧ p.last = y ∧ Admissible G F n p := by
  simp [admFibre]

@[simp] theorem mem_goodFibre (F : ℕ → ℕ) (n : ℕ) (x y : V) (p : Path G n) :
    p ∈ goodFibre G F n x y ↔ p.first = x ∧ p.last = y ∧ Good G F n p := by
  simp [goodFibre]

theorem good_iff (F : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) (p : Path G n) :
    Good G F n p ↔ Admissible G F n p ∧ (admFibre G F n p.first p.last).card ≤ F n := by
  rcases n with _ | _ | n
  · omega
  · omega
  · rw [Good]
    rfl

theorem good_admissible (F : ℕ → ℕ) {n : ℕ} {p : Path G n}
    (h : Good G F n p) : Admissible G F n p := by
  rcases n with _ | _ | n
  · intro k hk hkn
    omega
  · intro k hk hkn
    omega
  · exact ((good_iff G F (by omega) p).mp h).1

theorem bad_iff (F : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) (p : Path G n) :
    Bad G F n p ↔ Admissible G F n p ∧ F n < (admFibre G F n p.first p.last).card := by
  simp only [Bad,good_iff G F hn p,not_and,not_le]
  tauto

/-- The COMPLETE initial admissible fibre is bad whenever one of its members is. -/
theorem bad_of_same_endpoints (F : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) {p q : Path G n}
    (hp : Bad G F n p) (hq : Admissible G F n q)
    (h0 : q.first = p.first) (h1 : q.last = p.last) : Bad G F n q := by
  apply (bad_iff G F hn q).mpr
  refine ⟨hq,?_⟩
  rw [h0,h1]
  exact ((bad_iff G F hn p).mp hp).2

/-- Every nongood positive path contains an admissible bad segment, possibly itself. -/
theorem nongood_has_bad (F : ℕ → ℕ) (n : ℕ) (p : Path G n) (h : ¬ Good G F n p) :
    ∃ k r, 2 ≤ k ∧ k ≤ n ∧ ∃ hr : r+k ≤ n, Bad G F k (p.subpath k r hr) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 2 ≤ n := by
      by_contra hn
      interval_cases n <;> simp [Good] at h
    by_cases ha : Admissible G F n p
    · exact ⟨n,0,hn,le_rfl,by omega,by simpa only [Path.subpath_self,Bad] using And.intro ha h⟩
    · unfold Admissible at ha
      push Not at ha
      obtain ⟨k,hk,hkn,r,hr,hbad⟩ := ha
      obtain ⟨j,s,hj,hjk,hs,hb⟩ := ih k hkn (p.subpath k r hr) hbad
      refine ⟨j,r+s,hj,by omega,by omega,?_⟩
      simpa only [Path.subpath_comp] using hb

/-- The shortest nongood proper segment is bad; no cyclic recursive assertion. -/
theorem nonadmissible_has_bad (F : ℕ → ℕ) {n : ℕ} (p : Path G n)
    (h : ¬Admissible G F n p) :
    ∃ k r, 2 ≤ k ∧ k < n ∧ ∃ hr : r+k ≤ n, Bad G F k (p.subpath k r hr) := by
  unfold Admissible at h
  push Not at h
  obtain ⟨k,hk,hkn,r,hr,hbad⟩ := h
  obtain ⟨j,s,hj,hjk,hs,hb⟩ := nongood_has_bad G F k (p.subpath k r hr) hbad
  exact ⟨j,r+s,hj,by omega,by omega,by simpa only [Path.subpath_comp] using hb⟩

/-- A good endpoint fibre has its promised size, including the length-one base. -/
theorem goodFibre_card_le (F : ℕ → ℕ) (hF : 1 ≤ F 1) (n : ℕ) (hn : 0 < n) (x y : V) :
    (goodFibre G F n x y).card ≤ F n := by
  by_cases h1 : n = 1
  · subst n
    apply (show (goodFibre G F 1 x y).card ≤ 1 from ?_).trans hF
    apply card_le_one.mpr
    intro p hp q hq
    have hp' := (mem_goodFibre G _ _ _ _ _).mp hp
    have hq' := (mem_goodFibre G _ _ _ _ _).mp hq
    apply Copy.ext
    intro i
    fin_cases i
    · exact hp'.1.trans hq'.1.symm
    · exact hp'.2.1.trans hq'.2.1.symm
  · by_cases he : (goodFibre G F n x y).Nonempty
    · obtain ⟨p,hp⟩ := he
      have hp' := (mem_goodFibre G _ _ _ _ _).mp hp
      have hb := ((good_iff G F (by omega) p).mp hp'.2.2).2
      rw [hp'.1,hp'.2.1] at hb
      apply (card_le_card ?_).trans hb
      intro q hq
      obtain ⟨hq0,hq1,hqg⟩ := (mem_goodFibre G _ _ _ _ _).mp hq
      exact (mem_admFibre G _ _ _ _ _).mpr ⟨hq0,hq1,good_admissible G F hqg⟩
    · simp only [not_nonempty_iff_eq_empty.mp he,card_empty]
      exact Nat.zero_le _

/-- Fixing ANY physical internal role splits an admissible path into two
independently bounded good fibres. This is an injection, not independence. -/
theorem fixed_role_bound (F : ℕ → ℕ) (hF : 1 ≤ F 1) (hmono : Monotone F)
    (a : ℕ) (C : Finset (Path G (a+1))) (x y : V)
    (hc : ∀ p ∈ C, p.first = x ∧ p.last = y ∧ Admissible G F (a+1) p)
    (i : Fin a) (v : V) :
    (C.filter (fun p => p (Path.inner a i) = v)).card ≤ (F a)^2 := by
  let k := i.val+1
  have hk0 : 0 < k := by dsimp [k]; omega
  have hkn : k < a+1 := by dsimp [k]; have := i.isLt; omega
  let A := goodFibre G F k x v
  let B := goodFibre G F (a+1-k) v y
  let D := C.filter (fun p => p (Path.inner a i) = v)
  let f (p : Path G (a+1)) := (p.subpath k 0 (by omega),p.subpath (a+1-k) k (by omega))
  have hm : Set.MapsTo f (D : Set _) ((A.product B) : Set _) := by
    intro p hp
    obtain ⟨hpC,hpv⟩ := mem_filter.mp hp
    obtain ⟨hp0,hp1,hpa⟩ := hc p hpC
    apply mem_product.mpr
    dsimp only [f]
    constructor
    · apply (mem_goodFibre G _ _ _ _ _).mpr
      refine ⟨?_,?_,hpa k hk0 hkn 0 (by omega)⟩
      · simpa only [Path.subpath_first,Nat.zero_add,Path.first,Fin.mk_zero] using hp0
      · simpa only [Path.subpath_last,Nat.zero_add,Path.inner,k] using hpv
    · apply (mem_goodFibre G _ _ _ _ _).mpr
      refine ⟨?_,?_,hpa (a+1-k) (by omega) (by omega) k (by omega)⟩
      · simpa only [Path.subpath_first,Path.inner,k] using hpv
      · have he : k+(a+1-k) = a+1 := by omega
        simpa only [Path.last,Path.subpath_apply,Fin.val_last,he,Fin.last] using hp1
  have hi : Set.InjOn f (D : Set _) := (Path.split_injective k (by omega)).injOn
  calc
    D.card ≤ (A ×ˢ B).card := card_le_card_of_injOn f hm hi
    _ = A.card*B.card := card_product A B
    _ ≤ F k * F (a+1-k) := Nat.mul_le_mul
      (goodFibre_card_le G F hF k hk0 x v) (goodFibre_card_le G F hF _ (by omega) v y)
    _ ≤ F a * F a := Nat.mul_le_mul (hmono (by omega)) (hmono (by omega))
    _ = (F a)^2 := by ring

/-- A packing in ANY selected path family gives the actual endpoint-rooted paths. -/
theorem familyPacking_hasPaths (a t : ℕ) (C : Finset (Path G (a+1))) (x y : V)
    (hc : ∀ p ∈ C, p.first = x ∧ p.last = y)
    (hp : HasPacking (fun p : C => Set.range (fun i : Fin a => p.val (Path.inner a i))) t) :
    HasPaths G (a+1) t x y := by
  obtain ⟨p,hp⟩ := hp
  refine ⟨fun i => (p i).val,fun i => hc _ (p i).property,?_⟩
  intro i j hij
  rw [Path.interior_eq_image,Path.interior_eq_image]
  rw [← Finset.disjoint_coe]
  simpa only [coe_image,coe_univ,Set.image_univ] using hp hij

/-- Physical maximal-packing cover; the square pays unequal-role collisions. -/
theorem fibre_bound_of_free (F : ℕ → ℕ) (hF : 1 ≤ F 1) (hmono : Monotone F)
    (a t : ℕ) (C : Finset (Path G (a+1))) (x y : V)
    (hc : ∀ p ∈ C, p.first = x ∧ p.last = y ∧ Admissible G F (a+1) p)
    (hno : ¬HasPaths G (a+1) t x y) :
    C.card ≤ a^2*(t-1)*(F a)^2 := by
  have hn : ¬HasPacking (fun p : C => Set.range (fun i : Fin a => p.val (Path.inner a i))) t :=
    fun hp => hno (familyPacking_hasPaths G a t C x y (fun p hp => ⟨(hc p hp).1,(hc p hp).2.1⟩) hp)
  simpa only [Fintype.card_fin] using card_le_of_no_array_packing C
    (fun p (i : Fin a) => p (Path.inner a i)) hn (fixed_role_bound G F hF hmono a C x y hc)

end Erdos571.OrientedTheta
