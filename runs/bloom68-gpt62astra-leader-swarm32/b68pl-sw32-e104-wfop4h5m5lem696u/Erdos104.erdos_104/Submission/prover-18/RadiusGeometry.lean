import Submission.DoubleHit
import Submission.RadiusPair

/-! # Double hits on a source circle of arbitrary radius

With the source center as the complex origin, a unit circle through two distinct source
sites `a,b` and an off-source site `p` can be reconstructed from `(a,p,b)`. These sites
satisfy `RadiusPair.F R p (star p) a b = 0`, where `R` is the squared source radius.

The center at the origin costs at most one circle (it can matter when the radius is one).
Centers at distance one from the origin cost at most two per source site. All other
counted circles have an admissible triple. -/

open Finset EuclideanGeometry
open scoped BigOperators ComplexConjugate EuclideanGeometry

noncomputable section
namespace Erdos104.RadiusGeometry

open DoubleHit (coord norm_coord_sub norm_coord coord_injective pointCoords mem_pointCoords
  card_pointCoords doubleHitCircles contacts mem_contacts filter_pair_le_two)

/-- Sites of `X` on the source circle of radius `r`. -/
def sourcePart (r : ℝ) (X : Finset ℂ) : Finset ℂ := X.filter (‖·‖ = r)

/-- Admissible third sites: nonzero and off the source circle. -/
def offPart (r : ℝ) (X : Finset ℂ) : Finset ℂ := X.filter fun p => p ≠ 0 ∧ ‖p‖ ≠ r

/-- The numerical incidence relation, in `(a,p,b)` order. The finset does not exclude `a=b`. -/
def triples (R : ℂ) (A B : Finset ℂ) : Finset (ℂ × ℂ × ℂ) :=
  (A ×ˢ B ×ˢ A).filter fun w => RadiusPair.F R w.2.1 (star w.2.1) w.1 w.2.2 = 0

@[simp] theorem mem_sourcePart {r : ℝ} {X : Finset ℂ} {a : ℂ} :
    a ∈ sourcePart r X ↔ a ∈ X ∧ ‖a‖ = r := mem_filter

@[simp] theorem mem_offPart {r : ℝ} {X : Finset ℂ} {p : ℂ} :
    p ∈ offPart r X ↔ p ∈ X ∧ p ≠ 0 ∧ ‖p‖ ≠ r := mem_filter

@[simp] theorem mem_triples {R a p b : ℂ} {A B : Finset ℂ} :
    (a,p,b) ∈ triples R A B ↔ a ∈ A ∧ p ∈ B ∧ b ∈ A ∧ RadiusPair.F R p (star p) a b = 0 := by
  simp only [triples, mem_filter, mem_product]; tauto

/-- The two coordinate finsets are canonical, so they can be used pointwise in a sequence. -/
abbrev sourceSites (P : Finset ℝ²) (u : Sphere ℝ²) := sourcePart u.radius (pointCoords u.center P)

/-- Nonzero off-source coordinates of `P`, in coordinates centered at `u.center`. -/
abbrev offSites (P : Finset ℝ²) (u : Sphere ℝ²) := offPart u.radius (pointCoords u.center P)

theorem sourceSites_card_le (P : Finset ℝ²) (u : Sphere ℝ²) : (sourceSites P u).card ≤ P.card :=
  (card_filter_le ..).trans (card_pointCoords u.center P).le

theorem offSites_card_le (P : Finset ℝ²) (u : Sphere ℝ²) : (offSites P u).card ≤ P.card :=
  (card_filter_le ..).trans (card_pointCoords u.center P).le

/- Eliminating and reconstructing the unit center -/

private def J {K : Type*} [CommRing K] (R p P a b : K) := R*(a+b-p) - P*a*b

private theorem center_parameters {K : Type*} [Field K] {R a A b B p P q Q : K}
    (hR : R ≠ 0) (ha : a*A = R) (hb : b*B = R) (hab : a ≠ b)
    (h1 : (q-a)*(Q-A) = 1) (h2 : (q-b)*(Q-B) = 1) (h3 : (q-p)*(Q-P) = 1) :
    ∃ k : K, q = a*b*k ∧ k*J R p P a b = R-p*P ∧ R*a*b*k^2-R*(a+b)*k+(R-1) = 0 := by
  have hr {x X : K} (hx : x*X = R) (hc : (q-x)*(Q-X) = 1) :
      x*q*Q-x^2*Q-R*q+(R-1)*x = 0 := by
    linear_combination x*hc + (q-x)*hx
  have ea := hr ha h1
  have eb := hr hb h2
  have eq : (a-b)*(a*b*Q-R*q) = 0 := by linear_combination a*eb - b*ea
  have eq' := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hab))
  let k := Q/R
  have hQ : Q = R*k := by dsimp [k]; field_simp
  have hq : q = a*b*k := by dsimp [k]; field_simp; linear_combination -eq'
  have ha0 : a ≠ 0 := by intro e; exact hR (by simpa [e] using ha.symm)
  rw [hQ, hq] at ea h3
  have ee : R*a*b*k^2-R*(a+b)*k+(R-1) = 0 := by
    exact (mul_eq_zero.mp (show a*(R*a*b*k^2-R*(a+b)*k+(R-1)) = 0 by
      linear_combination ea)).resolve_left ha0
  refine ⟨k,hq,?_,ee⟩
  unfold J
  linear_combination h3-ee

private def reconstruct (R p P a b : ℂ) : ℂ := a*b*((R-p*P)/J R p P a b)

private lemma cc (x : ℂ) : x*conj x = (‖x‖ : ℂ)^2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Positive `r` and an off-source norm make the off-source algebraic factor nonzero. -/
theorem off_factor {r : ℝ} (hr : 0 < r) {p : ℂ} (hp : ‖p‖ ≠ r) :
    (r : ℂ)^2 - p * star p ≠ 0 := by
  intro h
  have hh := sub_eq_zero.mp h
  change (r : ℂ)^2 = p*conj p at hh
  rw [cc] at hh
  have hsq : r^2 = ‖p‖^2 := by exact_mod_cast hh
  apply hp
  have e := le_antisymm (sq_le_sq.mp hsq.ge) (sq_le_sq.mp hsq.le)
  simpa [abs_of_nonneg (norm_nonneg p), abs_of_pos hr] using e

private theorem poly_zero {R a b p q : ℂ} (hR : R ≠ 0) (ha : a*conj a = R) (hb : b*conj b = R)
    (hp : R-p*conj p ≠ 0) (hab : a ≠ b) (h1 : ‖q-a‖ = 1) (h2 : ‖q-b‖ = 1) (h3 : ‖q-p‖ = 1) :
    RadiusPair.F R p (conj p) a b = 0 ∧ reconstruct R p (conj p) a b = q := by
  have hu {w : ℂ} (hw : ‖q-w‖ = 1) : (q-w)*(conj q-conj w) = 1 := by
    simpa [map_sub, hw] using cc (q-w)
  obtain ⟨k,hq,he,ee⟩ := center_parameters hR ha hb hab (hu h1) (hu h2) (hu h3)
  have hn : J R p (conj p) a b ≠ 0 := by intro h; exact hp (by simp [← he,h])
  constructor
  · rw [RadiusPair.F_alt]
    change R*a*b*(R-p*conj p)^2 - R*(a+b)*(R-p*conj p)*J R p (conj p) a b +
      (R-1)*(J R p (conj p) a b)^2 = 0
    rw [← he]
    linear_combination (J R p (conj p) a b)^2 * ee
  · simp [reconstruct, ← he, hn, hq]

/- Counting centers -/

/-- Complex-coordinate bound. Assign center zero to the singleton exception, a unit-norm
center to a common unit-neighbor fiber, and every other center to a reconstructed triple. -/
theorem centers_bound {Q X : Finset ℂ} {r : ℝ} (hr : 0 < r) (h : ∀ q ∈ Q,
    2 ≤ (contacts (sourcePart r X) q).card ∧ 3 ≤ (contacts X q).card) :
    Q.card ≤ (triples ((r : ℂ)^2) (sourcePart r X) (offPart r X)).card +
      2 * (sourcePart r X).card + 1 := by
  classical
  let A := sourcePart r X
  let R := (r : ℂ)^2
  let E := triples R A (offPart r X)
  let f (w : ℂ × ℂ × ℂ) := reconstruct R w.2.1 (star w.2.1) w.1 w.2.2
  let G := E.image f
  let bad (a : ℂ) := Q.filter fun q => ‖q‖ = 1 ∧ ‖q-a‖ = 1
  let U := A.biUnion bad
  have hU : U.card ≤ 2 * A.card := calc
    _ ≤ ∑ a ∈ A, (bad a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ A, 2 := by
      apply sum_le_sum
      intro a ha
      apply filter_pair_le_two
      have har := (mem_sourcePart.mp ha).2
      exact fun e => hr.ne' (by simpa [e] using har.symm)
    _ = _ := by simp [mul_comm]
  have hs : Q ⊆ insert 0 (G ∪ U) := by
    intro q hq
    by_cases hq0 : q = 0
    · simp [hq0]
    apply mem_insert_of_mem
    obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp (h q hq).1
    obtain ⟨haA,hqa⟩ := mem_contacts.mp ha
    obtain ⟨hbA,hqb⟩ := mem_contacts.mp hb
    by_cases hqu : ‖q‖ = 1
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,haA,mem_filter.mpr ⟨hq,hqu,hqa⟩⟩)
    apply mem_union_left
    have har := (mem_sourcePart.mp haA).2
    have hbr := (mem_sourcePart.mp hbA).2
    obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b}) (t := contacts X q)
      (by rw [card_pair hab]; exact (h q hq).2)
    obtain ⟨hpX,hqp⟩ := mem_contacts.mp hp
    simp only [mem_insert, mem_singleton, not_or] at hp'
    have hp0 : p ≠ 0 := by intro he; exact hqu (by simpa [he] using hqp)
    have hpr : ‖p‖ ≠ r := by
      intro he
      have hdist (z : ℂ) : dist q z = ‖q-z‖ := dist_eq_norm ..
      have ee := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
        (c₁ := (0 : ℂ)) (c₂ := q) (r₁ := r) (r₂ := (1 : ℝ)) (Ne.symm hq0) hab
        (by simpa using har) (by simpa using hbr) (by simpa using he)
        (by simpa [dist_comm a q, hdist] using hqa) (by simpa [dist_comm b q, hdist] using hqb)
        (by simpa [dist_comm p q, hdist] using hqp)
      exact ee.elim hp'.1 hp'.2
    have hR : R ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hr.ne')
    have haR : a*conj a = R := by simpa [R, har] using cc a
    have hbR : b*conj b = R := by simpa [R, hbr] using cc b
    obtain ⟨hF,hrec⟩ := poly_zero hR haR hbR (off_factor hr hpr) hab hqa hqb hqp
    exact mem_image.mpr ⟨(a,p,b),mem_triples.mpr
      ⟨haA,mem_offPart.mpr ⟨hpX,hp0,hpr⟩,hbA,hF⟩,hrec⟩
  calc
    Q.card ≤ (insert 0 (G ∪ U)).card := card_le_card hs
    _ ≤ (G ∪ U).card + 1 := card_insert_le ..
    _ ≤ (G.card + U.card) + 1 := Nat.add_le_add_right (card_union_le ..) _
    _ ≤ (E.card + 2*A.card) + 1 := Nat.add_le_add_right (Nat.add_le_add card_image_le hU) _

/- Transfer to actual circles in the plane -/

/-- A nonpositive-radius source cannot supply two distinct sites. -/
theorem doubleHit_empty_of_nonpos (P : Finset ℝ²) {u : Sphere ℝ²} (hu : u.radius ≤ 0) :
    doubleHitCircles P u = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have sub : {p ∈ (P : Set ℝ²) | p ∈ s ∧ p ∈ u} ⊆ ({u.center} : Set ℝ²) := by
    intro p hp
    exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp
      (le_antisymm ((mem_sphere.mp hp.2.2).le.trans hu) dist_nonneg))
  have h2 := hs.2.2
  have h1 := Set.ncard_le_ncard sub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at h1
  omega

private theorem card_filtered (P : Finset ℝ²) (f : ℝ² → Prop) [DecidablePred f] :
    {p ∈ (P : Set ℝ²) | f p}.ncard = (P.filter f).card := by
  rw [← Set.ncard_coe_finset]; simp

/-- Bound for an arbitrary finite subfamily. -/
theorem doubleHit_finset_bound {P : Finset ℝ²} {u : Sphere ℝ²} {C : Finset (Sphere ℝ²)}
    (hC : ↑C ⊆ doubleHitCircles P u) :
    C.card ≤ (triples ((u.radius : ℂ)^2) (sourceSites P u) (offSites P u)).card +
      2 * (sourceSites P u).card + 1 := by
  classical
  by_cases hu : 0 < u.radius
  · let f := coord u.center
    let Q := C.image (fun s => f s.center)
    have hQ : Q.card = C.card := by
      apply card_image_iff.mpr
      intro s hs t ht he
      exact Sphere.ext (coord_injective u.center he) ((hC hs).1.trans (hC ht).1.symm)
    rw [← hQ]
    apply centers_bound hu
    intro q hq
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
    obtain ⟨hsr,h3,h2⟩ := hC hs
    rw [card_filtered] at h3 h2
    have hit {p : ℝ²} (hp : p ∈ s) : ‖f s.center-f p‖ = 1 :=
      (norm_coord_sub _ _ _).trans ((mem_sphere'.mp hp).trans hsr)
    constructor
    · apply h2.trans
      apply card_le_card_of_injOn f _ (coord_injective u.center).injOn
      intro p hp
      obtain ⟨hpP,hps,hpu⟩ := mem_filter.mp hp
      exact mem_contacts.mpr ⟨mem_sourcePart.mpr ⟨mem_pointCoords hpP,
        (norm_coord _ _).trans (mem_sphere.mp hpu)⟩,hit hps⟩
    · apply h3.trans
      apply card_le_card_of_injOn f _ (coord_injective u.center).injOn
      intro p hp
      obtain ⟨hpP,hps⟩ := mem_filter.mp hp
      exact mem_contacts.mpr ⟨mem_pointCoords hpP,hit hps⟩
  · rw [doubleHit_empty_of_nonpos P (le_of_not_gt hu)] at hC
    have h : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs => hC hs
    simp [h]

/-- All the counted circles form a finite set (including at degenerate radii). -/
theorem doubleHit_finite (P : Finset ℝ²) (u : Sphere ℝ²) : (doubleHitCircles P u).Finite := by
  classical
  let b := (triples ((u.radius : ℂ)^2) (sourceSites P u) (offSites P u)).card +
    2 * (sourceSites P u).card + 1
  by_contra h
  obtain ⟨C,hC,hk⟩ := Set.Infinite.exists_subset_card_eq h (b+1)
  have hc : C.card ≤ b := doubleHit_finset_bound hC
  omega

/-- Main geometric inequality for an arbitrary source sphere, including source radius one. -/
theorem doubleHit_bound (P : Finset ℝ²) (u : Sphere ℝ²) :
    (doubleHitCircles P u).ncard ≤
      (triples ((u.radius : ℂ)^2) (sourceSites P u) (offSites P u)).card +
        2 * (sourceSites P u).card + 1 := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (doubleHit_finite P u)]
  exact doubleHit_finset_bound (by simp)

/-- Sequence interface for a numerical incidence estimate: the two coordinate families have
cardinality at most `n`, and the discarded part of the count is bounded by `2*n+1`. -/
theorem doubleHit_sequence_bound (P : ℕ → Finset ℝ²) (u : ℕ → Sphere ℝ²)
    (hP : ∀ n, (P n).card ≤ n) :
    let A := fun n => sourceSites (P n) (u n)
    let B := fun n => offSites (P n) (u n)
    (∀ n, (A n).card ≤ n) ∧ (∀ n, (B n).card ≤ n) ∧
    (∀ n a, a ∈ A n → ‖a‖ = (u n).radius) ∧
    (∀ n p, p ∈ B n → p ≠ 0 ∧ ‖p‖ ≠ (u n).radius) ∧
    ∀ n, (doubleHitCircles (P n) (u n)).ncard ≤
      (triples (((u n).radius : ℂ)^2) (A n) (B n)).card + 2*n + 1 := by
  have hA n := (sourceSites_card_le (P n) (u n)).trans (hP n)
  refine ⟨hA,fun n => (offSites_card_le (P n) (u n)).trans (hP n),
    fun _ _ ha => (mem_sourcePart.mp ha).2,fun _ _ hp => (mem_offPart.mp hp).2,?_⟩
  intro n
  exact (doubleHit_bound (P n) (u n)).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hA n)) _) _)

/-- Ready-to-use witnesses for a numerical incidence theorem requiring *positive* radii at
all indices. At every nonpositive source radius the count on the left is zero, so those
indices may use a unit source sphere with the same center. -/
theorem exists_pos_sequence (P : ℕ → Finset ℝ²) (u : ℕ → Sphere ℝ²) (hP : ∀ n, (P n).card ≤ n) :
    ∃ (r : ℕ → ℝ) (A B : ℕ → Finset ℂ), (∀ n, 0 < r n) ∧
      (∀ n, (A n).card ≤ n) ∧ (∀ n, (B n).card ≤ n) ∧
      (∀ n a, a ∈ A n → ‖a‖ = r n) ∧ (∀ n p, p ∈ B n → p ≠ 0 ∧ ‖p‖ ≠ r n) ∧
      ∀ n, (doubleHitCircles (P n) (u n)).ncard ≤
        (triples ((r n : ℂ)^2) (A n) (B n)).card + 2*n + 1 := by
  let v (n : ℕ) : Sphere ℝ² := if 0 < (u n).radius then u n else ⟨(u n).center,1⟩
  have hr n : 0 < (v n).radius := by
    by_cases h : 0 < (u n).radius <;> simp [v, h]
  obtain ⟨hA,hB,hOn,hOff,hCount⟩ := doubleHit_sequence_bound P v hP
  refine ⟨fun n => (v n).radius,_,_,hr,hA,hB,hOn,hOff,?_⟩
  intro n
  by_cases h : 0 < (u n).radius
  · simpa only [v, if_pos h] using hCount n
  · rw [doubleHit_empty_of_nonpos _ (le_of_not_gt h), Set.ncard_empty]
    exact Nat.zero_le _

end Erdos104.RadiusGeometry
