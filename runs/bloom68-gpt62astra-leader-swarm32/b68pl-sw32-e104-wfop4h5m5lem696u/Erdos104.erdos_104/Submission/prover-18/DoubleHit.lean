import FormalConjecturesUtil

/-! # Geometry bridge for two hits on one fixed unit circle

With the reference center as complex origin, the non-reference unit circle containing two
distinct unit vectors `x,s` has center `x+s`. Rich circles of this kind are thus controlled
by incidences `‖x+s-p‖=1` with a third point outside the reference circle. -/

open Finset EuclideanGeometry
open scoped BigOperators ComplexConjugate EuclideanGeometry

noncomputable section
namespace Erdos104.DoubleHit

/-- Isometric coordinates, with `o` as the origin. -/
def coord (o x : ℝ²) : ℂ := Complex.orthonormalBasisOneI.repr.symm (x-o)

@[simp] theorem coord_self (o : ℝ²) : coord o o = 0 := by simp [coord]

theorem norm_coord_sub (o x y : ℝ²) : ‖coord o x - coord o y‖ = dist x y := by
  change ‖Complex.orthonormalBasisOneI.repr.symm (x-o) -
    Complex.orthonormalBasisOneI.repr.symm (y-o)‖ = _
  rw [← dist_eq_norm, LinearIsometryEquiv.dist_map, dist_sub_right]

@[simp] theorem norm_coord (o x : ℝ²) : ‖coord o x‖ = dist x o := by
  simpa using norm_coord_sub o x o

theorem coord_injective (o : ℝ²) : Function.Injective (coord o) := by
  intro x y h
  have hd := norm_coord_sub o x y
  rw [h, sub_self, norm_zero] at hd
  exact dist_eq_zero.mp hd.symm

private theorem unit_eq {x : ℂ} (h : ‖x‖ = 1) : x * conj x = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- The other common unit center of `x,s` is their sum. -/
theorem center_eq_add {x s q : ℂ} (hx : ‖x‖=1) (hs : ‖s‖=1) (hxs : x≠s) (hq : q≠0)
    (hqx : ‖q-x‖=1) (hqs : ‖q-s‖=1) : q = x+s := by
  have aux {a : ℂ} (ha : ‖a‖=1) (hqa : ‖q-a‖=1) :
      a*q*conj q-a^2*conj q-q=0 := by
    have e := unit_eq hqa
    rw [map_sub] at e
    linear_combination a*e + (q-a)*(unit_eq ha)
  have h : (x-s)*conj q*(q-(x+s))=0 := by linear_combination aux hx hqx - aux hs hqs
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hxs) (by simpa using hq)))

/-- Polynomial equation over `ℂ` associated to an incidence on the unit circle. -/
theorem eliminant_zero {p x s : ℂ} (hx : ‖x‖ = 1) (hs : ‖s‖ = 1)
    (h : ‖x+s-p‖=1) : (x+s-p)*(x+s-conj p*x*s)-x*s=0 := by
  have e := unit_eq h
  rw [map_sub, map_add] at e
  linear_combination x*s*e - (s*(x+s-p))*(unit_eq hx) - (x*(x+s-p))*(unit_eq hs)

/-- Site coordinates lying on the reference circle. -/
def unitPart (X : Finset ℂ) : Finset ℂ := by classical exact X.filter (‖·‖ = 1)

/-- Admissible third points: nonzero and not on the reference circle. -/
def thirdPart (X : Finset ℂ) : Finset ℂ := by classical exact X.filter (fun p => p ≠ 0 ∧ ‖p‖ ≠ 1)

/-- Ordered pairs of distinct unit coordinates and a third coordinate satisfying the
unit distance equation (when `A` and `B` are `unitPart X` and `thirdPart X`). -/
def triples (A B : Finset ℂ) : Finset (ℂ × ℂ × ℂ) := by
  classical
  exact (A ×ˢ (A ×ˢ B)).filter fun t => t.1 ≠ t.2.1 ∧ ‖t.1 + t.2.1 - t.2.2‖ = 1

/-- Sites of `X` at distance one from a given center. -/
def contacts (X : Finset ℂ) (q : ℂ) : Finset ℂ := by classical exact X.filter (fun z => ‖q-z‖=1)

@[simp] theorem mem_unitPart {X : Finset ℂ} {x : ℂ} : x ∈ unitPart X ↔ x ∈ X ∧ ‖x‖=1 := mem_filter
@[simp] theorem mem_thirdPart {X : Finset ℂ} {x : ℂ} :
    x ∈ thirdPart X ↔ x ∈ X ∧ x ≠ 0 ∧ ‖x‖ ≠ 1 := mem_filter
@[simp] theorem mem_triples {A B : Finset ℂ} {x s p : ℂ} : (x,s,p) ∈ triples A B ↔
    x ∈ A ∧ s ∈ A ∧ p ∈ B ∧ x ≠ s ∧ ‖x+s-p‖=1 := by
  simp only [triples, mem_filter, mem_product]; tauto
@[simp] theorem mem_contacts {X : Finset ℂ} {q x : ℂ} :
    x ∈ contacts X q ↔ x ∈ X ∧ ‖q-x‖=1 := mem_filter

/-- A nonzero point and the origin have at most two common unit neighbors. -/
theorem filter_pair_le_two (Q : Finset ℂ) {x : ℂ} (hx : x≠0) :
    (Q.filter fun q => ‖q‖=1 ∧ ‖q-x‖=1).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  have H {v : ℂ} (hv : v ∈ Q.filter fun q => ‖q‖=1 ∧ ‖q-x‖=1) :
      dist v 0=1 ∧ dist v x=1 := by simpa [dist_eq_norm] using (mem_filter.mp hv).2
  have he := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
    hx.symm hab (H ha).1 (H hb).1 (H hc).1 (H ha).2 (H hb).2 (H hc).2
  exact he.elim (fun e => hac e.symm) (fun e => hbc e.symm)

/-- For fixed non-unit `p` and unit `x`, at most two unit sites `s` have `‖x+s-p‖=1`.
This is the bounded row-degree input to the Cauchy--Schwarz reduction. -/
theorem row_le_two (X : Finset ℂ) {x p : ℂ} (hx : ‖x‖=1) (hp : ‖p‖≠1) :
    ((unitPart X).filter fun s => ‖x+s-p‖=1).card ≤ 2 := by
  classical
  apply le_trans (card_le_card (t := X.filter fun s => ‖s‖=1 ∧ ‖s-(p-x)‖=1) ?_)
    (filter_pair_le_two X (sub_ne_zero.mpr (fun h => hp (h ▸ hx))))
  intro s hs
  obtain ⟨hs',he⟩ := mem_filter.mp hs
  obtain ⟨hin,hsu⟩ := mem_unitPart.mp hs'
  exact mem_filter.mpr ⟨hin,hsu,by rwa [show s-(p-x)=x+s-p by ring]⟩

/-- Complex-coordinate version of the double-hit estimate. There are at most
`2 * (unitPart X).card` non-reference circles through the origin to discard. -/
theorem centers_bound {Q X : Finset ℂ} (h : ∀ q ∈ Q,
    2 ≤ (contacts (unitPart X) q).card ∧ 3 ≤ (contacts X q).card) :
    Q.card ≤ (triples (unitPart X) (thirdPart X)).card + 2 * (unitPart X).card + 1 := by
  classical
  let A := unitPart X
  let E := triples A (thirdPart X)
  let bad (x : ℂ) := Q.filter fun q => ‖q‖=1 ∧ ‖q-x‖=1
  let B := A.biUnion bad
  let G := E.image (fun t => t.1 + t.2.1)
  have hB : B.card ≤ 2 * A.card := calc
    _ ≤ ∑ x ∈ A, (bad x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ A, 2 := by
      apply sum_le_sum
      intro x hx
      apply filter_pair_le_two
      have hxu := (mem_unitPart.mp hx).2
      exact fun e => by simp [e] at hxu
    _ = _ := by simp [mul_comm]
  have hG : G.card ≤ E.card := card_image_le
  have hs : Q ⊆ insert 0 (G ∪ B) := by
    intro q hq
    by_cases hq0 : q = 0
    · simp [hq0]
    apply mem_insert_of_mem
    obtain ⟨x,s,hx,hs,hxs⟩ := one_lt_card_iff.mp (h q hq).1
    obtain ⟨hxA,hqx⟩ := mem_contacts.mp hx
    obtain ⟨hsA,hqs⟩ := mem_contacts.mp hs
    by_cases hqu : ‖q‖ = 1
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hxA,mem_filter.mpr ⟨hq,hqu,hqx⟩⟩)
    apply mem_union_left
    have hxu := (mem_unitPart.mp hxA).2
    have hsu := (mem_unitPart.mp hsA).2
    have eq := center_eq_add hxu hsu hxs hq0 hqx hqs
    have hc : ({x,s} : Finset ℂ).card < (contacts X q).card := by
      rw [card_pair hxs]; exact (h q hq).2
    obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card hc
    obtain ⟨hpX,hqp⟩ := mem_contacts.mp hp
    simp only [mem_insert, mem_singleton, not_or] at hp'
    have hp0 : p ≠ 0 := by intro hp; exact hqu (by simpa [hp] using hqp)
    have hpu : ‖p‖≠1 := by
      intro hpu
      have e := center_eq_add hxu hpu (Ne.symm hp'.1) hq0 hqx hqp
      exact hp'.2 (add_left_cancel (e.symm.trans eq))
    apply mem_image.mpr
    refine ⟨(x,s,p),mem_triples.mpr ⟨hxA,hsA,mem_thirdPart.mpr ⟨hpX,hp0,hpu⟩,hxs,?_⟩,eq.symm⟩
    simpa [← eq] using hqp
  have hi := card_insert_le (0:ℂ) (G ∪ B)
  have hu := card_union_le G B
  exact (card_le_card hs).trans (hi.trans (by change (G ∪ B).card+1 ≤ E.card + 2*A.card + 1; omega))

/-- All site coordinates, relative to the reference center. -/
def pointCoords (o : ℝ²) (P : Finset ℝ²) : Finset ℂ := by classical exact P.image (coord o)

@[simp] theorem mem_pointCoords {o p : ℝ²} {P : Finset ℝ²} (hp : p ∈ P) :
    coord o p ∈ pointCoords o P := by classical exact mem_image_of_mem _ hp

@[simp] theorem card_pointCoords (o : ℝ²) (P : Finset ℝ²) : (pointCoords o P).card = P.card := by
  classical exact card_image_iff.mpr (coord_injective o).injOn

/-- The rich unit circles with at least two hits supported on a given reference sphere. -/
def doubleHitCircles (P : Finset ℝ²) (u : Sphere ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard ∧
    2 ≤ {p ∈ (P : Set ℝ²) | p ∈ s ∧ p ∈ u}.ncard}

private theorem card_filtered (P : Finset ℝ²) (f : ℝ² → Prop) [DecidablePred f] :
    {p ∈ (P : Set ℝ²) | f p}.ncard = (P.filter f).card := by
  rw [← Set.ncard_coe_finset]; simp

/-- Reduction of a finite family of actual planar circles to its admissible triples in complex
coordinates. The reference circle contributes one; all non-reference circles through its
center together contribute at most `2 * A.card`. -/
theorem doubleHit_finset_bound {P : Finset ℝ²} {u : Sphere ℝ²} (hu : u.radius=1)
    {C : Finset (Sphere ℝ²)} (hC : ↑C ⊆ doubleHitCircles P u) :
    let X := pointCoords u.center P
    C.card ≤ (triples (unitPart X) (thirdPart X)).card + 2 * (unitPart X).card + 1 := by
  classical
  let f := coord u.center
  let X := pointCoords u.center P
  let Q := C.image (fun s => f s.center)
  have hQ : Q.card = C.card := by
    apply card_image_iff.mpr
    intro s hs t ht he
    exact Sphere.ext (coord_injective u.center he) ((hC hs).1.trans (hC ht).1.symm)
  rw [← hQ]
  apply centers_bound
  intro q hq
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
  obtain ⟨hsr,h3,h2⟩ := hC hs
  rw [card_filtered] at h3 h2
  have hit {p : ℝ²} (hp : p ∈ s) : ‖f s.center-f p‖=1 :=
    (norm_coord_sub _ _ _).trans ((mem_sphere'.mp hp).trans hsr)
  constructor
  · apply h2.trans
    apply card_le_card_of_injOn f _ (coord_injective u.center).injOn
    intro p hp
    obtain ⟨hpP,hps,hpu⟩ := mem_filter.mp hp
    apply mem_contacts.mpr
    exact ⟨mem_unitPart.mpr ⟨mem_pointCoords hpP,
      (norm_coord _ _).trans ((mem_sphere.mp hpu).trans hu)⟩,hit hps⟩
  · apply h3.trans
    apply card_le_card_of_injOn f _ (coord_injective u.center).injOn
    intro p hp
    obtain ⟨hpP,hps⟩ := mem_filter.mp hp
    exact mem_contacts.mpr ⟨mem_pointCoords hpP,hit hps⟩

theorem doubleHit_finite (P : Finset ℝ²) {u : Sphere ℝ²} (hu : u.radius=1) :
    (doubleHitCircles P u).Finite := by
  classical
  let X := pointCoords u.center P
  let b := (triples (unitPart X) (thirdPart X)).card + 2 * (unitPart X).card + 1
  by_contra h
  obtain ⟨C,hC,hk⟩ := Set.Infinite.exists_subset_card_eq h (b + 1)
  have hc : C.card ≤ b := doubleHit_finset_bound hu hC
  omega

/-- Geometric counting bound for all rich unit circles with a double hit on a fixed unit circle.
Only triples `(x,s,p)` of relative complex coordinates with `‖x‖=‖s‖=1`, `x≠s`, `p≠0`,
`‖p‖≠1` and `‖x+s-p‖=1` enter the main term. -/
theorem doubleHit_bound (P : Finset ℝ²) {u : Sphere ℝ²} (hu : u.radius=1) :
    let X := pointCoords u.center P
    (doubleHitCircles P u).ncard ≤ (triples (unitPart X) (thirdPart X)).card +
      2 * (unitPart X).card + 1 := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (doubleHit_finite P hu)]
  exact doubleHit_finset_bound hu (by simp)

end Erdos104.DoubleHit
