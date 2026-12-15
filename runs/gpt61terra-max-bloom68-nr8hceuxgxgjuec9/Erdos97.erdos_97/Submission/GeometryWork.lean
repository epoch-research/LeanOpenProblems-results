import Submission.Spec
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Sphere.Ptolemy
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Erdős 97: reusable planar geometry

The central observation is stronger than the usual bound of two equidistant
centres. If `a,b,p,q` are vertices of a convex-independent set, with `p` and
`q` each equidistant from distinct `a,b`, then the midpoint of `a,b` lies
*strictly between* `p` and `q`. Thus the chords `ab` and `pq` cross at their
midpoint. This yields a one-centre bound for any supported pair of vertices.

None of the results below uses either admitted statement in `Submission.Spec`.
-/

open EuclideanGeometry
open scoped EuclideanGeometry InnerProductSpace

namespace Erdos97.GeometryWork

/-- The project's set predicate is Mathlib's indexed convex independence of
its subtype. -/
theorem convexIndep_iff_mathlib (A : Set ℝ²) :
    ConvexIndep A ↔ ConvexIndependent ℝ ((↑) : A → ℝ²) := by
  exact convexIndependent_set_iff_notMem_convexHull_sdiff.symm

/-- Every vertex of a finite convex-independent set is strictly exposed by a
continuous linear functional. In particular, all other vertices lie in one
open half-plane through that vertex. -/
theorem exists_strict_exposing_functional {A : Finset ℝ²} (hA : ConvexIndep A)
    {p : ℝ²} (hp : p ∈ A) :
    ∃ f : ℝ² →L[ℝ] ℝ, ∀ q ∈ A, q ≠ p → f q < f p := by
  classical
  have hfin : ((A : Set ℝ²) \ {p}).Finite := A.finite_toSet.subset Set.sdiff_subset
  obtain ⟨f, u, hf, hp'⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ ((A : Set ℝ²) \ {p})) (hfin.isClosed_convexHull ℝ) (hA p hp)
  refine ⟨f, ?_⟩
  intro q hq hqp
  have hmem : q ∈ (A : Set ℝ²) \ {p} := ⟨hq, by simpa using hqp⟩
  exact (hf q (subset_convexHull ℝ _ hmem)).trans hp'

/-- A convex-independent set does not contain the midpoint of two of its
distinct points. Finiteness is not needed. -/
theorem midpoint_not_mem {A : Set ℝ²} (hA : ConvexIndep A)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    midpoint ℝ a b ∉ A := by
  intro hm
  have hw := sbtw_midpoint_of_ne ℝ hab
  have hsub : ({a, b} : Set ℝ²) ⊆ A \ {midpoint ℝ a b} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨ha, by simpa using hw.left_ne⟩
    · exact ⟨hb, by simpa using hw.right_ne⟩
  apply hA _ hm
  apply convexHull_mono hsub
  rw [convexHull_pair]
  exact hw.wbtw.mem_segment

/-- A point strictly between the midpoint of `ab` and another vertex cannot
itself be a vertex, provided it differs from `a`, `b`, and the other vertex. -/
private theorem not_wbtw_midpoint_vertex {A : Set ℝ²} (hA : ConvexIndep A)
    {a b p q : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (hpa : p ≠ a) (hpb : p ≠ b) (hpq : p ≠ q) :
    ¬ Wbtw ℝ (midpoint ℝ a b) p q := by
  intro hw
  apply hA p hp
  let T : Set ℝ² := A \ {p}
  have haT : a ∈ T := ⟨ha, by simpa using hpa.symm⟩
  have hbT : b ∈ T := ⟨hb, by simpa using hpb.symm⟩
  have hqT : q ∈ T := ⟨hq, by simpa using hpq.symm⟩
  have hm : midpoint ℝ a b ∈ convexHull ℝ T :=
    (convex_convexHull ℝ T).mem_of_wbtw (wbtw_midpoint ℝ a b)
      (subset_convexHull ℝ T haT) (subset_convexHull ℝ T hbT)
  exact (convex_convexHull ℝ T).mem_of_wbtw hw hm (subset_convexHull ℝ T hqT)

/-- A point equidistant from distinct `a,b` is neither `a` nor `b`. -/
lemma equidistant_ne_targets {a b p : ℝ²} (hab : a ≠ b)
    (hp : dist p a = dist p b) : p ≠ a ∧ p ≠ b := by
  constructor
  · intro h
    subst p
    have hzero : dist a b = 0 := by simpa using hp.symm
    exact hab (dist_eq_zero.mp hzero)
  · intro h
    subst p
    have hzero : dist b a = 0 := by simpa using hp
    exact hab (dist_eq_zero.mp hzero).symm

/-- The perpendicular bisector of two distinct points of the plane is a line. -/
lemma perp_bisector_collinear {a b : ℝ²} (hab : a ≠ b) :
    Collinear ℝ (AffineSubspace.perpBisector a b : Set ℝ²) := by
  have hv : b -ᵥ a ≠ (0 : ℝ²) := fun h ↦ hab (vsub_eq_zero_iff_eq.mp h).symm
  let : Fact (Module.finrank ℝ ℝ² = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [collinear_iff_finrank_le_one, ← AffineSubspace.direction_eq_vectorSpan,
      AffineSubspace.direction_perpBisector]
  exact (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 1) hv).le

/-- **Crossing-centres lemma.** The perpendicular bisector meets the segment
joining two distinct equidistant centres at the midpoint of the target pair,
and convex independence forces the intersection to be strict on both chords. -/
theorem midpoint_strictly_between_equidistant_centres {A : Set ℝ²} (hA : ConvexIndep A)
    {a b p q : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (hab : a ≠ b) (hpq : p ≠ q)
    (hpa : dist p a = dist p b) (hqa : dist q a = dist q b) :
    Sbtw ℝ p (midpoint ℝ a b) q := by
  have hpn := equidistant_ne_targets hab hpa
  have hqn := equidistant_ne_targets hab hqa
  have hmnot : midpoint ℝ a b ∉ A := midpoint_not_mem hA ha hb hab
  have hpne : midpoint ℝ a b ≠ p := fun h ↦ hmnot (h ▸ hp)
  have hqne : midpoint ℝ a b ≠ q := fun h ↦ hmnot (h ▸ hq)
  have hcol : Collinear ℝ ({p, midpoint ℝ a b, q} : Set ℝ²) := by
    apply (perp_bisector_collinear hab).subset
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hpa
    · exact AffineSubspace.midpoint_mem_perpBisector a b
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hqa
  have hbtw : Wbtw ℝ p (midpoint ℝ a b) q := by
    rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact h
    · exact (not_wbtw_midpoint_vertex hA ha hb hq hp hqn.1 hqn.2 hpq.symm h).elim
    · exact (not_wbtw_midpoint_vertex hA ha hb hp hq hpn.1 hpn.2 hpq h.symm).elim
  exact ⟨hbtw, hpne, hqne⟩

/-- Two distinct equidistant centres cannot lie in the same strict half-plane
whose boundary passes through the targets. No finiteness hypothesis is used. -/
theorem eq_of_equidistant_centres_same_side {A : Set ℝ²} (hA : ConvexIndep A)
    {a b p q : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (hab : a ≠ b) (hpa : dist p a = dist p b) (hqa : dist q a = dist q b)
    (f : ℝ² →ᵃ[ℝ] ℝ) (hf : f a = f b) (hp_side : f p < f a)
    (hq_side : f q < f a) : p = q := by
  by_contra hpq
  have hw := midpoint_strictly_between_equidistant_centres hA ha hb hp hq hab hpq hpa hqa
  have hin : f (midpoint ℝ a b) < f a :=
    (convex_Iio (𝕜 := ℝ) (f a)).mem_of_wbtw (hw.wbtw.map f) hp_side hq_side
  have heq : f (midpoint ℝ a b) = f a := by
    rw [f.map_midpoint, hf, midpoint_self]
  rw [heq] at hin
  exact (lt_irrefl _) hin

/-- A supported pair of vertices is equidistant from at most one vertex.
The affine functional is constant on the pair and strictly smaller on all
other vertices. For a convex polygon, this applies to each boundary edge. -/
theorem supported_pair_centres_card_le_one {A : Finset ℝ²} (hA : ConvexIndep A)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (f : ℝ² →ᵃ[ℝ] ℝ) (hf : f a = f b)
    (hsupport : ∀ p ∈ A, p ≠ a → p ≠ b → f p < f a) :
    (A.filter fun p ↦ dist p a = dist p b).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpA, hpdist⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqA, hqdist⟩ := Finset.mem_filter.mp hq
  have hpne := equidistant_ne_targets hab hpdist
  have hqne := equidistant_ne_targets hab hqdist
  exact eq_of_equidistant_centres_same_side hA ha hb hpA hqA hab hpdist hqdist f hf
    (hsupport p hpA hpne.1 hpne.2) (hsupport q hqA hqne.1 hqne.2)

/-- Every vertex has a partner whose perpendicular bisector contains at most
one vertex. Choose a strictly exposing functional for `p`, then choose `q`
maximising that functional among the other vertices. Two equidistant centres
would force the midpoint of `pq` to lie in their segment, but that midpoint
has functional value strictly larger than either centre can have. -/
theorem exists_partner_with_one_centre {A : Finset ℝ²} (hA : ConvexIndep A)
    (hsize : 2 ≤ A.card) {p : ℝ²} (hp : p ∈ A) :
    ∃ q ∈ A, p ≠ q ∧ (A.filter fun x ↦ dist x p = dist x q).card ≤ 1 := by
  classical
  obtain ⟨f, hf⟩ := exists_strict_exposing_functional hA hp
  have hrest : (A.erase p).Nonempty := by
    apply Finset.card_pos.mp
    have hc := Finset.card_erase_of_mem hp
    omega
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (A.erase p) f hrest
  have hqA : q ∈ A := (Finset.mem_erase.mp hq).2
  have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
  have hgap : f q < f p := hf q hqA hqp
  refine ⟨q, hqA, hqp.symm, ?_⟩
  have hmid : f q < f (midpoint ℝ p q) := by
    simp only [midpoint_eq_smul_add, map_smul, map_add, invOf_eq_inv, smul_eq_mul]
    norm_num
    linarith
  apply Finset.card_le_one.mpr
  intro r hr s hs
  obtain ⟨hrA, hrd⟩ := Finset.mem_filter.mp hr
  obtain ⟨hsA, hsd⟩ := Finset.mem_filter.mp hs
  have hrne := equidistant_ne_targets hqp.symm hrd
  have hsne := equidistant_ne_targets hqp.symm hsd
  have hrle := hmax r (Finset.mem_erase.mpr ⟨hrne.1, hrA⟩)
  have hsle := hmax s (Finset.mem_erase.mpr ⟨hsne.1, hsA⟩)
  by_contra hrs
  have hbetween := midpoint_strictly_between_equidistant_centres hA hp hqA hrA hsA
    hqp.symm hrs hrd hsd
  have hle : f (midpoint ℝ p q) ≤ f q :=
    (convex_halfSpace_le f.toLinearMap.isLinear (f q)).mem_of_wbtw
      hbetween.wbtw hrle hsle
  exact (not_lt_of_ge hle) hmid

/-- Three distinct vertices of a convex-independent set are never collinear. -/
theorem not_collinear_three_vertices {A : Set ℝ²} (hA : ConvexIndep A)
    {a b c : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  have not_middle {x y z : ℝ²} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (hxy : x ≠ y) (hzy : z ≠ y) : ¬ Wbtw ℝ x y z := by
    intro hw
    apply hA y hy
    have hsub : ({x, z} : Set ℝ²) ⊆ A \ {y} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨hx, by simpa using hxy⟩
      · exact ⟨hz, by simpa using hzy⟩
    apply convexHull_mono hsub
    rw [convexHull_pair]
    exact hw.mem_segment
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact not_middle ha hb hc hab hbc.symm h
  · exact not_middle hb hc ha hbc hac h
  · exact not_middle hc ha hb hac.symm hab.symm h

/-- In any strictly convex normed plane, if two diagonals meet and the
intersection is not between the endpoints of one side, their combined length
is strictly greater than the sum of the two opposite side lengths. -/
theorem crossing_diagonal_sum_gt {a b c d x : ℝ²}
    (hx : Wbtw ℝ a x c) (hy : Wbtw ℝ b x d) (hn : ¬ Wbtw ℝ a x b) :
    dist a b + dist c d < dist a c + dist b d := by
  have h1 : dist a b < dist a x + dist x b := dist_lt_dist_add_dist_iff.mpr hn
  have h2 := dist_triangle c x d
  have h3 := dist_add_dist_eq_iff.mpr hx
  have h4 := dist_add_dist_eq_iff.mpr hy
  linarith [dist_comm c x, dist_comm b x]

/-- The non-collinearity required for the strict crossing inequality follows
from convex independence when the first diagonal is crossed in its interior. -/
theorem crossing_diagonal_sum_gt_of_convexIndep {A : Set ℝ²} (hA : ConvexIndep A)
    {a b c d x : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : Sbtw ℝ a x c) (hy : Wbtw ℝ b x d) :
    dist a b + dist c d < dist a c + dist b d := by
  apply crossing_diagonal_sum_gt hx.wbtw hy
  intro h
  have hbline := h.right_mem_affineSpan_of_left_ne hx.left_ne
  have hcline := hx.right_mem_affineSpan
  have haline : a ∈ affineSpan ℝ ({a, x} : Set ℝ²) :=
    mem_affineSpan ℝ (by simp)
  have hcol : Collinear ℝ ({a, b, c} : Set ℝ²) :=
    collinear_triple_of_mem_affineSpan_pair haline hbline hcline
  exact not_collinear_three_vertices hA ha hb hc hab hac hbc hcol

/-- Cancelling equal incident lengths in the crossing-diagonal inequality
yields the strict comparison used in finite order-type relaxations. -/
theorem crossing_cancel_equal_lengths {A : Set ℝ²} (hA : ConvexIndep A)
    {a b c d x : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : Sbtw ℝ a x c) (hy : Wbtw ℝ b x d) (heq : dist a c = dist a b) :
    dist c d < dist b d := by
  have h := crossing_diagonal_sum_gt_of_convexIndep hA ha hb hc hab hac hbc hx hy
  linarith

/-- Four equidistant targets form a cyclic quadrilateral and satisfy
Ptolemy's equality when their diagonal chords cross strictly. -/
theorem ptolemy_of_four_equidistant {o a b c d x : ℝ²} {r : ℝ}
    (ha : dist o a = r) (hb : dist o b = r)
    (hc : dist o c = r) (hd : dist o d = r)
    (hac : Sbtw ℝ a x c) (hbd : Sbtw ℝ b x d) :
    dist a b * dist c d + dist b c * dist d a = dist a c * dist b d := by
  have hs : Cospherical ({a, b, c, d} : Set ℝ²) := by
    refine ⟨o, r, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa [dist_comm] using ha
    · simpa [dist_comm] using hb
    · simpa [dist_comm] using hc
    · simpa [dist_comm] using hd
  exact mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hs
    hac.angle₁₂₃_eq_pi hbd.angle₁₂₃_eq_pi

/-- A strict linear consequence of Ptolemy: if `ac < cd ≤ da`, then
`ab + bc < bd`. Such a bound is not implied by the crossing-sum tests alone. -/
theorem ptolemy_sum_strict_bound {o a b c d x : ℝ²} {r : ℝ}
    (ha : dist o a = r) (hb : dist o b = r)
    (hc : dist o c = r) (hd : dist o d = r)
    (hac : Sbtw ℝ a x c) (hbd : Sbtw ℝ b x d)
    (hshort : dist a c < dist c d) (hlong : dist c d ≤ dist d a) :
    dist a b + dist b c < dist b d := by
  have hpt := ptolemy_of_four_equidistant ha hb hc hd hac hbd
  have hq : 0 < dist b d := dist_pos.mpr hbd.left_ne_right
  have hv : 0 < dist c d := lt_of_le_of_lt dist_nonneg hshort
  have h1 : 0 ≤ dist b c * (dist d a - dist c d) :=
    mul_nonneg dist_nonneg (sub_nonneg.mpr hlong)
  have h2 : 0 < (dist c d - dist a c) * dist b d :=
    mul_pos (sub_pos.mpr hshort) hq
  by_contra h
  have h3 : 0 ≤ dist c d * (dist a b + dist b c - dist b d) :=
    mul_nonneg hv.le (sub_nonneg.mpr (le_of_not_gt h))
  nlinarith

/-- A specified enumeration has the diagonal-crossing property of a strictly
convex polygon in this cyclic order. This is an explicit hypothesis, not a
claim that a cyclic enumeration has been constructed. -/
def StrictCyclicCrossings {n : ℕ} (p : Fin n → ℝ²) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d →
    ∃ x : ℝ², Sbtw ℝ (p a) x (p c) ∧ Sbtw ℝ (p b) x (p d)

/-- Both crossing sums follow from strict crossing, convex independence and injectivity. -/
theorem crossing_sums_of_chords {n : ℕ} {p : Fin n → ℝ²}
    (hinj : Function.Injective p) (hA : ConvexIndep (Set.range p))
    {a b c d : Fin n} {x : ℝ²}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hx : Sbtw ℝ (p a) x (p c)) (hy : Sbtw ℝ (p b) x (p d)) :
    dist (p a) (p b) + dist (p c) (p d) < dist (p a) (p c) + dist (p b) (p d) ∧
    dist (p a) (p d) + dist (p b) (p c) < dist (p a) (p c) + dist (p b) (p d) := by
  have ha : p a ∈ Set.range p := Set.mem_range_self _
  have hb : p b ∈ Set.range p := Set.mem_range_self _
  have hc' : p c ∈ Set.range p := Set.mem_range_self _
  have hd : p d ∈ Set.range p := Set.mem_range_self _
  have hneab : p a ≠ p b := hinj.ne (ne_of_lt hab)
  have hneac : p a ≠ p c := hinj.ne (ne_of_lt (hab.trans hbc))
  have hnebc : p b ≠ p c := hinj.ne (ne_of_lt hbc)
  have hnead : p a ≠ p d := hinj.ne (ne_of_lt (hab.trans (hbc.trans hcd)))
  have hnedc : p d ≠ p c := hinj.ne (ne_of_gt hcd)
  constructor
  · exact crossing_diagonal_sum_gt_of_convexIndep hA ha hb hc' hneab hneac hnebc hx hy.wbtw
  · have h := crossing_diagonal_sum_gt_of_convexIndep hA ha hd hc' hnead hneac hnedc hx hy.symm.wbtw
    simpa only [dist_comm] using h


/-- Both crossing-diagonal sum inequalities for four indices in strict cyclic
order. The cyclic-order hypothesis is deliberately explicit. -/
theorem cyclic_crossing_sums {n : ℕ} {p : Fin n → ℝ²}
    (hinj : Function.Injective p) (hA : ConvexIndep (Set.range p))
    (hc : StrictCyclicCrossings p) {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    dist (p a) (p b) + dist (p c) (p d) < dist (p a) (p c) + dist (p b) (p d) ∧
    dist (p a) (p d) + dist (p b) (p c) < dist (p a) (p c) + dist (p b) (p d) := by
  obtain ⟨x, hx, hy⟩ := hc a b c d hab hbc hcd
  exact crossing_sums_of_chords hinj hA hab hbc hcd hx hy

/-- Among points on a common circle centred at `p o`, a chord whose endpoints
lie weakly inside another chord in cyclic order is strictly shorter unless
both endpoints coincide. The vertex `o` is first in this cyclic presentation.
This is an angle-free consequence of the strict crossing-sum inequalities. -/
theorem nested_chord_lt_of_equidistant {n : ℕ} {p : Fin n → ℝ²}
    (hinj : Function.Injective p) (hA : ConvexIndep (Set.range p))
    (hc : StrictCyclicCrossings p) {o a b c d : Fin n}
    (hoa : o < a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hne : a ≠ b ∨ c ≠ d) {r : ℝ}
    (ha : dist (p o) (p a) = r) (hb : dist (p o) (p b) = r)
    (hc' : dist (p o) (p c) = r) (hd : dist (p o) (p d) = r) :
    dist (p b) (p c) < dist (p a) (p d) := by
  have hleft : dist (p b) (p c) ≤ dist (p a) (p c) ∧
      (a ≠ b → dist (p b) (p c) < dist (p a) (p c)) := by
    by_cases heq : a = b
    · subst b
      simp
    · have hab' : a < b := lt_of_le_of_ne hab heq
      have h := (cyclic_crossing_sums hinj hA hc hoa hab' hbc).1
      have hlt : dist (p b) (p c) < dist (p a) (p c) := by linarith
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  have hright : dist (p a) (p c) ≤ dist (p a) (p d) ∧
      (c ≠ d → dist (p a) (p c) < dist (p a) (p d)) := by
    by_cases heq : c = d
    · subst d
      simp
    · have hcd' : c < d := lt_of_le_of_ne hcd heq
      have hac : a < c := lt_of_le_of_lt hab hbc
      have h := (cyclic_crossing_sums hinj hA hc hoa hac hcd').2
      have hlt : dist (p a) (p c) < dist (p a) (p d) := by linarith
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  rcases hne with hne | hne
  · exact lt_of_lt_of_le (hleft.2 hne) hright.1
  · exact lt_of_le_of_lt hleft.1 (hright.2 hne)

/-- In a strictly convex cyclic presentation, two strictly crossing chords
have alternating endpoints. Both pairs are written with their smaller index
first. This is the converse direction to the defining crossing hypothesis. -/
theorem cyclic_alternates_of_strict_chord_crossings {n : ℕ} {p : Fin n → ℝ²}
    (hinj : Function.Injective p) (hA : ConvexIndep (Set.range p))
    (hcyc : StrictCyclicCrossings p) {a b c d : Fin n}
    (hac : a < c) (hbd : b < d)
    (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d)
    {x : ℝ²} (hx : Sbtw ℝ (p a) x (p c)) (hy : Sbtw ℝ (p b) x (p d)) :
    (a < b ∧ b < c ∧ c < d) ∨ (b < a ∧ a < d ∧ d < c) := by
  have ha : p a ∈ Set.range p := Set.mem_range_self _
  have hb : p b ∈ Set.range p := Set.mem_range_self _
  have hc : p c ∈ Set.range p := Set.mem_range_self _
  have hd : p d ∈ Set.range p := Set.mem_range_self _
  have r1 := crossing_diagonal_sum_gt_of_convexIndep hA ha hb hc
    (hinj.ne hab) (hinj.ne (ne_of_lt hac)) (hinj.ne hcb.symm) hx hy.wbtw
  have r2 := crossing_diagonal_sum_gt_of_convexIndep hA ha hd hc
    (hinj.ne had) (hinj.ne (ne_of_lt hac)) (hinj.ne hcd.symm) hx hy.symm.wbtw
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rcases lt_or_gt_of_ne hcb with hcb' | hbc'
    · have s := (cyclic_crossing_sums hinj hA hcyc hac hcb' hbd).1
      linarith
    · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
      · exact Or.inl ⟨hab', hbc', hcd'⟩
      · have s := (cyclic_crossing_sums hinj hA hcyc hab' hbd hdc').2
        linarith [dist_comm (p b) (p c), dist_comm (p d) (p b)]
  · rcases lt_or_gt_of_ne had with had' | hda'
    · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
      · have s := (cyclic_crossing_sums hinj hA hcyc hba' hac hcd').2
        linarith [dist_comm (p b) (p c), dist_comm (p d) (p b)]
      · exact Or.inr ⟨hba', had', hdc'⟩
    · have s := (cyclic_crossing_sums hinj hA hcyc hbd hda' hac).1
      linarith [dist_comm (p b) (p a), dist_comm (p d) (p c),
        dist_comm (p b) (p d)]

/-- Two distinct vertices equidistant from two distinct targets have
alternating indices in a cyclic convex presentation. This formalizes the
geometric-to-order implication used by the finite SAT relaxations. -/
theorem cyclic_alternates_of_equidistant_centres {n : ℕ} {p : Fin n → ℝ²}
    (hinj : Function.Injective p) (hA : ConvexIndep (Set.range p))
    (hcyc : StrictCyclicCrossings p) {a b i j : Fin n}
    (hab : a < b) (hij : i < j)
    (hi : dist (p i) (p a) = dist (p i) (p b))
    (hj : dist (p j) (p a) = dist (p j) (p b)) :
    (a < i ∧ i < b ∧ b < j) ∨ (i < a ∧ a < j ∧ j < b) := by
  have htargets : p a ≠ p b := hinj.ne (ne_of_lt hab)
  have hni := equidistant_ne_targets htargets hi
  have hnj := equidistant_ne_targets htargets hj
  have hia : i ≠ a := fun h ↦ hni.1 (congrArg p h)
  have hib : i ≠ b := fun h ↦ hni.2 (congrArg p h)
  have hja : j ≠ a := fun h ↦ hnj.1 (congrArg p h)
  have hjb : j ≠ b := fun h ↦ hnj.2 (congrArg p h)
  have hmid := midpoint_strictly_between_equidistant_centres hA
    (Set.mem_range_self a) (Set.mem_range_self b)
    (Set.mem_range_self i) (Set.mem_range_self j) htargets
    (hinj.ne (ne_of_lt hij)) hi hj
  exact cyclic_alternates_of_strict_chord_crossings hinj hA hcyc hab hij
    hia.symm hja.symm hib.symm hjb.symm (sbtw_midpoint_of_ne ℝ htargets) hmid

/-- Distinct equidistant centres lie on opposite open cyclic sides of the
target chord. -/
theorem cyclic_centres_on_opposite_sides {n : ℕ} {p : Fin n → ℝ²}
    (hinj : Function.Injective p) (hA : ConvexIndep (Set.range p))
    (hcyc : StrictCyclicCrossings p) {a b i j : Fin n}
    (hab : a < b) (hij : i ≠ j)
    (hi : dist (p i) (p a) = dist (p i) (p b))
    (hj : dist (p j) (p a) = dist (p j) (p b)) :
    (a < i ∧ i < b) ↔ ¬ (a < j ∧ j < b) := by
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · have h := cyclic_alternates_of_equidistant_centres hinj hA hcyc hab hij' hi hj
    omega
  · have h := cyclic_alternates_of_equidistant_centres hinj hA hcyc hab hji' hj hi
    omega

/-- Each cyclic side of a target chord contains at most one equidistant
vertex; this is the geometric condition encoded by the same-side SAT clauses. -/
theorem cyclic_centres_card_le_one_on_sides {n : ℕ} {p : Fin n → ℝ²}
    (hinj : Function.Injective p) (hA : ConvexIndep (Set.range p))
    (hcyc : StrictCyclicCrossings p) {a b : Fin n} (hab : a < b) :
    ((Finset.univ.filter fun i ↦ a < i ∧ i < b ∧
      dist (p i) (p a) = dist (p i) (p b)).card ≤ 1) ∧
    ((Finset.univ.filter fun i ↦ ¬ (a < i ∧ i < b) ∧
      dist (p i) (p a) = dist (p i) (p b)).card ≤ 1) := by
  classical
  constructor <;> apply Finset.card_le_one.mpr <;> intro i hi j hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    have h := cyclic_centres_on_opposite_sides hinj hA hcyc hab hij hi.2.2 hj.2.2
    exact h.mp ⟨hi.1, hi.2.1⟩ ⟨hj.1, hj.2.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    have h := cyclic_centres_on_opposite_sides hinj hA hcyc hab hij hi.2 hj.2
    exact hi.1 (h.mpr hj.1)

/-- For any fixed distinct targets, at most two vertices can be equidistant
from them. Here the targets need not themselves be vertices. -/
theorem equidistant_centres_card_le_two {A : Finset ℝ²} (hA : ConvexIndep A)
    {a b : ℝ²} (hab : a ≠ b) :
    (A.filter fun p ↦ dist p a = dist p b).card ≤ 2 := by
  classical
  by_contra h
  have h3 : 2 < (A.filter fun p ↦ dist p a = dist p b).card := by omega
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp h3
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hr' := Finset.mem_filter.mp hr
  have hsub : ({p, q, r} : Set ℝ²) ⊆
      (AffineSubspace.perpBisector a b : Set ℝ²) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hp'.2
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hq'.2
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hr'.2
  exact not_collinear_three_vertices hA hp'.1 hq'.1 hr'.1 hpq hpr hqr
    ((perp_bisector_collinear hab).subset hsub)

/-- Ordered target pairs with at most one equidistant vertex. -/
noncomputable def scarcePairs (A : Finset ℝ²) : Finset (ℝ² × ℝ²) := by
  classical
  exact A.offDiag.filter (fun t ↦ (A.filter fun p ↦ dist p t.1 = dist p t.2).card ≤ 1)

/-- A convex-independent finite set has at least as many ordered scarce pairs
as vertices. This avoids choosing a cyclic ordering of the polygon. -/
theorem card_le_scarcePairs {A : Finset ℝ²} (hA : ConvexIndep A)
    (hsize : 2 ≤ A.card) : A.card ≤ (scarcePairs A).card := by
  classical
  let partner (p : ℝ²) : ℝ² :=
    if hp : p ∈ A then Classical.choose (exists_partner_with_one_centre hA hsize hp) else p
  have hpartner (p : ℝ²) (hp : p ∈ A) :
      partner p ∈ A ∧ p ≠ partner p ∧
        (A.filter fun x ↦ dist x p = dist x (partner p)).card ≤ 1 := by
    simpa only [partner, dif_pos hp] using
      Classical.choose_spec (exists_partner_with_one_centre hA hsize hp)
  let f : ℝ² → ℝ² × ℝ² := fun p ↦ (p, partner p)
  have hinj : Function.Injective f := by
    intro x y h
    exact congrArg Prod.fst h
  have hsub : A.image f ⊆ scarcePairs A := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    have hp' := hpartner p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨hp, hp'.1, hp'.2.1⟩, hp'.2.2⟩
  calc
    A.card = (A.image f).card := (Finset.card_image_of_injective A hinj).symm
    _ ≤ (scarcePairs A).card := Finset.card_le_card hsub

/-- Double-count ordered pairs in four-point witness sets. Each ordered
pair has at most two possible centres, and each scarce pair saves one from
that bound. This inequality is valid for every size, not only for small sets. -/
theorem incidence_count_with_scarce_pairs {A : Finset ℝ²} (hA : ConvexIndep A)
    (hall : HasNEquidistantProperty 4 A) :
    A.card * 12 + (scarcePairs A).card ≤ A.offDiag.card * 2 := by
  classical
  have ex (p : ℝ²) (hp : p ∈ A) :
      ∃ S : Finset ℝ², S ⊆ A ∧ S.card = 4 ∧
        ∃ r : ℝ, ∀ q ∈ S, dist p q = r := by
    obtain ⟨r, _hr, hfour⟩ := hall p hp
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hfour
    refine ⟨S, hSsub.trans (Finset.filter_subset _ _), hScard, r, ?_⟩
    intro q hq
    exact (Finset.mem_filter.mp (hSsub hq)).2
  let S (p : ℝ²) : Finset ℝ² :=
    if hp : p ∈ A then Classical.choose (ex p hp) else ∅
  have hS (p : ℝ²) (hp : p ∈ A) :
      S p ⊆ A ∧ (S p).card = 4 ∧ ∃ r : ℝ, ∀ q ∈ S p, dist p q = r := by
    simpa only [S, dif_pos hp] using Classical.choose_spec (ex p hp)
  have row (p : ℝ²) (hp : p ∈ A) :
      (∑ t ∈ A.offDiag, if t.1 ∈ S p ∧ t.2 ∈ S p then (1 : ℕ) else 0) = 12 := by
    rw [Finset.sum_boole]
    have hf : A.offDiag.filter (fun t ↦ t.1 ∈ S p ∧ t.2 ∈ S p) = (S p).offDiag := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨_, _, hne⟩, h1, h2⟩
        exact ⟨h1, h2, hne⟩
      · rintro ⟨h1, h2, hne⟩
        exact ⟨⟨(hS p hp).1 h1, (hS p hp).1 h2, hne⟩, h1, h2⟩
    rw [hf, Finset.offDiag_card, (hS p hp).2.1]
    norm_num
  have column (t : ℝ² × ℝ²) (ht : t ∈ A.offDiag) :
      (∑ p ∈ A, if t.1 ∈ S p ∧ t.2 ∈ S p then (1 : ℕ) else 0) +
        (if t ∈ scarcePairs A then 1 else 0) ≤ 2 := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    have hsub : (A.filter fun p ↦ t.1 ∈ S p ∧ t.2 ∈ S p) ⊆
        A.filter (fun p ↦ dist p t.1 = dist p t.2) := by
      intro p hp
      obtain ⟨hpA, h1, h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨r, hr⟩ := (hS p hpA).2.2
      exact Finset.mem_filter.mpr ⟨hpA, (hr t.1 h1).trans (hr t.2 h2).symm⟩
    have hc := Finset.card_le_card hsub
    by_cases hs : t ∈ scarcePairs A
    · have hscarce : (A.filter fun p ↦ dist p t.1 = dist p t.2).card ≤ 1 :=
        (Finset.mem_filter.mp hs).2
      simp only [if_pos hs]
      omega
    · have htwo := equidistant_centres_card_le_two hA (Finset.mem_offDiag.mp ht).2.2
      simp only [if_neg hs]
      omega
  have sum_scarce :
      (∑ t ∈ A.offDiag, if t ∈ scarcePairs A then (1 : ℕ) else 0) =
        (scarcePairs A).card := by
    have hf : A.offDiag.filter (fun t ↦ t ∈ scarcePairs A) = scarcePairs A := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · exact And.right
      · intro ht
        exact ⟨(Finset.mem_filter.mp ht).1, ht⟩
    rw [Finset.sum_boole, hf]
    simp
  have sum_rows :
      (∑ t ∈ A.offDiag, ∑ p ∈ A,
        if t.1 ∈ S p ∧ t.2 ∈ S p then (1 : ℕ) else 0) = A.card * 12 := by
    rw [← Finset.sum_comm]
    exact Finset.sum_const_nat row
  calc
    A.card * 12 + (scarcePairs A).card =
        ∑ t ∈ A.offDiag, ((∑ p ∈ A,
          if t.1 ∈ S p ∧ t.2 ∈ S p then (1 : ℕ) else 0) +
            (if t ∈ scarcePairs A then 1 else 0)) := by
      rw [Finset.sum_add_distrib, sum_rows, sum_scarce]
    _ ≤ ∑ _t ∈ A.offDiag, (2 : ℕ) := Finset.sum_le_sum column
    _ = A.offDiag.card * 2 := Finset.sum_const_nat (fun _ _ ↦ rfl)

/-- A hypothetical counterexample to Erdős 97 has at least eight vertices.
Unlike the elementary proof using polygon boundary edges, this proof requires
no cyclic enumeration or polygon-edge API. -/
theorem eight_le_card_of_four_property {A : Finset ℝ²} (hne : A.Nonempty)
    (hA : ConvexIndep A) (hall : HasNEquidistantProperty 4 A) : 8 ≤ A.card := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, _hr, hfour⟩ := hall p hp
  have hsize : 2 ≤ A.card := by
    have hc := Finset.card_le_card (Finset.filter_subset (fun q ↦ dist p q = r) A)
    omega
  have hscarce := card_le_scarcePairs hA hsize
  have hcount := incidence_count_with_scarce_pairs hA hall
  by_contra hn
  have hle : A.card ≤ 7 := by omega
  have hpos : 0 < A.card := by omega
  have hsq : A.card ≤ A.card * A.card := by nlinarith
  have hoff : A.offDiag.card + A.card = A.card * A.card := by
    rw [Finset.offDiag_card, Nat.sub_add_cancel hsq]
  have hmul : A.card * A.card ≤ A.card * 7 := Nat.mul_le_mul_left A.card hle
  nlinarith

/-- The conjecture, without using either admitted theorem in the specification,
for all nonempty convex-independent sets of at most seven points. -/
theorem erdos97_card_le_seven {A : Finset ℝ²} (hne : A.Nonempty)
    (hA : ConvexIndep A) (hsmall : A.card ≤ 7) : ¬ HasNEquidistantProperty 4 A := by
  intro hall
  have hlarge := eight_le_card_of_four_property hne hA hall
  omega

/-- Four equidistant sides of a convex-independent quadrilateral form a
rhombus, so opposite vertex sums agree. -/
theorem equal_side_kite_sum {A : Set ℝ²} (hA : ConvexIndep A)
    {p b a c : ℝ²} (hp : p ∈ A) (hb : b ∈ A) (ha : a ∈ A)
    (hpb : p ≠ b) (hac : a ≠ c) {r : ℝ}
    (hpa : dist p a = r) (hpc : dist p c = r)
    (hba : dist b a = r) (hbc : dist b c = r) : a + c = p + b := by
  have hsp : dist (p + b - a) p = r := by
    have hvec : p + b - a - p = -(a - b) := by abel
    rw [dist_eq_norm, hvec, norm_neg, ← dist_eq_norm, dist_comm, hba]
  have hsb : dist (p + b - a) b = r := by
    have hvec : p + b - a - b = -(a - p) := by abel
    rw [dist_eq_norm, hvec, norm_neg, ← dist_eq_norm, dist_comm, hpa]
  have hs := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V := ℝ²) (P := ℝ²) (c₁ := p) (c₂ := b) (p₁ := a) (p₂ := c) (p := p + b - a)
    (r₁ := r) (r₂ := r) finrank_euclideanSpace_fin hpb hac
    (by simpa [dist_comm] using hpa) (by simpa [dist_comm] using hpc) hsp
    (by simpa [dist_comm] using hba) (by simpa [dist_comm] using hbc) hsb
  rcases hs with hsa | hsc
  · have hsum : p + b = a + a := by
      calc
        p + b = (p + b - a) + a := by abel
        _ = a + a := by rw [hsa]
    have hm : midpoint ℝ p b = a := by
      calc
        midpoint ℝ p b = (⅟2 : ℝ) • (p + b) := midpoint_eq_smul_add ℝ p b
        _ = (⅟2 : ℝ) • (a + a) := by rw [hsum]
        _ = midpoint ℝ a a := (midpoint_eq_smul_add ℝ a a).symm
        _ = a := midpoint_self _ _
    exact ((midpoint_not_mem hA hp hb hpb) (hm.symm ▸ ha)).elim
  · calc
      a + c = a + (p + b - a) := by rw [hsc]
      _ = p + b := by abel

/-- Three consecutive equilateral triangles with a common apex cannot have
all five vertices in convex position. -/
theorem no_three_equilateral_fan {A : Set ℝ²} (hA : ConvexIndep A)
    {o a b c d : ℝ²} (ho : o ∈ A) (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hob : o ≠ b) (hoc : o ≠ c)
    (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d) {r : ℝ}
    (hoa : dist o a = r) (hob' : dist o b = r) (hoc' : dist o c = r)
    (hod : dist o d = r) (hab : dist a b = r) (hbc : dist b c = r)
    (hcd : dist c d = r) : False := by
  have h1 : a + c = o + b := equal_side_kite_sum hA ho hb ha hob hac
    hoa hoc' (by simpa [dist_comm] using hab) hbc
  have h2 : b + d = o + c := equal_side_kite_sum hA ho hc hb hoc hbd
    hob' hod (by simpa [dist_comm] using hbc) hcd
  have hsum : a + d = o + o := by
    calc
      a + d = (a + c) + (b + d) - (b + c) := by abel
      _ = (o + b) + (o + c) - (b + c) := by rw [h1, h2]
      _ = o + o := by abel
  have hm : midpoint ℝ a d = o := by
    calc
      midpoint ℝ a d = (⅟2 : ℝ) • (a + d) := midpoint_eq_smul_add ℝ a d
      _ = (⅟2 : ℝ) • (o + o) := by rw [hsum]
      _ = midpoint ℝ o o := (midpoint_eq_smul_add ℝ o o).symm
      _ = o := midpoint_self _ _
  exact (midpoint_not_mem hA ha hd had) (hm.symm ▸ ho)


/-- The Gram matrix of the three vectors from `a` to `b,c,d`, computed
entirely from their mutual distances. -/
noncomputable def distanceGram (a b c d : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v : Fin 3 → ℝ² := ![b, c, d]
  Matrix.of fun i j ↦ (dist a (v i)^2 + dist a (v j)^2 - dist (v i) (v j)^2) / 2

/-- Any four planar points satisfy a zero Gram determinant relation. -/
theorem distance_gram_det_eq_zero (a b c d : ℝ²) :
    (distanceGram a b c d).det = 0 := by
  let v : Fin 3 → ℝ² := ![b, c, d]
  let u : Fin 3 → ℝ² := fun i ↦ v i - a
  have hnot : ¬ LinearIndependent ℝ u := by
    intro h
    have hcard := h.fintype_card_le_finrank
    have hr : Module.finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
    rw [Fintype.card_fin, hr] at hcard
    omega
  have hgram : (Matrix.gram ℝ u).det = 0 := by
    by_contra hne
    exact hnot (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hne)
  have hentry (i j : Fin 3) :
      (dist a (v i)^2 + dist a (v j)^2 - dist (v i) (v j)^2) / 2 =
        ⟪u i, u j⟫_ℝ := by
    have hsub : u i - u j = v i - v j := by dsimp [u]; abel
    have h := norm_sub_sq_real (u i) (u j)
    rw [hsub, ← dist_eq_norm] at h
    have hi : ‖u i‖ = dist a (v i) := by dsimp [u]; rw [dist_comm, dist_eq_norm]
    have hj : ‖u j‖ = dist a (v j) := by dsimp [u]; rw [dist_comm, dist_eq_norm]
    rw [hi, hj] at h
    linarith
  have hm : distanceGram a b c d = Matrix.gram ℝ u := by
    ext i j
    change (dist a (v i)^2 + dist a (v j)^2 - dist (v i) (v j)^2) / 2 = ⟪u i, u j⟫_ℝ
    exact hentry i j
  rw [hm]
  exact hgram


/-
## An 11-point finite model of the standard relaxations

The following is a *metric*, not a Euclidean planar point configuration. It
has four equal-distance neighbours at every vertex and satisfies the strict
triangle inequalities, the strict crossing-diagonal inequalities, and the
one-centre-per-side restriction for every target pair. Consequently these
necessary conditions alone cannot settle Erdős 97, even in the special case
where all witness radii coincide. We also prove below that the metric cannot
be embedded in the Euclidean plane. All finite checks use kernel reduction.
-/

namespace RelaxedEleven

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- An explicit 11-point distance table satisfying strong geometric
relaxations. Entries are natural numbers; the common witness distance is 33. -/
def distanceTable : Matrix (Fin 11) (Fin 11) ℕ := !![
  0, 33, 33, 25, 39, 52, 41, 33, 43, 33, 17;
  33, 0, 33, 33, 48, 62, 52, 45, 56, 48, 33;
  33, 33, 0, 17, 33, 48, 39, 33, 45, 43, 29;
  25, 33, 17, 0, 17, 33, 25, 20, 33, 33, 20;
  39, 48, 33, 17, 0, 33, 33, 29, 43, 45, 33;
  52, 62, 48, 33, 33, 0, 33, 33, 48, 56, 45;
  41, 52, 39, 25, 33, 33, 0, 12, 33, 43, 33;
  33, 45, 33, 20, 29, 33, 12, 0, 22, 33, 24;
  43, 56, 45, 33, 43, 48, 33, 22, 0, 33, 33;
  33, 48, 43, 33, 45, 56, 43, 33, 33, 0, 17;
  17, 33, 29, 20, 33, 45, 33, 24, 33, 17, 0]

/-- The table is symmetric and has zero diagonal. -/
theorem symmetric (i j : Fin 11) : distanceTable i j = distanceTable j i := by
  fin_cases i <;> fin_cases j <;> decide

theorem diagonal (i : Fin 11) : distanceTable i i = 0 := by
  fin_cases i <;> decide

/-- Distances between different abstract vertices are positive. -/
theorem positive (i j : Fin 11) : i ≠ j → 0 < distanceTable i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every abstract vertex has exactly four neighbours at distance 33. -/
theorem four_neighbours : ∀ i : Fin 11,
    ((Finset.univ.filter fun j ↦ distanceTable i j = 33).card = 4) := by decide

/-- The chosen four witnesses at vertex 0 fail the Ptolemy identity that a
planar cyclic quadrilateral would satisfy. -/
theorem ptolemy_fails_for_first_witness :
    distanceTable 1 2 * distanceTable 7 9 + distanceTable 2 7 * distanceTable 9 1 ≠
      distanceTable 1 7 * distanceTable 2 9 := by decide

/-- All triples satisfy the strict triangle inequalities. Symmetry supplies
any other ordering of a triple. -/
theorem strict_triangle (a b c : Fin 11) : a < b → b < c →
    distanceTable a b < distanceTable a c + distanceTable b c ∧
    distanceTable a c < distanceTable a b + distanceTable b c ∧
    distanceTable b c < distanceTable a b + distanceTable a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Every four cyclically ordered vertices satisfy both *full* strict
crossing-diagonal sum inequalities, not merely their order consequences. -/
theorem strict_crossing_sums : ∀ a b c d : Fin 11, a < b → b < c → c < d →
    distanceTable a b + distanceTable c d < distanceTable a c + distanceTable b d ∧
    distanceTable a d + distanceTable b c < distanceTable a c + distanceTable b d := by
  decide

/-- For every pair of targets, including all accidental equal distances and
not just the four chosen neighbours, there is at most one equidistant centre
on each of the two cyclic sides of the pair. -/
theorem one_centre_per_side : ∀ a b : Fin 11, a < b →
    ((Finset.univ.filter fun p ↦ a < p ∧ p < b ∧
      distanceTable p a = distanceTable p b).card ≤ 1) ∧
    ((Finset.univ.filter fun p ↦ ¬ (a < p ∧ p < b) ∧
      distanceTable p a = distanceTable p b).card ≤ 1) := by
  decide

/-- The given abstract metric is not realizable in the Euclidean plane.
Already vertices 0,1,2,3 have Gram determinant 278375625/2, not zero. -/
theorem impossible_four_distances (a b c d : ℝ²)
    (hab : dist a b = 33) (hac : dist a c = 33) (had : dist a d = 25)
    (hbc : dist b c = 33) (hbd : dist b d = 33) (hcd : dist c d = 17) : False := by
  have h := distance_gram_det_eq_zero a b c d
  unfold distanceGram at h
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.isValue] at h
  have hcb : dist c b = 33 := by rw [dist_comm, hbc]
  have hdb : dist d b = 33 := by rw [dist_comm, hbd]
  have hdc : dist d c = 17 := by rw [dist_comm, hcd]
  simp only [hab, hac, had, hbc, hbd, hcd, hcb, hdb, hdc, dist_self] at h
  norm_num at h

/-- This abstract unit graph is impossible in convex position, regardless of
what values its non-unit distances would take. -/
theorem unit_graph_not_convex_realizable :
    ¬ ∃ p : Fin 11 → ℝ², Function.Injective p ∧ ConvexIndep (Set.range p) ∧
      ∀ i j, distanceTable i j = 33 → dist (p i) (p j) = 33 := by
  rintro ⟨p, hinj, hA, he⟩
  have hm (i : Fin 11) : p i ∈ Set.range p := Set.mem_range_self i
  apply no_three_equilateral_fan hA (hm 0) (hm 1) (hm 2) (hm 7) (hm 9)
    (r := 33)
  · exact hinj.ne (by decide)
  · exact hinj.ne (by decide)
  · exact hinj.ne (by decide)
  · exact hinj.ne (by decide)
  · exact hinj.ne (by decide)
  · exact he 0 1 (by decide)
  · exact he 0 2 (by decide)
  · exact he 0 7 (by decide)
  · exact he 0 9 (by decide)
  · exact he 1 2 (by decide)
  · exact he 2 7 (by decide)
  · exact he 7 9 (by decide)


theorem not_realizable_in_plane :
    ¬ ∃ p : Fin 11 → ℝ², ∀ i j, dist (p i) (p j) = (distanceTable i j : ℝ) := by
  rintro ⟨p, hp⟩
  apply impossible_four_distances (p 0) (p 1) (p 2) (p 3)
  · simpa [distanceTable] using hp 0 1
  · simpa [distanceTable] using hp 0 2
  · simpa [distanceTable] using hp 0 3
  · simpa [distanceTable] using hp 1 2
  · simpa [distanceTable] using hp 1 3
  · simpa [distanceTable] using hp 2 3

end RelaxedEleven

/-
## A stronger 13-point relaxed model

This second explicit *abstract metric* also avoids every equal-length
three-equilateral-triangle fan, the obstruction above that defeats the
11-point model. Thus even adding all such fan obstructions to the triangle,
crossing-sum, and one-centre-per-side conditions does not prove the general
conjecture. The witness radii now vary by vertex. The table still does not
embed in the Euclidean plane; it is not a geometric counterexample.
-/

namespace RelaxedThirteen
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

/-- A 13-point metric satisfying the earlier tests and containing no fan. -/
def distanceTable : Matrix (Fin 13) (Fin 13) ℕ := !![
  0, 119, 93, 133, 133, 148, 129, 150, 133, 125, 101, 133, 67;
  119, 0, 67, 119, 120, 136, 119, 141, 125, 119, 96, 133, 94;
  93, 67, 0, 67, 74, 98, 84, 107, 92, 89, 67, 105, 67;
  133, 119, 67, 0, 94, 119, 106, 130, 119, 119, 98, 143, 106;
  133, 120, 74, 94, 0, 94, 94, 119, 109, 114, 94, 141, 105;
  148, 136, 98, 119, 94, 0, 84, 119, 119, 125, 106, 154, 119;
  129, 119, 84, 106, 94, 84, 0, 84, 92, 102, 84, 133, 99;
  150, 141, 107, 130, 119, 119, 84, 0, 92, 119, 102, 152, 119;
  133, 125, 92, 119, 109, 119, 92, 92, 0, 92, 82, 133, 101;
  125, 119, 89, 119, 114, 125, 102, 119, 92, 0, 67, 119, 92;
  101, 96, 67, 98, 94, 106, 84, 102, 82, 67, 0, 67, 67;
  133, 133, 105, 143, 141, 154, 133, 152, 133, 119, 67, 0, 67;
  67, 94, 67, 106, 105, 119, 99, 119, 101, 92, 67, 67, 0]

/-- A positive radius with exactly four neighbours for each abstract point. -/
def witnessRadius : Fin 13 → ℕ := ![133, 119, 67, 119, 94, 119, 84, 119, 92, 119, 67, 133, 67]

theorem symmetric (i j : Fin 13) : distanceTable i j = distanceTable j i := by
  fin_cases i <;> fin_cases j <;> decide

theorem diagonal (i : Fin 13) : distanceTable i i = 0 := by
  fin_cases i <;> decide

theorem positive (i j : Fin 13) : i ≠ j → 0 < distanceTable i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem four_neighbours : ∀ i : Fin 13,
    ((Finset.univ.filter fun j ↦ distanceTable i j = witnessRadius i).card = 4) := by decide

theorem witnessRadius_pos : ∀ i : Fin 13, witnessRadius i > 0 := by decide

/-- Even this stronger relaxed table fails Ptolemy for the four witnesses at
vertex 0, so the Ptolemy identity is an additional necessary condition. -/
theorem ptolemy_fails_for_first_witness :
    distanceTable 3 4 * distanceTable 8 11 + distanceTable 4 8 * distanceTable 11 3 ≠
      distanceTable 3 8 * distanceTable 4 11 := by decide

theorem strict_triangle (a b c : Fin 13) : a < b → b < c →
    distanceTable a b < distanceTable a c + distanceTable b c ∧
    distanceTable a c < distanceTable a b + distanceTable b c ∧
    distanceTable b c < distanceTable a b + distanceTable a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem strict_crossing_sums : ∀ a b c d : Fin 13, a < b → b < c → c < d →
    distanceTable a b + distanceTable c d < distanceTable a c + distanceTable b d ∧
    distanceTable a d + distanceTable b c < distanceTable a c + distanceTable b d := by
  decide

theorem one_centre_per_side : ∀ a b : Fin 13, a < b →
    ((Finset.univ.filter fun p ↦ a < p ∧ p < b ∧
      distanceTable p a = distanceTable p b).card ≤ 1) ∧
    ((Finset.univ.filter fun p ↦ ¬ (a < p ∧ p < b) ∧
      distanceTable p a = distanceTable p b).card ≤ 1) := by
  decide

/-- The vertices making an equilateral triangle with `o` and `a`. -/
def fanNeighbours (o a : Fin 13) : Finset (Fin 13) :=
  Finset.univ.filter fun b ↦ b ≠ o ∧ b ≠ a ∧
    distanceTable o a = distanceTable o b ∧
    distanceTable o a = distanceTable a b

/-- The equilateral-neighbour graph of any apex contains no path on four
vertices. Enumerating only actual neighbours makes this a small finite check. -/
theorem no_fan_path (o a : Fin 13) :
  ∀ b ∈ fanNeighbours o a, ∀ c ∈ fanNeighbours o b,
    c ≠ a → ∀ d ∈ fanNeighbours o c, d = a ∨ d = b := by
  fin_cases o <;> fin_cases a <;> decide

/-- Consequently no five distinct indices form the seven equal distances
forbidden by `no_three_equilateral_fan`. -/
theorem no_equal_fan {o a b c d : Fin 13}
    (hob : o ≠ b) (hoc : o ≠ c) (hod : o ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eob : distanceTable o a = distanceTable o b)
    (eoc : distanceTable o a = distanceTable o c)
    (eod : distanceTable o a = distanceTable o d)
    (eab : distanceTable o a = distanceTable a b)
    (ebc : distanceTable o a = distanceTable b c)
    (ecd : distanceTable o a = distanceTable c d) : False := by
  have hb : b ∈ fanNeighbours o a := by
    simp only [fanNeighbours, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hob.symm, hab.symm, eob, eab⟩
  have hc : c ∈ fanNeighbours o b := by
    simp only [fanNeighbours, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hoc.symm, hbc.symm, eob.symm.trans eoc, eob.symm.trans ebc⟩
  have hd : d ∈ fanNeighbours o c := by
    simp only [fanNeighbours, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hod.symm, hcd.symm, eoc.symm.trans eod, eoc.symm.trans ecd⟩
  rcases no_fan_path o a b hb c hc hac.symm d hd with h | h
  · exact had h.symm
  · exact hbd h.symm


/-- A concrete impossible planar submetric of the thirteen-point model. -/
theorem impossible_thirteen_distances (a b c d : ℝ²)
    (hab : dist a b = 119) (hac : dist a c = 93) (had : dist a d = 133)
    (hbc : dist b c = 67) (hbd : dist b d = 119) (hcd : dist c d = 67) : False := by
  have h := distance_gram_det_eq_zero a b c d
  unfold distanceGram at h
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.isValue] at h
  have hcb : dist c b = 67 := by rw [dist_comm, hbc]
  have hdb : dist d b = 119 := by rw [dist_comm, hbd]
  have hdc : dist d c = 67 := by rw [dist_comm, hcd]
  simp only [hab, hac, had, hbc, hbd, hcd, hcb, hdb, hdc, dist_self] at h
  norm_num at h

/-- The 13-point table is not the distance table of any planar configuration. -/
theorem not_realizable_in_plane :
    ¬ ∃ p : Fin 13 → ℝ², ∀ i j, dist (p i) (p j) = (distanceTable i j : ℝ) := by
  rintro ⟨p, hp⟩
  apply impossible_thirteen_distances (p 0) (p 1) (p 2) (p 3)
  · simpa [distanceTable] using hp 0 1
  · simpa [distanceTable] using hp 0 2
  · simpa [distanceTable] using hp 0 3
  · simpa [distanceTable] using hp 1 2
  · simpa [distanceTable] using hp 1 3
  · simpa [distanceTable] using hp 2 3


/-- The five chord crossings actually used to rule out the selected graph. -/
def CriticalCrossings (p : Fin 13 → ℝ²) : Prop :=
  (∃ x, Sbtw ℝ (p 0) x (p 8) ∧ Sbtw ℝ (p 1) x (p 11)) ∧
  (∃ x, Sbtw ℝ (p 0) x (p 8) ∧ Sbtw ℝ (p 3) x (p 11)) ∧
  (∃ x, Sbtw ℝ (p 3) x (p 5) ∧ Sbtw ℝ (p 4) x (p 8)) ∧
  (∃ x, Sbtw ℝ (p 4) x (p 10) ∧ Sbtw ℝ (p 9) x (p 11)) ∧
  (∃ x, Sbtw ℝ (p 3) x (p 8) ∧ Sbtw ℝ (p 4) x (p 11))

/-- The selected equal-radius witness graph of the 13-point relaxed metric
cannot be realized when only these five diagonal-crossing relations hold,
even if all nonselected edge lengths are allowed to vary. -/
theorem selection_graph_not_realizable_with_critical_crossings :
    ¬ ∃ (p : Fin 13 → ℝ²) (R : Fin 13 → ℝ), Function.Injective p ∧
      ConvexIndep (Set.range p) ∧ CriticalCrossings p ∧
      ∀ i j, distanceTable i j = witnessRadius i → dist (p i) (p j) = R i := by
  rintro ⟨p, R, hinj, hA, ⟨⟨x1, hx1, hy1⟩, ⟨x2, hx2, hy2⟩,
    ⟨x3, hx3, hy3⟩, ⟨x4, hx4, hy4⟩, ⟨x5, hx5, hy5⟩⟩, hsel⟩
  have e03 : dist (p 0) (p 3) = R 0 := hsel 0 3 (by decide)
  have e04 : dist (p 0) (p 4) = R 0 := hsel 0 4 (by decide)
  have e08 : dist (p 0) (p 8) = R 0 := hsel 0 8 (by decide)
  have e011 : dist (p 0) (p 11) = R 0 := hsel 0 11 (by decide)
  have e01 : dist (p 0) (p 1) = R 1 := by simpa only [dist_comm] using hsel 1 0 (by decide)
  have e13 : dist (p 1) (p 3) = R 1 := hsel 1 3 (by decide)
  have e19 : dist (p 1) (p 9) = R 1 := hsel 1 9 (by decide)
  have e31 : dist (p 1) (p 3) = R 3 := by simpa only [dist_comm] using hsel 3 1 (by decide)
  have e35 : dist (p 3) (p 5) = R 3 := hsel 3 5 (by decide)
  have e38 : dist (p 3) (p 8) = R 3 := hsel 3 8 (by decide)
  have e43 : dist (p 3) (p 4) = R 4 := by simpa only [dist_comm] using hsel 4 3 (by decide)
  have e410 : dist (p 4) (p 10) = R 4 := hsel 4 10 (by decide)
  have e53 : dist (p 3) (p 5) = R 5 := by simpa only [dist_comm] using hsel 5 3 (by decide)
  have e58 : dist (p 5) (p 8) = R 5 := hsel 5 8 (by decide)
  have e91 : dist (p 1) (p 9) = R 9 := by simpa only [dist_comm] using hsel 9 1 (by decide)
  have e911 : dist (p 9) (p 11) = R 9 := hsel 9 11 (by decide)
  have e109 : dist (p 9) (p 10) = R 10 := by simpa only [dist_comm] using hsel 10 9 (by decide)
  have e1011 : dist (p 10) (p 11) = R 10 := hsel 10 11 (by decide)
  have e110 : dist (p 0) (p 11) = R 11 := by simpa only [dist_comm] using hsel 11 0 (by decide)
  have e111 : dist (p 1) (p 11) = R 11 := by simpa only [dist_comm] using hsel 11 1 (by decide)
  have e118 : dist (p 8) (p 11) = R 11 := by simpa only [dist_comm] using hsel 11 8 (by decide)
  have h1 := (crossing_sums_of_chords hinj hA (a := 0) (b := 1) (c := 8) (d := 11)
    (by decide) (by decide) (by decide) hx1 hy1).1
  have h2 := (crossing_sums_of_chords hinj hA (a := 0) (b := 3) (c := 8) (d := 11)
    (by decide) (by decide) (by decide) hx2 hy2).1
  have h3 := (crossing_sums_of_chords hinj hA (a := 3) (b := 4) (c := 5) (d := 8)
    (by decide) (by decide) (by decide) hx3 hy3).1
  have h4 := (crossing_sums_of_chords hinj hA (a := 4) (b := 9) (c := 10) (d := 11)
    (by decide) (by decide) (by decide) hx4 hy4).2
  have ht1 := dist_triangle (p 3) (p 4) (p 8)
  have ht2 := dist_triangle (p 4) (p 10) (p 11)
  have hshort : dist (p 3) (p 8) < dist (p 8) (p 11) := by linarith
  have hlong : dist (p 8) (p 11) ≤ dist (p 11) (p 3) := by
    have h := dist_comm (p 3) (p 11)
    linarith
  have hsum : dist (p 4) (p 11) < dist (p 3) (p 4) + dist (p 4) (p 8) := by
    linarith
  have hpt := ptolemy_sum_strict_bound e03 e04 e08 e011 hx5 hy5 hshort hlong
  linarith
/-- In particular, the selected graph cannot be realized in its
original strict cyclic order. -/
theorem selection_graph_not_realizable_in_cyclic_order :
    ¬ ∃ (p : Fin 13 → ℝ²) (R : Fin 13 → ℝ), Function.Injective p ∧
      ConvexIndep (Set.range p) ∧ StrictCyclicCrossings p ∧
      ∀ i j, distanceTable i j = witnessRadius i → dist (p i) (p j) = R i := by
  rintro ⟨p, R, hinj, hA, hcross, hsel⟩
  apply selection_graph_not_realizable_with_critical_crossings
  refine ⟨p, R, hinj, hA, ?_, hsel⟩
  exact ⟨hcross 0 1 8 11 (by decide) (by decide) (by decide),
    hcross 0 3 8 11 (by decide) (by decide) (by decide),
    hcross 3 4 5 8 (by decide) (by decide) (by decide),
    hcross 4 9 10 11 (by decide) (by decide) (by decide),
    hcross 3 4 8 11 (by decide) (by decide) (by decide)⟩

end RelaxedThirteen

end Erdos97.GeometryWork
