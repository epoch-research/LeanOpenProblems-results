import Submission.FixedChord

/-!
# Unit circles hit by displacement–point keys

A key `(d, r)` prescribes the displacement of an ordered chord and a point on
its circle. An offset `u` from the first endpoint to the center turns the key
into a template. The chord endpoints then lie on the unit circles centered at
`r - u` and `r - u + d`, respectively.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.WitnessKeys

noncomputable section

/-- Unit circles hit by an ordered chord in `P` and a key for that chord. The
third point `r` need not be in `P` or distinct from the endpoints. -/
def hit (J : Finset (ℝ² × ℝ²)) (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p ∈ s ∧ q ∈ s ∧ ∃ r ∈ s, (q - p, r) ∈ J}

@[simp] theorem mem_hit {J : Finset (ℝ² × ℝ²)} {P : Finset ℝ²} {s : Sphere ℝ²} :
    s ∈ hit J P ↔ s.radius = 1 ∧ ∃ p ∈ P, ∃ q ∈ P,
      p ≠ q ∧ p ∈ s ∧ q ∈ s ∧ ∃ r ∈ s, (q - p, r) ∈ J := Iff.rfl

/-- A chord displacement, a point on the circle, and an offset to its center. -/
@[ext] structure Template where
  d : ℝ²
  r : ℝ²
  u : ℝ²
  deriving DecidableEq

/-- Center of the support circle for the first endpoint. -/
def Template.source (t : Template) : ℝ² := t.r - t.u

/-- Center of the support circle for the second endpoint. -/
def Template.target (t : Template) : ℝ² := t.source + t.d

/-- Testing the source endpoint against its support circle is the same as testing
`r` against the circle centered at `p + u`. -/
theorem Template.dist_source (t : Template) (p : ℝ²) :
    dist p t.source = dist (p + t.u) t.r := dist_sub_eq_dist_add_right ..

/-- Translating both the source endpoint and its support center by `d` preserves distance. -/
theorem Template.dist_target (t : Template) (p : ℝ²) :
    dist (p + t.d) t.target = dist p t.source := dist_add_right ..

private def offsetSet (d : ℝ²) : Set ℝ² := {u | d ≠ 0 ∧ ‖u‖ = 1 ∧ ‖u - d‖ = 1}

private theorem offsetSet_bound (d : ℝ²) : (offsetSet d).Finite ∧ (offsetSet d).ncard ≤ 2 := by
  apply (Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp
  by_cases hd : d = 0
  · simp [offsetSet, hd]
  let a : Sphere ℝ² := ⟨0, 1⟩
  let b : Sphere ℝ² := ⟨d, 1⟩
  have hab : a ≠ b := fun h ↦ hd (congrArg Sphere.center h.symm)
  refine (Set.encard_mono ?_).trans (sphere_inter_encard_le_two hab)
  intro u hu
  change dist u 0 = 1 ∧ dist u d = 1
  simpa only [dist_eq_norm, sub_zero] using hu.2

private def offsets (d : ℝ²) : Finset ℝ² := (offsetSet_bound d).1.toFinset

private theorem mem_offsets {d u : ℝ²} : u ∈ offsets d ↔ d ≠ 0 ∧ ‖u‖ = 1 ∧ ‖u - d‖ = 1 :=
  (offsetSet_bound d).1.mem_toFinset

private theorem card_offsets_le_two (d : ℝ²) : (offsets d).card ≤ 2 :=
  (Set.ncard_eq_toFinset_card _ (offsetSet_bound d).1).symm.trans_le (offsetSet_bound d).2

/-- All templates with key in `J` and an offset consistent with both unit distances. -/
def templates (J : Finset (ℝ² × ℝ²)) : Finset Template :=
  J.biUnion fun k ↦ (offsets k.1).image (Template.mk k.1 k.2)

@[simp] theorem mem_templates {J : Finset (ℝ² × ℝ²)} {t : Template} :
    t ∈ templates J ↔ (t.d, t.r) ∈ J ∧ t.d ≠ 0 ∧ ‖t.u‖ = 1 ∧ ‖t.u - t.d‖ = 1 := by
  constructor
  · intro ht
    obtain ⟨k, hk, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hk, mem_offsets.mp hu⟩
  · rintro ⟨hk, hu⟩
    exact Finset.mem_biUnion.mpr ⟨(t.d, t.r), hk,
      Finset.mem_image.mpr ⟨t.u, mem_offsets.mpr hu, rfl⟩⟩

/-- There are at most two offsets for each key. -/
theorem card_templates_le (J : Finset (ℝ² × ℝ²)) : (templates J).card ≤ 2 * J.card := calc
  _ ≤ ∑ k ∈ J, ((offsets k.1).image (Template.mk k.1 k.2)).card := Finset.card_biUnion_le
  _ ≤ ∑ _k ∈ J, 2 :=
    Finset.sum_le_sum fun k _ ↦ Finset.card_image_le.trans (card_offsets_le_two k.1)
  _ = _ := by simp [Nat.mul_comm]

/-- The two support centers determine `d = B - A` and leave only the choice of
an admissible `u`: the third point must then be `A + u`. -/
theorem card_templates_fiber_le_two (J : Finset (ℝ² × ℝ²)) (A B : ℝ²) :
    ((templates J).filter fun t ↦ t.source = A ∧ t.target = B).card ≤ 2 := by
  let make (u : ℝ²) : Template := ⟨B - A, A + u, u⟩
  have hsub : ((templates J).filter fun t ↦ t.source = A ∧ t.target = B) ⊆
      (offsets (B - A)).image make := by
    intro t ht
    obtain ⟨ht, hA, hB⟩ := Finset.mem_filter.mp ht
    have hd : B - A = t.d := by rw [← hA, ← hB, Template.target]; abel
    have hr : A + t.u = t.r := by rw [← hA, Template.source, sub_add_cancel]
    refine Finset.mem_image.mpr ⟨t.u, ?_, ?_⟩
    · rw [hd, mem_offsets]
      exact (mem_templates.mp ht).2
    · simp only [make, hd, hr]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_offsets_le_two _))

/-- Points of `P` on the unit circle centered at `x`. -/
def neighbors (P : Finset ℝ²) (x : ℝ²) : Finset ℝ² := P.filter fun p ↦ dist p x = 1

@[simp] theorem mem_neighbors {P : Finset ℝ²} {p x : ℝ²} :
    p ∈ neighbors P x ↔ p ∈ P ∧ dist p x = 1 := Finset.mem_filter

theorem neighbors_subset (P : Finset ℝ²) (x : ℝ²) : neighbors P x ⊆ P := Finset.filter_subset ..

/-- Distinct support circles share at most two neighbors. -/
theorem card_neighbors_inter_le_two (P : Finset ℝ²) {x y : ℝ²} (hxy : x ≠ y) :
    (neighbors P x ∩ neighbors P y).card ≤ 2 := by
  simpa only [neighbors, Finset.filter_and] using FixedChord.commonNeighbors_card_le_two P hxy 1 1

private def starts (P : Finset ℝ²) (t : Template) : Finset ℝ² :=
  (neighbors P t.source).filter fun p ↦ p + t.d ∈ P

/-- Circles reconstructed from a source endpoint of a template for which the
translated target endpoint also lies in `P`. -/
def templateCircles (P : Finset ℝ²) (t : Template) : Finset (Sphere ℝ²) := by
  classical
  exact (starts P t).image fun p ↦ ⟨p + t.u, 1⟩

@[simp] theorem mem_templateCircles {P : Finset ℝ²} {t : Template} {s : Sphere ℝ²} :
    s ∈ templateCircles P t ↔ ∃ p ∈ neighbors P t.source,
      p + t.d ∈ P ∧ (⟨p + t.u, 1⟩ : Sphere ℝ²) = s := by
  classical
  simp only [templateCircles, starts, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Each source endpoint produces just one circle. Translation by `d` also
injects the eligible source endpoints into the target neighbors. -/
theorem card_templateCircles_le_min (P : Finset ℝ²) (t : Template) :
    (templateCircles P t).card ≤ min (neighbors P t.source).card (neighbors P t.target).card := by
  classical
  unfold templateCircles
  refine Finset.card_image_le.trans (le_min (Finset.card_filter_le ..) ?_)
  refine Finset.card_le_card_of_injOn (· + t.d) ?_ (add_left_injective t.d).injOn
  intro p hp
  obtain ⟨hpA, hq⟩ := Finset.mem_filter.mp hp
  exact mem_neighbors.mpr ⟨hq, (t.dist_target p).trans (mem_neighbors.mp hpA).2⟩

/-- Exactly the hit circles are reconstructed by at least one admissible template. -/
theorem hit_eq_biUnion (J : Finset (ℝ² × ℝ²)) (P : Finset ℝ²) :
    hit J P = ⋃ t ∈ templates J, (templateCircles P t : Set (Sphere ℝ²)) := by
  ext s
  constructor
  · rintro ⟨hρ, p, hp, q, hq, hpq, hps, hqs, r, hrs, hkey⟩
    let t : Template := ⟨q - p, r, s.center - p⟩
    have hunit (x : ℝ²) (hx : x ∈ s) : ‖s.center - x‖ = 1 := by
      rw [← dist_eq_norm]
      exact (mem_sphere'.mp hx).trans hρ
    have ht : t ∈ templates J := by
      refine mem_templates.mpr ⟨hkey, sub_ne_zero.mpr hpq.symm, hunit p hps, ?_⟩
      simpa only [t, sub_sub_sub_cancel_right] using hunit q hqs
    have hc : p + t.u = s.center := by dsimp [t]; abel
    have hd : p + t.d = q := by dsimp [t]; abel
    have hpA : dist p t.source = 1 := by
      rw [t.dist_source, hc]
      exact (mem_sphere'.mp hrs).trans hρ
    exact Set.mem_iUnion₂.mpr ⟨t, ht, mem_templateCircles.mpr
      ⟨p, mem_neighbors.mpr ⟨hp, hpA⟩, by rwa [hd], Sphere.ext hc hρ.symm⟩⟩
  · intro hs
    obtain ⟨t, ht, hs⟩ := Set.mem_iUnion₂.mp hs
    obtain ⟨p, hpA, hq, rfl⟩ := mem_templateCircles.mp hs
    obtain ⟨hp, hA⟩ := mem_neighbors.mp hpA
    obtain ⟨hkey, hd, hu, hud⟩ := mem_templates.mp ht
    refine ⟨rfl, p, hp, p + t.d, hq, fun h ↦ hd (left_eq_add.mp h), ?_, ?_, t.r, ?_, ?_⟩
    · apply mem_sphere'.mpr
      simpa only [Sphere.mk_center, Sphere.mk_radius, dist_eq_norm, add_sub_cancel_left] using hu
    · apply mem_sphere'.mpr
      simpa only [Sphere.mk_center, Sphere.mk_radius, dist_eq_norm, add_sub_add_left_eq_sub]
        using hud
    · exact mem_sphere'.mpr ((t.dist_source p).symm.trans hA)
    · simpa only [add_sub_cancel_left] using hkey

theorem hit_finite (J : Finset (ℝ² × ℝ²)) (P : Finset ℝ²) : (hit J P).Finite := by
  rw [hit_eq_biUnion]
  exact (templates J).finite_toSet.biUnion fun t _ ↦ (templateCircles P t).finite_toSet

/-- Charge each hit circle to its template, paying at most the smaller of the
two endpoint support sizes on each template. -/
theorem hit_ncard_le_sum_min (J : Finset (ℝ² × ℝ²)) (P : Finset ℝ²) :
    (hit J P).ncard ≤
      ∑ t ∈ templates J, min (neighbors P t.source).card (neighbors P t.target).card := by
  rw [hit_eq_biUnion]
  refine ((templates J).set_ncard_biUnion_le _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  exact (Set.ncard_coe_finset _).trans_le (card_templateCircles_le_min P t)

end

end Erdos104.WitnessKeys
