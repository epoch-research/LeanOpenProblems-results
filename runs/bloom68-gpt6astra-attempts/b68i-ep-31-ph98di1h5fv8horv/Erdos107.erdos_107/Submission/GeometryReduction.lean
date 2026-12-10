import FormalConjecturesUtil

/-!
Elementary geometric facts and a conditional reduction for Erdős Problem 107.

`HalfSubsetProperty` and `LowerBoundWitnesses` below are explicit hypotheses,
not asserted theorems. In particular this file does not claim the missing
universal half-subset assertion.
-/

open EuclideanGeometry

namespace Erdos107.Geometry

lemma convexIndependent_of_affineIndependent {ι : Type*} {p : ι → ℝ²}
    (hp : AffineIndependent ℝ p) : ConvexIndependent ℝ p := by
  intro s i hi
  exact (hp.mem_affineSpan_iff i s).mp (convexHull_subset_affineSpan _ hi)

lemma convexIndep_of_affineIndependent {ι : Type*} {p : ι → ℝ²}
    (hp : AffineIndependent ℝ p) : ConvexIndep (Set.range p) := by
  exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp
    (convexIndependent_of_affineIndependent hp).range

lemma convexIndep_triangle {a b c : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    ConvexIndep ({a, b, c} : Set ℝ²) := by
  have h' : AffineIndependent ℝ ![a, b, c] :=
    affineIndependent_iff_not_collinear_set.mpr h
  convert convexIndep_of_affineIndependent h' using 1
  ext x
  simp [Matrix.range_cons, Matrix.range_empty]
  tauto

/-- Convex independence is inherited by subsets. -/
lemma convexIndep_mono {s t : Set ℝ²} (hst : s ⊆ t) (ht : ConvexIndep t) :
    ConvexIndep s := by
  intro x hx hmem
  apply ht x (hst hx)
  exact convexHull_mono (show s \ {x} ⊆ t \ {x} from fun y hy ↦ ⟨hst hy.1, hy.2⟩) hmem

/-- Carathéodory's theorem gives a non-convexly-independent subset of at most
four points whenever a finite planar set is not convexly independent. -/
theorem exists_small_nonConvexIndep {s : Finset ℝ²} (hs : ¬ ConvexIndep (s : Set ℝ²)) :
    ∃ t : Finset ℝ², t ⊆ s ∧ t.card ≤ 4 ∧ ¬ ConvexIndep (t : Set ℝ²) := by
  classical
  obtain ⟨x, hx, hmem⟩ : ∃ x ∈ (s : Set ℝ²), x ∈ convexHull ℝ ((s : Set ℝ²) \ {x}) := by
    simpa only [ConvexIndep, not_forall, not_not, exists_prop] using hs
  rw [convexHull_eq_union] at hmem
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨t, hts, haff, hxt⟩ := hmem
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → ℝ²))) ≤ 2 := by
    calc
      _ ≤ Module.finrank ℝ ℝ² := Submodule.finrank_le _
      _ = 2 := finrank_euclideanSpace_fin
  have htcard : t.card ≤ 3 := by
    simpa only [Fintype.card_coe] using
      haff.card_le_finrank_succ.trans (Nat.add_le_add_right hdim 1)
  refine ⟨insert x t, ?_, ?_, ?_⟩
  · refine Finset.insert_subset_iff.mpr ⟨hx, ?_⟩
    exact fun y hy ↦ (hts hy).1
  · exact (Finset.card_insert_le _ _).trans (by omega)
  · intro hc
    apply hc x (by simp)
    apply convexHull_mono ?_ hxt
    intro y hy
    exact ⟨by simp [hy], (hts hy).2⟩

/-- A finite planar set is convexly independent precisely when each of its
subsets of at most four points is convexly independent. -/
theorem convexIndep_iff_small_subsets (s : Finset ℝ²) :
    ConvexIndep (s : Set ℝ²) ↔
    ∀ t : Finset ℝ², t ⊆ s → t.card ≤ 4 → ConvexIndep (t : Set ℝ²) := by
  constructor
  · intro hs t hts _
    exact convexIndep_mono (by simpa using hts) hs
  · intro h
    by_contra hs
    obtain ⟨t, hts, htcard, ht⟩ := exists_small_nonConvexIndep hs
    exact ht (h t hts htcard)

/-- For a set with at least four points, it is enough to test four-element
subsets. No general-position assumption is needed for this criterion. -/
theorem convexIndep_iff_four_subsets {s : Finset ℝ²} (hs : 4 ≤ s.card) :
    ConvexIndep (s : Set ℝ²) ↔
    ∀ t : Finset ℝ², t ⊆ s → t.card = 4 → ConvexIndep (t : Set ℝ²) := by
  constructor
  · intro hc t hts _
    exact convexIndep_mono (by simpa using hts) hc
  · intro h
    by_contra hc
    obtain ⟨t, hts, htcard, ht⟩ := exists_small_nonConvexIndep hc
    obtain ⟨u, htu, hus, hucard⟩ := Finset.exists_subsuperset_card_eq hts htcard hs
    exact ht (convexIndep_mono (by simpa using htu) (h u hus hucard))

lemma hasConvexNGon_card_le {n : ℕ} {pts : Finset ℝ²}
    (h : HasConvexNGon n pts) : n ≤ pts.card := by
  obtain ⟨s, hs, hsub, _⟩ := h
  rw [← hs]
  exact Finset.card_le_card (by simpa using hsub)

/-- The finite four-point formulation of an n-gon, for n at least four. -/
theorem hasConvexNGon_iff_four_subsets {n : ℕ} (hn : 4 ≤ n) (pts : Finset ℝ²) :
    HasConvexNGon n pts ↔
    ∃ s : Finset ℝ², s.card = n ∧ s ⊆ pts ∧
      ∀ t : Finset ℝ², t ⊆ s → t.card = 4 → ConvexIndep (t : Set ℝ²) := by
  constructor
  · rintro ⟨s, hs, hsub, hc⟩
    refine ⟨s, hs, by simpa using hsub, ?_⟩
    exact (convexIndep_iff_four_subsets (hs.symm ▸ hn)).mp hc
  · rintro ⟨s, hs, hsub, hc⟩
    refine ⟨s, hs, by simpa using hsub, ?_⟩
    exact (convexIndep_iff_four_subsets (hs.symm ▸ hn)).mpr hc

/-- Exact nonexistence certificates can give one nonconvex four-subset for
 each candidate n-subset. -/
theorem not_hasConvexNGon_iff_four_witnesses {n : ℕ} (hn : 4 ≤ n)
    (pts : Finset ℝ²) :
    ¬ HasConvexNGon n pts ↔
    ∀ s : Finset ℝ², s.card = n → s ⊆ pts →
      ∃ t : Finset ℝ², t ⊆ s ∧ t.card = 4 ∧ ¬ ConvexIndep (t : Set ℝ²) := by
  rw [hasConvexNGon_iff_four_subsets hn]
  simp only [not_exists, not_and, not_forall, exists_prop]

lemma hasConvexNGon_mono {n : ℕ} {P Q : Set ℝ²}
    (hPQ : P ⊆ Q) (h : HasConvexNGon n P) : HasConvexNGon n Q := by
  obtain ⟨s, hs, hsub, hc⟩ := h
  exact ⟨s, hs, hsub.trans hPQ, hc⟩

lemma nonTrilinear_mono {P Q : Set ℝ²} (hPQ : P ⊆ Q)
    (h : NonTrilinear Q) : NonTrilinear P :=
  Set.Triplewise.mono hPQ h

lemma hasConvexNGon_three {pts : Finset ℝ²} (hcard : 3 ≤ pts.card)
    (h : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon 3 pts := by
  classical
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < pts.card by omega)
  refine ⟨{a, b, c}, ?_, ?_, ?_⟩
  · simp [hab, hac, hbc]
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using
      convexIndep_triangle (h ha hb hc hab hbc hac)

lemma hasConvexNGon_three_iff {pts : Finset ℝ²}
    (h : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon 3 pts ↔ 3 ≤ pts.card :=
  ⟨hasConvexNGon_card_le, fun hc ↦ hasConvexNGon_three hc h⟩

lemma two_point_counterexample : ∃ pts : Finset ℝ²,
    pts.card = 2 ∧ NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon 3 pts := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne ℝ²
  have hc : ({a, b} : Finset ℝ²).card = 2 := by simp [hab]
  refine ⟨{a, b}, hc, ?_, ?_⟩
  · simpa only [NonTrilinear, Finset.coe_insert, Finset.coe_singleton] using Set.triplewise_pair
      (fun x y z : ℝ² ↦ ¬ Collinear ℝ {x, y, z}) (x := a) (y := b)
  · intro h
    have := hasConvexNGon_card_le h
    omega

/-- The unresolved half-subset assertion, stated as an explicit proposition.
The complement is not required to avoid a polygon. -/
def HalfSubsetProperty : Prop :=
  ∀ n ≥ 3, ∀ pts : Finset ℝ²,
    NonTrilinear (pts : Set ℝ²) → ¬ HasConvexNGon (n + 1) pts →
    ∃ s : Finset ℝ², s ⊆ pts ∧ pts.card ≤ 2 * s.card ∧ ¬ HasConvexNGon n s

/-- The geometric lower-bound witnesses needed for the conjectured equality. -/
def LowerBoundWitnesses : Prop :=
  ∀ n ≥ 3, ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧
    NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n pts

/-- The half-subset assertion would imply the exact proposed upper bound.
No half-subset assertion is assumed implicitly or proved by this theorem. -/
theorem cardinal_bound_of_halfSubset (hh : HalfSubsetProperty) :
    ∀ n ≥ 3, ∀ pts : Finset ℝ²,
      NonTrilinear (pts : Set ℝ²) → ¬ HasConvexNGon n pts →
      pts.card ≤ 2 ^ (n - 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      intro pts hgen havoid
      have hc : pts.card ≤ 2 := by
        by_contra hc
        exact havoid (hasConvexNGon_three (by omega) hgen)
      simpa using hc
  | succ n hn ih =>
      intro pts hgen havoid
      obtain ⟨s, hsub, hsize, hs⟩ := hh n hn pts hgen havoid
      have hg : NonTrilinear (s : Set ℝ²) :=
        nonTrilinear_mono (by simpa using hsub) hgen
      have hc := ih s hg hs
      calc
        pts.card ≤ 2 * s.card := hsize
        _ ≤ 2 * 2 ^ (n - 2) := Nat.mul_le_mul_left _ hc
        _ = 2 ^ ((n + 1) - 2) := by
          rw [show (n + 1) - 2 = (n - 2) + 1 by omega, pow_succ]
          omega

/-- Conditional forcing of an n-gon at the conjectured threshold. -/
theorem threshold_of_halfSubset (hh : HalfSubsetProperty) {n : ℕ} (hn : 3 ≤ n)
    (pts : Finset ℝ²) (hcard : pts.card = 2 ^ (n - 2) + 1)
    (hgen : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon n pts := by
  by_contra havoid
  have hc := cardinal_bound_of_halfSubset hh n hn pts hgen havoid
  omega

end Erdos107.Geometry
