import FormalConjecturesUtil

/-!
# Finite generalized-circle covers

Purely geometric reduction in the Euclidean plane. A maximal subset with no
collinear triple and no cospherical quadruple generates a cover by singletons,
pair-generated lines, and triple-generated circles. No distance-arithmetic
hypothesis is needed, and no existence assertion about large configurations is
made here.
-/

namespace GeneralizedCircleCover

open EuclideanGeometry

/-- The plane with its Euclidean metric. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- No three distinct points on a line and no four distinct points on a circle. -/
def Good (S : Set Plane) : Prop :=
  NonTrilinear S ∧ ∀ Q : Set Plane, Q ⊆ S → Q.ncard = 4 → ¬ Cospherical Q

/-- A set contained in a line or in a circle; empty sets and singletons are allowed. -/
def GeneralizedCircle (A : Set Plane) : Prop :=
  Collinear ℝ A ∨ Cospherical A

/-- General position is inherited by subsets. -/
theorem Good.mono {S T : Set Plane} (hS : Good S) (hTS : T ⊆ S) : Good T :=
  ⟨Set.Triplewise.mono hTS hS.1, fun Q hQ hcard => hS.2 Q (hQ.trans hTS) hcard⟩

/-- The empty set is in general position. -/
theorem good_empty : Good (∅ : Set Plane) := by
  refine ⟨Set.triplewise_empty _, ?_⟩
  intro Q hQ hcard
  have hQempty : Q = ∅ := Set.subset_empty_iff.mp hQ
  simp [hQempty] at hcard

/-- Generalized circles are closed under taking subsets. -/
theorem GeneralizedCircle.mono {A B : Set Plane} (hB : GeneralizedCircle B)
    (hAB : A ⊆ B) : GeneralizedCircle A := by
  rcases hB with hB | hB
  · exact Or.inl (hB.subset hAB)
  · exact Or.inr (hB.subset hAB)

/-- Every singleton is a generalized circle. -/
theorem generalizedCircle_singleton (a : Plane) : GeneralizedCircle ({a} : Set Plane) :=
  Or.inl (collinear_singleton ℝ a)

/-- A non-trilinear set has at most two points in any collinear set.
The statement with `ncard` does not itself require finiteness. -/
theorem ncard_inter_collinear_le_two {S A : Set Plane} (hS : NonTrilinear S)
    (hA : Collinear ℝ A) : (S ∩ A).ncard ≤ 2 := by
  by_contra h
  obtain ⟨Q, hQ, hcard⟩ := Set.exists_subset_card_eq (s := S ∩ A) (n := 3) (by omega)
  have hnot := (Set.triplewise_set_pred_iff
    (P := fun Q : Set Plane => ¬ Collinear ℝ Q)).mp hS Q
      (hQ.trans Set.inter_subset_left) hcard
  exact hnot (hA.subset (hQ.trans Set.inter_subset_right))

/-- A good set has at most three points in any cospherical set. -/
theorem ncard_inter_cospherical_le_three {S A : Set Plane} (hS : Good S)
    (hA : Cospherical A) : (S ∩ A).ncard ≤ 3 := by
  by_contra h
  obtain ⟨Q, hQ, hcard⟩ := Set.exists_subset_card_eq (s := S ∩ A) (n := 4) (by omega)
  exact hS.2 Q (hQ.trans Set.inter_subset_left) hcard
    (hA.subset (hQ.trans Set.inter_subset_right))

/-- A good set has at most three points in a generalized circle. -/
theorem ncard_inter_generalizedCircle_le_three {S A : Set Plane} (hS : Good S)
    (hA : GeneralizedCircle A) : (S ∩ A).ncard ≤ 3 := by
  rcases hA with hA | hA
  · exact (ncard_inter_collinear_le_two hS.1 hA).trans (by decide)
  · exact ncard_inter_cospherical_le_three hS hA

/-- For a finite non-trilinear set, a collinear intersection is finite and has size at most two. -/
theorem finite_inter_collinear {S A : Set Plane} (hfin : S.Finite)
    (hS : NonTrilinear S) (hA : Collinear ℝ A) :
    (S ∩ A).Finite ∧ (S ∩ A).ncard ≤ 2 :=
  ⟨hfin.subset Set.inter_subset_left, ncard_inter_collinear_le_two hS hA⟩

/-- For a finite good set the generalized-circle intersection is finite, of size at most three. -/
theorem finite_inter_generalizedCircle {S A : Set Plane} (hfin : S.Finite)
    (hS : Good S) (hA : GeneralizedCircle A) :
    (S ∩ A).Finite ∧ (S ∩ A).ncard ≤ 3 :=
  ⟨hfin.subset Set.inter_subset_left, ncard_inter_generalizedCircle_le_three hS hA⟩

/-- Three noncollinear points determine a unique circle in the Euclidean plane.
Uniqueness is for the bundled center and radius, not just the point set. -/
theorem existsUnique_sphere_of_not_collinear {a b c : Plane}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    ∃! C : Sphere Plane, ({a, b, c} : Set Plane) ⊆ (C : Set Plane) := by
  let t : Affine.Triangle ℝ Plane :=
    ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr h⟩
  have hrange : Set.range t.points = ({a, b, c} : Set Plane) := by
    ext p
    simp [t, Matrix.range_cons, Matrix.range_empty]
    tauto
  have hspan : affineSpan ℝ (Set.range t.points) = ⊤ :=
    t.span_eq_top finrank_euclideanSpace_fin
  refine ⟨t.circumsphere, ?_, ?_⟩
  · simpa only [hrange] using t.circumsphere_unique_dist_eq.1.2
  · intro C hC
    apply t.circumsphere_unique_dist_eq.2 C
    refine ⟨?_, ?_⟩
    · rw [hspan]
      exact AffineSubspace.mem_top ℝ Plane C.center
    · simpa only [hrange] using hC

/-- The canonical circle through a noncollinear triple, and the empty set for a
collinear (in particular repeated) triple. -/
noncomputable def circleThrough (a b c : Plane) : Set Plane := by
  classical
  exact if h : ¬ Collinear ℝ ({a, b, c} : Set Plane) then
    ((existsUnique_sphere_of_not_collinear h).choose : Set Plane)
  else ∅

/-- The canonical circle is always cospherical, including the degenerate empty case. -/
theorem circleThrough_cospherical (a b c : Plane) : Cospherical (circleThrough a b c) := by
  classical
  unfold circleThrough
  split
  · exact Sphere.cospherical _
  · exact cospherical_empty

/-- A noncollinear triple lies on its canonical circle. -/
theorem triple_subset_circleThrough {a b c : Plane}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    ({a, b, c} : Set Plane) ⊆ circleThrough a b c := by
  classical
  simpa only [circleThrough, dif_pos h] using
    (existsUnique_sphere_of_not_collinear h).choose_spec.1

/-- Every cospherical set containing a noncollinear triple lies in its canonical circle. -/
theorem subset_circleThrough_of_cospherical {A : Set Plane} {a b c : Plane}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Plane)) (hA : Cospherical A)
    (habc : ({a, b, c} : Set Plane) ⊆ A) : A ⊆ circleThrough a b c := by
  classical
  obtain ⟨C, hC⟩ := cospherical_iff_exists_sphere.mp hA
  have hEq : C = (existsUnique_sphere_of_not_collinear h).choose :=
    (existsUnique_sphere_of_not_collinear h).choose_spec.2 C (habc.trans hC)
  simpa only [circleThrough, dif_pos h, ← hEq] using hC

/-- A fourth point cospherical with a noncollinear triple lies in its canonical circle. -/
theorem mem_circleThrough_of_cospherical {a b c x : Plane}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Plane))
    (hx : Cospherical ({a, b, c, x} : Set Plane)) : x ∈ circleThrough a b c := by
  apply subset_circleThrough_of_cospherical h hx ?_ (by simp)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
  tauto

/-- The canonical circle is exactly the fourth-point cosphericity locus of a
noncollinear triple. -/
theorem mem_circleThrough_iff_cospherical {a b c x : Plane}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    x ∈ circleThrough a b c ↔ Cospherical ({a, b, c, x} : Set Plane) := by
  constructor
  · intro hx
    apply (circleThrough_cospherical a b c).subset
    have habc := triple_subset_circleThrough h
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact habc (by simp)
    · exact habc (by simp)
    · exact habc (by simp)
    · exact hx
  · exact mem_circleThrough_of_cospherical h

/-- The affine line through a pair, reduced to a singleton if the points coincide. -/
def lineThrough (a b : Plane) : Set Plane :=
  (affineSpan ℝ ({a, b} : Set Plane) : Set Plane)

/-- Pair-generated lines are collinear even when the pair has a repeated point. -/
theorem lineThrough_collinear (a b : Plane) : Collinear ℝ (lineThrough a b) := by
  rw [lineThrough, collinear_iff_rank_le_one,
    ← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
  exact collinear_pair ℝ a b

/-- Failure to extend a good set is witnessed either by a line through two old
points or by the canonical circle through three noncollinear old points. -/
theorem obstruction_of_not_good_insert {T : Set Plane} {x : Plane}
    (hT : Good T) (hbad : ¬ Good (insert x T)) :
    (∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ x ∈ lineThrough a b) ∨
      (∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T,
        ¬ Collinear ℝ ({a, b, c} : Set Plane) ∧ x ∈ circleThrough a b c) := by
  classical
  have hthree : ∀ Q : Set Plane, Q ⊆ T → Q.ncard = 3 → ¬ Collinear ℝ Q :=
    (Set.triplewise_set_pred_iff (P := fun Q : Set Plane => ¬ Collinear ℝ Q)).mp hT.1
  by_cases htri : NonTrilinear (insert x T)
  · right
    have hcircle : ¬ ∀ Q : Set Plane, Q ⊆ insert x T → Q.ncard = 4 → ¬ Cospherical Q :=
      fun hh => hbad ⟨htri, hh⟩
    push Not at hcircle
    obtain ⟨Q, hQ, hcard, hcos⟩ := hcircle
    have hxQ : x ∈ Q := by
      by_contra hxQ
      apply hT.2 Q ?_ hcard hcos
      intro p hp
      rcases hQ hp with rfl | hpT
      · exact (hxQ hp).elim
      · exact hpT
    have hQT : Q \ {x} ⊆ T := by
      intro p hp
      rcases hQ hp.1 with rfl | hpT
      · exact (hp.2 rfl).elim
      · exact hpT
    have hcard' : (Q \ {x}).ncard = 3 := by
      rw [Set.ncard_sdiff_singleton_of_mem hxQ, hcard]
    obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Set.ncard_eq_three.mp hcard'
    have ha : a ∈ T := hQT (by rw [heq]; simp)
    have hb : b ∈ T := hQT (by rw [heq]; simp)
    have hc : c ∈ T := hQT (by rw [heq]; simp)
    have hnc : ¬ Collinear ℝ ({a, b, c} : Set Plane) := hT.1 ha hb hc hab hbc hac
    refine ⟨a, ha, b, hb, c, hc, hnc, ?_⟩
    apply subset_circleThrough_of_cospherical hnc hcos ?_ hxQ
    rw [← heq]
    exact Set.sdiff_subset
  · left
    have hnot : ¬ ∀ Q : Set Plane, Q ⊆ insert x T → Q.ncard = 3 → ¬ Collinear ℝ Q := by
      intro hh
      exact htri ((Set.triplewise_set_pred_iff
        (P := fun Q : Set Plane => ¬ Collinear ℝ Q)).mpr hh)
    push Not at hnot
    obtain ⟨Q, hQ, hcard, hcol⟩ := hnot
    have hxQ : x ∈ Q := by
      by_contra hxQ
      apply hthree Q ?_ hcard hcol
      intro p hp
      rcases hQ hp with rfl | hpT
      · exact (hxQ hp).elim
      · exact hpT
    have hQT : Q \ {x} ⊆ T := by
      intro p hp
      rcases hQ hp.1 with rfl | hpT
      · exact (hp.2 rfl).elim
      · exact hpT
    have hcard' : (Q \ {x}).ncard = 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem hxQ, hcard]
    obtain ⟨a, b, hab, heq⟩ := Set.ncard_eq_two.mp hcard'
    have ha : a ∈ Q \ {x} := by rw [heq]; simp
    have hb : b ∈ Q \ {x} := by rw [heq]; simp
    exact ⟨a, hQT ha, b, hQT hb, hab,
      hcol.mem_affineSpan_of_mem_of_ne ha.1 hb.1 hxQ hab⟩

/-- A finite set has an insertion-maximal good subset. -/
theorem exists_maximal_good_subset {S : Set Plane} (hfin : S.Finite) :
    ∃ T ⊆ S, Good T ∧ ∀ x ∈ S, x ∉ T → ¬ Good (insert x T) := by
  classical
  let G : Set (Set Plane) := {T | T ⊆ S ∧ Good T}
  have hGfin : G.Finite := hfin.powerset.subset (fun _ h => h.1)
  obtain ⟨T, hT, hmax⟩ := Set.exists_max_image G (fun U => U.ncard) hGfin
    ⟨∅, Set.empty_subset S, good_empty⟩
  refine ⟨T, hT.1, hT.2, ?_⟩
  intro x hx hxT hgood
  have hb := hmax (insert x T) ⟨Set.insert_subset hx hT.1, hgood⟩
  rw [Set.ncard_insert_of_notMem hxT (hfin.subset hT.1)] at hb
  omega

/-- The candidate family generated by a set: its singletons, its ordered pairs'
lines, and its ordered triples' canonical circles. Repetitions are harmless. -/
noncomputable def canonicalCover (T : Set Plane) : Set (Set Plane) :=
  (fun a : Plane => ({a} : Set Plane)) '' T ∪
    (fun p : Plane × Plane => lineThrough p.1 p.2) '' (T ×ˢ T) ∪
    (fun p : Plane × (Plane × Plane) => circleThrough p.1 p.2.1 p.2.2) ''
      (T ×ˢ (T ×ˢ T))

/-- Every member of the candidate family is a generalized circle. -/
theorem canonicalCover_generalizedCircle {T : Set Plane} {A : Set Plane}
    (hA : A ∈ canonicalCover T) : GeneralizedCircle A := by
  rcases hA with (⟨a, _, rfl⟩ | ⟨⟨a, b⟩, _, rfl⟩) | ⟨⟨a, b, c⟩, _, rfl⟩
  · exact generalizedCircle_singleton a
  · exact Or.inl (lineThrough_collinear a b)
  · exact Or.inr (circleThrough_cospherical a b c)

/-- A finite generating set produces a finite candidate family. -/
theorem canonicalCover_finite {T : Set Plane} (hfin : T.Finite) :
    (canonicalCover T).Finite :=
  ((hfin.image _).union ((hfin.prod hfin).image _)).union
    ((hfin.prod (hfin.prod hfin)).image _)

/-- Ordered tuples give the explicit cubic bound on the number of candidates. -/
theorem canonicalCover_ncard_le {T : Set Plane} (hfin : T.Finite) :
    (canonicalCover T).ncard ≤ T.ncard + T.ncard ^ 2 + T.ncard ^ 3 := by
  unfold canonicalCover
  refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (Set.ncard_union_le _ _).trans (add_le_add (Set.ncard_image_le hfin) ?_)
    simpa only [Set.ncard_prod, pow_two] using
      (Set.ncard_image_le (f := fun p : Plane × Plane => lineThrough p.1 p.2)
        (hfin.prod hfin))
  · calc
      _ ≤ (T ×ˢ (T ×ˢ T)).ncard := Set.ncard_image_le (hfin.prod (hfin.prod hfin))
      _ = T.ncard ^ 3 := by simp only [Set.ncard_prod]; ring

/-- Any insertion-maximal good subset generates a cover of the ambient set. -/
theorem subset_sUnion_canonicalCover_of_maximal {S T : Set Plane} (hT : Good T)
    (hmax : ∀ x ∈ S, x ∉ T → ¬ Good (insert x T)) :
    S ⊆ ⋃₀ canonicalCover T := by
  intro x hx
  by_cases hxT : x ∈ T
  · exact Set.mem_sUnion.mpr
      ⟨{x}, Or.inl (Or.inl ⟨x, hxT, rfl⟩), Set.mem_singleton x⟩
  · rcases obstruction_of_not_good_insert hT (hmax x hx hxT) with
      ⟨a, ha, b, hb, _, hline⟩ | ⟨a, ha, b, hb, c, hc, _, hcircle⟩
    · exact Set.mem_sUnion.mpr
        ⟨lineThrough a b, Or.inl (Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩), hline⟩
    · exact Set.mem_sUnion.mpr
        ⟨circleThrough a b c, Or.inr ⟨(a, b, c), ⟨ha, hb, hc⟩, rfl⟩, hcircle⟩

/-- Every finite set has a good subset whose singletons, lines, and circles cover it. -/
theorem exists_good_generating_cover {S : Set Plane} (hfin : S.Finite) :
    ∃ T ⊆ S, Good T ∧ S ⊆ ⋃₀ canonicalCover T := by
  obtain ⟨T, hTS, hT, hmax⟩ := exists_maximal_good_subset hfin
  exact ⟨T, hTS, hT, subset_sUnion_canonicalCover_of_maximal hT hmax⟩

/-- If all good subsets of a finite planar set have size at most `N`, the set is
covered by at most `N + N² + N³` generalized circles. This is a purely geometric
finite reduction, with no integral- or rational-distance hypothesis. -/
theorem exists_generalizedCircle_cover {S : Set Plane} (hfin : S.Finite) {N : ℕ}
    (hbound : ∀ T : Set Plane, T ⊆ S → Good T → T.ncard ≤ N) :
    ∃ C : Set (Set Plane), C.Finite ∧ C.ncard ≤ N + N ^ 2 + N ^ 3 ∧
      (∀ A ∈ C, GeneralizedCircle A) ∧ S ⊆ ⋃₀ C := by
  obtain ⟨T, hTS, hT, hcover⟩ := exists_good_generating_cover hfin
  have hTfin := hfin.subset hTS
  have hsize := hbound T hTS hT
  refine ⟨canonicalCover T, canonicalCover_finite hTfin, ?_,
    fun _ hA => canonicalCover_generalizedCircle hA, hcover⟩
  calc
    (canonicalCover T).ncard ≤ T.ncard + T.ncard ^ 2 + T.ncard ^ 3 :=
      canonicalCover_ncard_le hTfin
    _ ≤ N + N ^ 2 + N ^ 3 := by gcongr

/-- A finite family of generalized circles covers at most three points per member
of a set in general position. -/
theorem ncard_inter_sUnion_le_three_mul {S : Set Plane} (hS : Good S)
    {C : Set (Set Plane)} (hCfin : C.Finite) :
    (∀ A ∈ C, GeneralizedCircle A) → (S ∩ ⋃₀ C).ncard ≤ 3 * C.ncard := by
  induction C, hCfin using Set.Finite.induction_on with
  | empty => simp
  | @insert A C hAC hCfin ih =>
    intro hC
    rw [Set.sUnion_insert, Set.inter_union_distrib_left,
      Set.ncard_insert_of_notMem hAC hCfin]
    calc
      (S ∩ A ∪ S ∩ ⋃₀ C).ncard ≤ (S ∩ A).ncard + (S ∩ ⋃₀ C).ncard :=
        Set.ncard_union_le _ _
      _ ≤ 3 + 3 * C.ncard := add_le_add
        (ncard_inter_generalizedCircle_le_three hS (hC A (by simp)))
        (ih (fun B hB => hC B (Set.mem_insert_of_mem A hB)))
      _ = 3 * (C.ncard + 1) := by ring

/-- A good set covered by `k` generalized circles has cardinality at most `3k`. -/
theorem ncard_le_three_mul_of_cover {S : Set Plane} (hS : Good S)
    {C : Set (Set Plane)} (hCfin : C.Finite)
    (hC : ∀ A ∈ C, GeneralizedCircle A) (hcover : S ⊆ ⋃₀ C) :
    S.ncard ≤ 3 * C.ncard := by
  simpa only [Set.inter_eq_self_of_subset_left hcover] using
    ncard_inter_sUnion_le_three_mul hS hCfin hC

/-- Coverage by at most `N` sets, each contained in a line or a circle. -/
def CoveredBy (S : Set Plane) (N : ℕ) : Prop :=
  ∃ C : Set (Set Plane), C.Finite ∧ C.ncard ≤ N ∧
    (∀ A ∈ C, GeneralizedCircle A) ∧ S ⊆ ⋃₀ C

/-- The covering bound obtained from a bound on all good subsets. -/
theorem coveredBy_of_good_subsets_bounded {S : Set Plane} (hfin : S.Finite) {N : ℕ}
    (hbound : ∀ T : Set Plane, T ⊆ S → Good T → T.ncard ≤ N) :
    CoveredBy S (N + N ^ 2 + N ^ 3) :=
  exists_generalizedCircle_cover hfin hbound

/-- A good set covered by at most `N` generalized circles has size at most `3N`. -/
theorem ncard_le_of_coveredBy {S : Set Plane} {N : ℕ}
    (hS : Good S) (hcover : CoveredBy S N) : S.ncard ≤ 3 * N := by
  obtain ⟨C, hCfin, hCN, hC, hSC⟩ := hcover
  exact (ncard_le_three_mul_of_cover hS hCfin hC hSC).trans
    (Nat.mul_le_mul_left 3 hCN)

end GeneralizedCircleCover
