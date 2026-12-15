import Submission.FamilyTheta

/-!
# Finite families and the linear endpoint

`familyExtremalNumber` is the same edge maximum as
`graphDistinctExtremalNumber`, generalized to an arbitrary family of packed
finite graphs.  This lets the singleton path witness the endpoint `α = 1`;
the open interval continues to use the exact graph-distinct overlap family.
-/

open Finset Filter Asymptotics
open E571CanonicalGraph E571CanonicalTree E571TreeCount

namespace E571FamilyTheta

open Classical in
/-- The maximum edge count of an `n`-vertex graph containing no member of a
family of graphs on at most `M` vertices, with non-induced containment. -/
noncomputable def familyExtremalNumber {M : ℕ} (F : Set (PackedGraphs M)) (n : ℕ) : ℕ :=
  ({G : SimpleGraph (Fin n) | ∀ K ∈ F, K.2.Free G} : Finset (SimpleGraph (Fin n))).sup
    (fun G => G.edgeFinset.card)

/-- In particular, this really is the existing distinct-overlap-family
extremal number, not a different or relaxed counting function. -/
theorem familyExtremalNumber_graphDistinct {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (R : Finset W) (p n : ℕ) :
    familyExtremalNumber (graphDistinctFamily T R p) n =
      graphDistinctExtremalNumber T R p n := rfl

/-- A singleton family has precisely the usual single-graph extremal number. -/
theorem familyExtremalNumber_singleton {M : ℕ} (K : PackedGraphs M) (n : ℕ) :
    familyExtremalNumber ({K} : Set (PackedGraphs M)) n =
      SimpleGraph.extremalNumber n K.2 := by
  classical
  unfold familyExtremalNumber SimpleGraph.extremalNumber
  congr 1
  ext G
  simp

/-- Forbidding more graphs cannot increase the extremal number. -/
theorem familyExtremalNumber_antitone {M : ℕ} (F G : Set (PackedGraphs M))
    (hFG : F ⊆ G) (n : ℕ) :
    familyExtremalNumber G n ≤ familyExtremalNumber F n := by
  classical
  unfold familyExtremalNumber
  apply Finset.sup_le
  intro H hH
  refine @Finset.le_sup ℕ (SimpleGraph (Fin n)) _ _
    {H : SimpleGraph (Fin n) | ∀ K ∈ F, K.2.Free H}
    (fun H => H.edgeFinset.card) H ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
  intro K hK
  exact hH K (hFG hK)

/-- The three-vertex path, packed as one forbidden graph. -/
def linearMember : PackedGraphs 3 := ⟨⟨3, by decide⟩, LinearWitness.H⟩

/-- The singleton path's extremal number is exactly the maximum matching
size, including at small orders. -/
theorem linear_singleton_exact (n : ℕ) :
    familyExtremalNumber ({linearMember} : Set (PackedGraphs 3)) n = n / 2 := by
  rw [familyExtremalNumber_singleton]
  exact LinearWitness.exact_ex n

/-- At `α = 1` a singleton bipartite family gives exactly the usual
three-vertex-path extremal number, and hence has linear growth. -/
theorem linear_singleton_theta :
    ({linearMember} : Set (PackedGraphs 3)).Finite ∧
      (∀ K ∈ ({linearMember} : Set (PackedGraphs 3)), K.2.IsBipartite) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (familyExtremalNumber ({linearMember} : Set (PackedGraphs 3)) n : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 : ℚ) : ℝ)) := by
  refine ⟨Set.finite_singleton _, ?_, ?_⟩
  · intro K hK
    have h : K = linearMember := Set.mem_singleton_iff.mp hK
    subst K
    exact LinearWitness.H_bipartite
  · simpa only [familyExtremalNumber_singleton, linearMember, Rat.cast_one, Real.rpow_one] using
      LinearWitness.linear_theta

/-- Every rational in `[1,2)` is the exponent of a fixed, finite, nonempty
family of ordinary finite graphs.  In the open interval the family is the
canonical graph-distinct overlap family; at `1` it is a singleton path.
The family has a bipartite member, but no unjustified bipartiteness assertion
is made for all overlap unions. -/
theorem rational_finite_family_theta_closed (α : ℚ) (hα₁ : 1 ≤ α) (hα₂ : α < 2) :
    ∃ (M : ℕ) (F : Set (PackedGraphs M)), F.Finite ∧ F.Nonempty ∧
      (∃ K ∈ F, K.2.IsBipartite) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (familyExtremalNumber F n : ℝ))
        (fun n : ℕ => (n : ℝ)^(α : ℝ)) := by
  rcases lt_or_eq_of_le hα₁ with hlt | heq
  · obtain ⟨a, b, ha, hab, p, _, _, hfinite, hmember, htheta⟩ :=
      rational_family_theta α hlt hα₂
    refine ⟨p * Fintype.card (Vertex a (b-a)),
      graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p,
      hfinite, ?_, hmember, ?_⟩
    · obtain ⟨K, hK, _⟩ := hmember
      exact ⟨K, hK⟩
    · simpa only [familyExtremalNumber_graphDistinct] using htheta
  · subst α
    refine ⟨3, {linearMember}, linear_singleton_theta.1, ⟨linearMember, by simp⟩,
      ⟨linearMember, by simp, LinearWitness.H_bipartite⟩, ?_⟩
    exact linear_singleton_theta.2.2

end E571FamilyTheta
