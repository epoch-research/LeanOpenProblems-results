import Submission.ESUpperGeometry

/-!
# Classical upper bound for Erdős problem 107

Every set in general position with more than `choose (2*n-4) (n-2)` points
contains a convex `n`-gon. We use the specification's plane, `NonTrilinear`,
`ConvexIndep`, and `HasConvexNGon` directly. The local abbreviation `cardSet`
expands to the defining set in `Submission.Spec`, without importing that file.
-/

open EuclideanGeometry

namespace ES107Upper

/-- The classical binomial upper bound, in its at-least-cardinality form. -/
theorem hasConvexNGon_of_choose_lt_card (n : ℕ) (hn : 3 ≤ n) (P : Finset ℝ²)
    (hc : Nat.choose (2*n-4) (n-2) < P.card) (hp : NonTrilinear (P : Set ℝ²)) :
    HasConvexNGon n (P : Set ℝ²) := by
  let k := n-2
  have hlen : k+2 = n := by dsimp [k]; omega
  have hsum : k+k = 2*n-4 := by dsimp [k]; omega
  obtain ⟨t, ht⟩ := exists_slopePosition P hp
  have hcard : (k+k).choose k < P.card := by rwa [hsum]
  rcases cups_caps (abscissa t) (slope (abscissa t) ordinate) k k P ht hcard with ⟨⟨C⟩⟩ | ⟨⟨D⟩⟩
  · exact ⟨C.vertices, C.card_vertices.trans hlen, Finset.coe_subset.mpr C.vertices_subset, C.cup_convexIndep⟩
  · exact ⟨D.vertices, D.card_vertices.trans hlen, Finset.coe_subset.mpr D.vertices_subset, D.cap_convexIndep⟩

/-- Definitionally the `cardSet` of the specification. -/
abbrev cardSet (n : ℕ) : Set ℕ := { N | ∀ (pts : Finset ℝ²), pts.card = N →
  NonTrilinear (pts : Set ℝ²) → HasConvexNGon n pts }

theorem choose_succ_mem_cardSet (n : ℕ) (hn : 3 ≤ n) :
    Nat.choose (2*n-4) (n-2) + 1 ∈ cardSet n := by
  intro P hc hp
  exact hasConvexNGon_of_choose_lt_card n hn P (by omega) hp

/-- Explicit nonemptiness witness for the exact-cardinality formulation. -/
theorem exists_upper (n : ℕ) (hn : 3 ≤ n) : ∃ N : ℕ, ∀ P : Finset ℝ², P.card = N →
    NonTrilinear (P : Set ℝ²) → HasConvexNGon n (P : Set ℝ²) :=
  ⟨_, choose_succ_mem_cardSet n hn⟩

theorem cardSet_nonempty (n : ℕ) (hn : 3 ≤ n) : (cardSet n).Nonempty := exists_upper n hn

theorem sInf_cardSet_le (n : ℕ) (hn : 3 ≤ n) :
    sInf (cardSet n) ≤ Nat.choose (2*n-4) (n-2) + 1 := Nat.sInf_le (choose_succ_mem_cardSet n hn)

end ES107Upper
