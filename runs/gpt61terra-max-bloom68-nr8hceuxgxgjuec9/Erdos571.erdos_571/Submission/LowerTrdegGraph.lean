import Submission.LowerTrdegInterpolation
import Submission.BalancedUnion

/-!
# Overlapping rooted copies and the generic evaluation obstruction

The theorem in this file combines the exact interpolation rank, the finite
family field obstruction, and the overlap inequality. It is conditional on
having distinct edge-evaluation points and on the lifted algebraically
independent tests; it does not assert the geometric lifting lemma.
-/

open Set Finset MvPolynomial
open scoped BigOperators

namespace E571LowerTrdeg

variable {W V I : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]

/-- The nonroot vertices in the union of a finite family of rooted copies. -/
noncomputable def copyVertices (U : Finset W) (copies : I → (W ↪ V)) (s : Finset I) :
    Finset V := s.biUnion fun i => U.image (copies i)

/-- The edges in the union of a finite family of rooted copies. -/
noncomputable def copyEdges (G : SimpleGraph W) (copies : I → (W ↪ V)) (s : Finset I) :
    Finset (Sym2 V) := by
  classical
  exact s.biUnion fun i => G.edgeFinset.image (Sym2.map (copies i))

/-- Indices for the root labels. -/
noncomputable def rootIndices (U : Finset W) : Finset W := Finset.univ \ U

/-- List `b` scalar coordinates for each root label and each distinct
nonroot vertex of the union. -/
noncomputable def unionCoordinates {L : Type*} (b : ℕ) (U : Finset W)
    (root : W → V) (copies : I → (W ↪ V)) (s : Finset I) (coord : V → Fin b → L) :
    ((↥(rootIndices U) ⊕ ↥(copyVertices U copies s)) × Fin b) → L :=
  fun p => match p.1 with
    | .inl w => coord (root w) p.2
    | .inr v => coord v p.2

/-- Every endpoint of every edge in the union is a shared root image or a
nonroot image from the union. -/
theorem copyEdges_endpoint_cover
    (G : SimpleGraph W) (U : Finset W) (root : W → V) (copies : I → (W ↪ V))
    (hroot : ∀ i w, w ∉ U → copies i w = root w) (s : Finset I)
    (edge : Sym2 V) (he : edge ∈ copyEdges G copies s) (v : V) (hv : v ∈ edge) :
    v ∈ copyVertices U copies s ∨ ∃ w, w ∉ U ∧ root w = v := by
  classical
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨w, hw, heq⟩ := Sym2.mem_map.mp hv
  by_cases hU : w ∈ U
  · left
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨w, hU, heq⟩⟩
  · right
    exact ⟨w, hU, (hroot i w hU).symm.trans heq⟩

omit [DecidableEq W] in
/-- If each copy preserves adjacency into a host graph, the entire union of
its edges lies in the host edge set. -/
theorem copyEdges_mem_host_edgeSet
    (G : SimpleGraph W) (H : SimpleGraph V) (copies : I → (W ↪ V)) (s : Finset I)
    (hcopy : ∀ i ∈ s, ∀ u v, G.Adj u v → H.Adj (copies i u) (copies i v))
    (edge : Sym2 V) (he : edge ∈ copyEdges G copies s) : edge ∈ H.edgeSet := by
  classical
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨src, hsrc, himg⟩ := Finset.mem_image.mp he
  rw [← himg]
  revert hsrc
  induction src using Sym2.inductionOn with
  | _ u v =>
    intro hsrc
    have huv : G.Adj u v := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp hsrc)
    rw [Sym2.map_mk, H.mem_edgeSet]
    exact hcopy i hi u v huv

/-- Coordinate of any covered vertex belongs to the coordinate field. -/
theorem covered_vertex_coordinate_mem
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    (b : ℕ) (U : Finset W) (root : W → V) (copies : I → (W ↪ V)) (s : Finset I)
    (coord : V → Fin b → L) (v : V)
    (hv : v ∈ copyVertices U copies s ∨ ∃ w, w ∉ U ∧ root w = v) (k : Fin b) :
    coord v k ∈ IntermediateField.adjoin F
      (Set.range (unionCoordinates b U root copies s coord)) := by
  rcases hv with hv | ⟨w, hw, rfl⟩
  · exact IntermediateField.subset_adjoin F _ ⟨(Sum.inr ⟨v, hv⟩, k), rfl⟩
  · have hw' : w ∈ rootIndices U := by simp [rootIndices, hw]
    exact IntermediateField.subset_adjoin F _ ⟨(Sum.inl ⟨w, hw'⟩, k), rfl⟩

omit [DecidableEq W] in
open Classical in
/-- The edge union has at most one copy's number of edges per index. -/
theorem copyEdges_card_le
    (G : SimpleGraph W) (copies : I → (W ↪ V)) (s : Finset I) :
    (copyEdges G copies s).card ≤ s.card * G.edgeFinset.card := by
  classical
  calc
    _ ≤ ∑ i ∈ s, (G.edgeFinset.image (Sym2.map (copies i))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, G.edgeFinset.card := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.card_image_le
    _ = _ := by simp

open Classical in
/-- Relative dimension of the entire rooted union over the generic
coefficient field. This is the field-tower version of (3.1), before any
independent test coordinates are introduced. -/
theorem balanced_copies_relative_trdeg_bound
    {F L σ : Type*} [Field F] [Field L] [Algebra F L] [Finite σ]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (root : W → V) (copies : I → (W ↪ V))
    (hroot : ∀ i w, w ∉ U → copies i w = root w) (s : Finset I)
    (coord : V → Fin b → L)
    (c : (↥U × Monomial σ d) → L)
    (point : ↥(copyEdges G copies s) →
      σ → IntermediateField.adjoin F (Set.range (unionCoordinates b U root copies s coord)))
    (hpoint : Function.Injective point)
    (hd : (copyEdges G copies s).card ≤ d + 1)
    (heval : ∀ (j : ↥U) (edge : ↥(copyEdges G copies s)),
      MvPolynomial.eval (fun k => (point edge k : L)) (genericPolynomial d c j) = 0)
    (hc : AlgebraicIndependent F c) :
    Algebra.trdeg (IntermediateField.adjoin F (Set.range c))
        (IntermediateField.adjoin (IntermediateField.adjoin F (Set.range c))
          (Set.range (unionCoordinates b U root copies s coord))) ≤
      (b * (rootIndices U).card : ℕ) := by
  classical
  let z := unionCoordinates b U root copies s coord
  let P := Finset.univ.image point
  have hPcard : P.card = (copyEdges G copies s).card := by
    simp [P, Finset.card_image_of_injective _ hpoint]
  have hEvalP : ∀ (j : ↥U) (p : ↥P),
      MvPolynomial.eval (fun k => (p.val k : L)) (genericPolynomial d c j) = 0 := by
    intro j p
    obtain ⟨edge, _, heq⟩ := Finset.mem_image.mp p.property
    rw [← heq]
    exact heval j edge
  have hrelative := generic_evaluation_relative_trdeg d z c P (hPcard ▸ hd) hEvalP hc
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    hPcard] at hrelative
  have hbal := E571BalancedUnion.balanced_union_of_embeddings G U hbalanced root copies hroot s
  change G.edgeFinset.card * (copyVertices U copies s).card ≤
    U.card * (copyEdges G copies s).card at hbal
  rw [hb] at hbal
  have hbal' : ((b * (copyVertices U copies s).card : ℕ) : Cardinal) ≤
      ((U.card * (copyEdges G copies s).card : ℕ) : Cardinal) := by exact_mod_cast hbal
  have hcancel :
      Algebra.trdeg (IntermediateField.adjoin F (Set.range c))
          (IntermediateField.adjoin (IntermediateField.adjoin F (Set.range c)) (Set.range z)) +
        (b * (copyVertices U copies s).card : ℕ) ≤
      ((b * (rootIndices U).card : ℕ) : Cardinal) + (b * (copyVertices U copies s).card : ℕ) := by
    calc
      _ ≤ _ := add_le_add (le_refl _) hbal'
      _ ≤ _ := hrelative
      _ = _ := by
        push_cast
        ring
  exact (Cardinal.add_nat_le_add_nat_iff (b * (copyVertices U copies s).card)).mp hcancel

open Classical in
/-- For any balanced finite rooted graph and any finite family of overlapping
copies, distinct evaluation points for the union edges, together with joint
independence of all coefficients and tests, force the number of tests to be
at most `b` times the number of roots. The points may be arbitrary rational
functions of all root and nonroot coordinates. -/
theorem balanced_copies_test_count
    {F L σ Tst : Type*} [Field F] [Field L] [Algebra F L] [Finite σ] [Fintype Tst]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (root : W → V) (copies : I → (W ↪ V))
    (hroot : ∀ i w, w ∉ U → copies i w = root w) (s : Finset I)
    (coord : V → Fin b → L)
    (c : (↥U × Monomial σ d) → L) (t : Tst → L)
    (point : ↥(copyEdges G copies s) →
      σ → IntermediateField.adjoin F (Set.range (unionCoordinates b U root copies s coord)))
    (hpoint : Function.Injective point)
    (hd : (copyEdges G copies s).card ≤ d + 1)
    (heval : ∀ (j : ↥U) (edge : ↥(copyEdges G copies s)),
      MvPolynomial.eval (fun k => (point edge k : L)) (genericPolynomial d c j) = 0)
    (ht : ∀ i, t i ∈ IntermediateField.adjoin F
      (Set.range (unionCoordinates b U root copies s coord)))
    (hind : AlgebraicIndependent F (Sum.elim c t)) :
    Fintype.card Tst ≤ b * (rootIndices U).card := by
  classical
  let z := unionCoordinates b U root copies s coord
  let P := Finset.univ.image point
  have hPcard : P.card = (copyEdges G copies s).card := by
    simp [P, Finset.card_image_of_injective _ hpoint]
  have hEvalP : ∀ (j : ↥U) (p : ↥P),
      MvPolynomial.eval (fun k => (p.val k : L)) (genericPolynomial d c j) = 0 := by
    intro j p
    obtain ⟨edge, _, heq⟩ := Finset.mem_image.mp p.property
    rw [← heq]
    exact heval j edge
  have hcount := generic_evaluation_test_count d z c t P (hPcard ▸ hd) hEvalP ht hind
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    hPcard] at hcount
  have hbal := E571BalancedUnion.balanced_union_of_embeddings G U hbalanced root copies hroot s
  change G.edgeFinset.card * (copyVertices U copies s).card ≤
    U.card * (copyEdges G copies s).card at hbal
  rw [hb] at hbal
  nlinarith

#print axioms copyEdges_endpoint_cover
#print axioms copyEdges_mem_host_edgeSet
#print axioms copyEdges_card_le
#print axioms balanced_copies_relative_trdeg_bound
#print axioms balanced_copies_test_count

end E571LowerTrdeg
