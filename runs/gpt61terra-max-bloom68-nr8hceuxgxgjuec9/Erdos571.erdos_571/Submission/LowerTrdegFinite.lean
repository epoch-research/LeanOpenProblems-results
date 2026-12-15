import Submission.LowerTrdegFibreLift

/-!
# Generic rooted fibres are finite

This is the Section 3 conclusion: balance plus independent generic coefficients
and sufficient interpolation degree force every fibre of injective labelled
rooted copies in the tagged generic-polynomial host to be finite. The result is
valid over every field, with no algebraic closure, characteristic, tree,
connectedness, or root-independence hypotheses. It does not claim a uniform
cardinality bound or a specialization certificate.
-/

open Set Finset MvPolynomial

namespace E571LowerTrdeg

open Classical in
/-- Every rooted-copy fibre is finite for algebraically independent generic
coefficients once the degree interpolates `b*r + 1` copies. -/
theorem generic_host_rooted_copies_finite
    {F K W : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K)
    (hc : AlgebraicIndependent F c) (root : W → Tagged b K)
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1) :
    (rootedCopySet G U b d c root).Finite := by
  classical
  by_contra hinf
  let n := b * (rootIndices U).card + 1
  obtain ⟨role, k, L, hL, hAlg, copies, hroot, hcopy, ht⟩ :=
    exists_lifted_rooted_copies_of_infinite K W (Fin n) G U b d c root hinf
  let : Field L := hL
  let : Algebra K L := hAlg
  let : Algebra F L := Algebra.compHom L (algebraMap F K)
  let : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let rootL := mapTagged (algebraMap K L) ∘ root
  let cL := (algebraMap K L) ∘ c
  let s : Finset (Fin n) := Finset.univ
  have htest : AlgebraicIndependent K
      (fun i : ↥s => taggedCoord (copies i role) k) := by
    exact ht.comp (fun i : ↥s => (i : Fin n)) Subtype.val_injective
  have hind : AlgebraicIndependent F (Sum.elim cL
      (fun i : ↥s => taggedCoord (copies i role) k)) :=
    independent_coefficients_and_tests_of_tower c _ hc htest
  have he : (copyEdges G copies s).card ≤ n * b := by
    simpa [s, hb] using copyEdges_card_le G copies s
  have hd : (copyEdges G copies s).card ≤ d + 1 := by
    exact he.trans (by simpa [n] using hdegree)
  have hcount := generic_host_role_test_count G U hbalanced b d hb rootL copies
    hroot s cL (fun i _ => hcopy i) role k hd hind
  have hcount' : n ≤ b * (rootIndices U).card := by
    simpa [s] using hcount
  dsimp [n] at hcount'
  omega

open Classical in
/-- The preceding theorem at the explicit Section 3 degree
`D = (b*r + 1)*b - 1`. -/
theorem generic_host_rooted_copies_finite_fixed_degree
    {F K W : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b)
    (c : (↥U × Monomial (Fin b ⊕ Fin b)
      ((b * (rootIndices U).card + 1) * b - 1)) → K)
    (hc : AlgebraicIndependent F c) (root : W → Tagged b K) :
    (rootedCopySet G U b ((b * (rootIndices U).card + 1) * b - 1) c root).Finite := by
  apply generic_host_rooted_copies_finite G U hbalanced b _ hb c hc root
  omega

#print axioms generic_host_rooted_copies_finite
#print axioms generic_host_rooted_copies_finite_fixed_degree

end E571LowerTrdeg
