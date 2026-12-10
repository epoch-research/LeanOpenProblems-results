import Submission.Graph.GenericFibersIncidence
import Submission.Graph.BalancedUnions
import Submission.Algebra.LinearConstraints

/-!
# Generic rooted-copy fibers are finite

The count uses actual union vertices and unordered edges in the possibly infinite
polynomial graph.  Edge points are oriented by the two host tags, hence distinct.
The vertex-coordinate generating list is padded to exactly `b * (v + r)` entries.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Erdos571Proof.GenericFibers

open PolynomialSampling Constructible
attribute [local instance] Classical.propDecidable

/-- The number of independent samples used in the contradiction. -/
def sampleCount (F : RootedGraph) : ℕ := F.edges * F.roots + 1

/-- The interpolation degree is fixed before the eventual power is chosen. -/
def degree (F : RootedGraph) : ℕ := F.edges * sampleCount F

/-- The two polynomial interfaces have literally the same box monomials. -/
theorem polynomial_eq_boxPolynomial {K : Type*} [Field K] {a n d : ℕ}
    (c : Coefficients K a n d) (j : Fin a) :
    polynomial c j = LinearConstraints.boxPolynomial d (fun m => c (j, m)) := rfl

theorem eval_boxPolynomial {K : Type*} [Field K] {a n d : ℕ}
    (c : Coefficients K a n d) (j : Fin a) (p : Fin n → K) :
    MvPolynomial.eval p (LinearConstraints.boxPolynomial d (fun m => c (j, m))) =
      evaluate c p j := by
  rw [← polynomial_eq_boxPolynomial, eval_polynomial]

/-- Pad a finite scalar generating set by zeros; no independence of the list is needed. -/
theorem exists_coordinate_list {K : Type*} [Zero K] (S : Finset K) {n : ℕ}
    (hS : S.card ≤ n) : ∃ x : Fin n → K, ∀ z ∈ S, z ∈ Set.range x := by
  let e : S ↪ Fin n := S.equivFin.toEmbedding.trans (Fin.castLEEmb hS)
  refine ⟨Function.extend e Subtype.val (fun _ => 0), ?_⟩
  intro z hz
  exact ⟨e ⟨z, hz⟩, e.injective.extend_apply _ _ _⟩

/-- Every actual host edge has a unique tagged left--right representation.
Only existence is needed here; injectivity follows from the edge itself below. -/
theorem host_edge_rep {K : Type*} [Field K] {a b d : ℕ}
    (c : Coefficients K a (2 * b) d) (e : Sym2 (PolynomialGraph.Vertex K b))
    (he : e ∈ (PolynomialGraph.graph c).edgeSet) :
    ∃ x y : Fin b → K, e = s(Sum.inl x, Sum.inr y) ∧
      evaluate c (pairPointEquiv K b (x, y)) = 0 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    change (PolynomialGraph.graph c).Adj u v at he
    cases u with
    | inl x =>
      cases v with
      | inl y => exact False.elim he
      | inr y => exact ⟨x, y, rfl, he⟩
    | inr y =>
      cases v with
      | inl x => exact ⟨x, y, Sym2.eq_swap, he⟩
      | inr x => exact False.elim he

section UnionCount

variable {k K Ω : Type*} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]

/-- The algebraic obstruction for an actual family of overlapping graph copies.
Selected sample coordinates may occur anywhere in the union; copies need not
have disjoint nonroots. -/
theorem independent_union_impossible (F : RootedGraph) (hF : F.Balanced)
    (c : Coefficients K F.nonroots (2 * F.edges) (degree F))
    (hc : AlgebraicIndependent k c)
    (f : Fin (sampleCount F) → F.graph.Copy (PolynomialGraph.graph (algebraMap K Ω ∘ c)))
    (hroot : ∀ i j r, f i (Sum.inl r) = f j (Sum.inl r))
    (z : Fin (sampleCount F) → Ω) (hz : AlgebraicIndependent K z)
    (hzmem : ∀ j, z j ∈ F.unionCoordinates Finset.univ f PolynomialGraph.coordinates) : False := by
  classical
  let U := F.unionNonroots Finset.univ f
  let E := F.unionEdges Finset.univ f
  let S := F.unionCoordinates Finset.univ f PolynomialGraph.coordinates
  have hroot' : F.CopiesAgreeOnRoots Finset.univ f := fun i _ j _ r => hroot i j r
  have hS : S.card ≤ F.edges * (U.card + F.roots) := by
    simpa only [S, U, Fintype.card_fin, Nat.add_comm] using
      F.card_unionCoordinates_le Finset.univ f PolynomialGraph.coordinates hroot'
  obtain ⟨x, hx⟩ := exists_coordinate_list S hS
  let L := IntermediateField.adjoin k (Set.range x)
  let enum : Fin E.card ≃ E := E.equivFin.symm
  have hrep (j : Fin E.card) : ∃ l r : Fin F.edges → Ω,
      (enum j).val = s(Sum.inl l, Sum.inr r) ∧
        evaluate (algebraMap K Ω ∘ c) (pairPointEquiv Ω F.edges (l, r)) = 0 :=
    host_edge_rep _ (enum j).val
      (F.unionEdges_subset_edgeSet Finset.univ f (enum j).property)
  choose l r heq heval using hrep
  have hl (j : Fin E.card) (i : Fin F.edges) : l j i ∈ S := by
    apply (F.mem_unionCoordinates Finset.univ f PolynomialGraph.coordinates _).mpr
    refine ⟨Sum.inl (l j), ?_, i, rfl⟩
    apply F.mem_unionVertices_of_mem_unionEdges Finset.univ f (enum j).property
    rw [heq j]
    simp
  have hr (j : Fin E.card) (i : Fin F.edges) : r j i ∈ S := by
    apply (F.mem_unionCoordinates Finset.univ f PolynomialGraph.coordinates _).mpr
    refine ⟨Sum.inr (r j), ?_, i, rfl⟩
    apply F.mem_unionVertices_of_mem_unionEdges Finset.univ f (enum j).property
    rw [heq j]
    simp
  let p : Fin E.card → Fin (2 * F.edges) → L := fun j =>
    pairPointEquiv L F.edges
      (fun i => ⟨l j i, IntermediateField.subset_adjoin k _ (hx _ (hl j i))⟩,
       fun i => ⟨r j i, IntermediateField.subset_adjoin k _ (hx _ (hr j i))⟩)
  have hpval (j : Fin E.card) : algebraMap L Ω ∘ p j =
      pairPointEquiv Ω F.edges (l j, r j) := by
    dsimp only [p]
    rw [← pairPoint_map]
    rfl
  have hp : Function.Injective p := by
    intro i j hij
    apply enum.injective
    apply Subtype.ext
    rw [heq i, heq j]
    have h := congrArg (fun q : Fin (2 * F.edges) → L => algebraMap L Ω ∘ q) hij
    rw [hpval i, hpval j] at h
    have hpair := (pairPointEquiv Ω F.edges).injective h
    exact congrArg (fun q : (Fin F.edges → Ω) × (Fin F.edges → Ω) =>
      s(Sum.inl q.1, Sum.inr q.2)) hpair
  have hcounts := F.balanced_union_counts_fin hF f hroot
  have hd : E.card ≤ degree F := by
    simpa only [E, degree, Nat.mul_comm] using hcounts.2.1
  have heqs : ∀ j q, MvPolynomial.eval (algebraMap L Ω ∘ p q)
      (LinearConstraints.boxPolynomial (degree F) (fun m => (algebraMap K Ω ∘ c) (j, m))) = 0 := by
    intro j q
    rw [hpval q, eval_boxPolynomial]
    exact congrFun (heval q) j
  have hc' : AlgebraicIndependent k (algebraMap K Ω ∘ c) :=
    hc.map' (f := IsScalarTower.toAlgHom k K Ω) (algebraMap K Ω).injective
  have hcK : Set.range (algebraMap K Ω ∘ c) ⊆ Set.range (algebraMap K Ω) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨c j, rfl⟩
  have hz' (j) : z j ∈ IntermediateField.adjoin k
      (Set.range x ∪ Set.range (algebraMap K Ω ∘ c)) :=
    IntermediateField.subset_adjoin k _ (Or.inl (hx _ (hzmem j)))
  exact LinearConstraints.generic_box_count_impossible (k := k) (K := K)
    (a := F.nonroots) (b := F.edges) (v := U.card) (r := F.roots) (e := E.card)
    x p hp hd (algebraMap K Ω ∘ c) heqs hc' hcK z hz hz' hcounts.1

end UnionCount

section FiniteFibers

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- Every rooted-copy fiber of the generic graph is finite, for every root
placement and every proper two-coloring.  Invalid placements have empty fibers.
No assumptions about genericity of the roots are made. -/
theorem rooted_fiber_finite (F : RootedGraph) (hF : F.Balanced)
    (c : Coefficients K F.nonroots (2 * F.edges) (degree F))
    (hc : AlgebraicIndependent k c) (χ : F.graph.Coloring (Fin 2))
    (w : Fin F.roots × Fin F.edges → K) : (fiber (rootedData F χ c) w).Finite := by
  classical
  by_contra hinf
  let Ω := SampleField K (sampleCount F)
  obtain ⟨i, x, hx, hind⟩ := exists_independent_fiber_samples (rootedData F χ c) w hinf
    (sampleCount F)
  have hplace (j : Fin (sampleCount F)) : IsPlacement F.graph χ (algebraMap K Ω ∘ c)
      (rootedCoordinates F (algebraMap K Ω ∘ w) (x j)) :=
    (mem_rootedFiber_iff F χ c _ _).mp (hx j)
  let f : Fin (sampleCount F) → F.graph.Copy (PolynomialGraph.graph (algebraMap K Ω ∘ c)) :=
    fun j => placementCopy F.graph χ (hplace j)
  have hroot : ∀ j j' r, f j (Sum.inl r) = f j' (Sum.inl r) := by
    intro j j' r
    rfl
  have hzmem (j : Fin (sampleCount F)) : x j i ∈
      F.unionCoordinates Finset.univ f PolynomialGraph.coordinates := by
    apply (F.mem_unionCoordinates Finset.univ f PolynomialGraph.coordinates _).mpr
    refine ⟨f j (Sum.inr i.1), ?_, i.2, ?_⟩
    · exact (F.mem_unionVertices Finset.univ f _).mpr
        ⟨j, Finset.mem_univ _, Sum.inr i.1, rfl⟩
    · simp [f, rootedCoordinates]
  exact independent_union_impossible F hF c hc f hroot (fun j => x j i) hind hzmem

end FiniteFibers

end Erdos571Proof.GenericFibers
