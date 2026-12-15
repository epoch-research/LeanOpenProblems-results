import Submission.LowerTrdegTagged

/-!
# Generic-polynomial graph obstruction

This file defines the full tagged bipartite generic-polynomial graph and
instantiates the overlap/interpolation/transcendence obstruction with actual
adjacency-preserving injective rooted copies. The existence of independent
lifted test coordinates is not proved here.
-/

open Set Finset MvPolynomial
open scoped BigOperators

namespace E571LowerTrdeg

/-- The bipartite adjacency predicate of the generic-polynomial graph. -/
def genericAdj {L J : Type*} [Field L] (b d : ℕ)
    (c : (J × Monomial (Fin b ⊕ Fin b) d) → L) : Tagged b L → Tagged b L → Prop
  | .inl x, .inr y => ∀ j, MvPolynomial.eval (Sum.elim x y) (genericPolynomial d c j) = 0
  | .inr y, .inl x => ∀ j, MvPolynomial.eval (Sum.elim x y) (genericPolynomial d c j) = 0
  | _, _ => False

/-- The host graph on two tagged copies of `L^b`; adjacency imposes all the
generic polynomial equations and never joins two vertices on the same side. -/
def genericHost {L J : Type*} [Field L] (b d : ℕ)
    (c : (J × Monomial (Fin b ⊕ Fin b) d) → L) : SimpleGraph (Tagged b L) where
  Adj := genericAdj b d c
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> exact h⟩
  loopless := ⟨by
    intro x
    cases x <;> simp [genericAdj]⟩

@[simp] theorem genericHost_adj_left_right {L J : Type*} [Field L] (b d : ℕ)
    (c : (J × Monomial (Fin b ⊕ Fin b) d) → L) (x y : Fin b → L) :
    (genericHost b d c).Adj (.inl x) (.inr y) ↔
      ∀ j, MvPolynomial.eval (Sum.elim x y) (genericPolynomial d c j) = 0 := Iff.rfl

/-- Every edge of the host has opposite tags. -/
theorem genericHost_edge_cross {L J : Type*} [Field L] (b d : ℕ)
    (c : (J × Monomial (Fin b ⊕ Fin b) d) → L)
    (edge : Sym2 (Tagged b L)) (he : edge ∈ (genericHost b d c).edgeSet) :
    ∃ lr : (Fin b → L) × (Fin b → L),
      edge = s(Sum.inl lr.1, Sum.inr lr.2) := by
  induction edge using Sym2.inductionOn with
  | _ x y =>
    have hxy : (genericHost b d c).Adj x y := (genericHost b d c).mem_edgeSet.mp he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact False.elim hxy
      | inr y => exact ⟨(x, y), rfl⟩
    | inr x =>
      cases y with
      | inl y => exact ⟨(y, x), Sym2.eq_swap⟩
      | inr y => exact False.elim hxy

variable {F L W I : Type*} [Field F] [Field L] [Algebra F L]
  [Fintype W] [DecidableEq W] [DecidableEq L]

open Classical in
/-- The relative transcendence degree of all root and union-vertex
coordinates is at most `b*r` over the independent coefficient field, for every
finite family of rooted copies in the actual generic host. -/
theorem generic_host_union_relative_trdeg_bound
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (root : W → Tagged b L) (copies : I → (W ↪ Tagged b L))
    (hroot : ∀ i w, w ∉ U → copies i w = root w) (s : Finset I)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → L)
    (hcopy : ∀ i ∈ s, ∀ u v, G.Adj u v →
      (genericHost b d c).Adj (copies i u) (copies i v))
    (hc : AlgebraicIndependent F c)
    (hd : (copyEdges G copies s).card ≤ d + 1) :
    Algebra.trdeg (IntermediateField.adjoin F (Set.range c))
        (IntermediateField.adjoin (IntermediateField.adjoin F (Set.range c))
          (Set.range (unionCoordinates b U root copies s taggedCoord))) ≤
      (b * (rootIndices U).card : ℕ) := by
  let H := genericHost b d c
  have hunion : ∀ edge ∈ copyEdges G copies s, edge ∈ H.edgeSet := by
    intro edge he
    exact copyEdges_mem_host_edgeSet G H copies s hcopy edge he
  have hcross : ∀ edge : ↥(copyEdges G copies s),
      ∃ lr : (Fin b → L) × (Fin b → L),
        (edge : Sym2 (Tagged b L)) = s(Sum.inl lr.1, Sum.inr lr.2) := by
    intro edge
    exact genericHost_edge_cross b d c edge (hunion edge edge.property)
  let pair : ↥(copyEdges G copies s) → (Fin b → L) × (Fin b → L) :=
    fun edge => Classical.choose (hcross edge)
  have hpair : ∀ edge : ↥(copyEdges G copies s), (edge : Sym2 (Tagged b L)) =
      s(Sum.inl (pair edge).1, Sum.inr (pair edge).2) :=
    fun edge => Classical.choose_spec (hcross edge)
  have heval : ∀ (j : ↥U) (edge : ↥(copyEdges G copies s)),
      MvPolynomial.eval (Sum.elim (pair edge).1 (pair edge).2)
        (genericPolynomial d c j) = 0 := by
    intro j edge
    have he : s(Sum.inl (pair edge).1, Sum.inr (pair edge).2) ∈ copyEdges G copies s := by
      rw [← hpair edge]
      exact edge.property
    exact ((H.mem_edgeSet).mp (hunion _ he)) j
  exact tagged_balanced_copies_relative_trdeg_bound G U hbalanced b d hb root copies hroot s
    pair hpair c hd heval hc

open Classical in
/-- With degree `|s|*b - 1`, the union edge count automatically supplies the
interpolation hypothesis of `generic_host_union_relative_trdeg_bound`. -/
theorem generic_host_union_relative_trdeg_bound_fixed_degree
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b)
    (root : W → Tagged b L) (copies : I → (W ↪ Tagged b L))
    (hroot : ∀ i w, w ∉ U → copies i w = root w) (s : Finset I)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) (s.card * b - 1)) → L)
    (hcopy : ∀ i ∈ s, ∀ u v, G.Adj u v →
      (genericHost b (s.card * b - 1) c).Adj (copies i u) (copies i v))
    (hc : AlgebraicIndependent F c) :
    Algebra.trdeg (IntermediateField.adjoin F (Set.range c))
        (IntermediateField.adjoin (IntermediateField.adjoin F (Set.range c))
          (Set.range (unionCoordinates b U root copies s taggedCoord))) ≤
      (b * (rootIndices U).card : ℕ) := by
  have he : (copyEdges G copies s).card ≤ s.card * b := by
    simpa [hb] using copyEdges_card_le G copies s
  have hd : (copyEdges G copies s).card ≤ (s.card * b - 1) + 1 := by omega
  exact generic_host_union_relative_trdeg_bound G U hbalanced b (s.card * b - 1)
    hb root copies hroot s c hcopy hc hd

open Classical in
/-- Full graph form of the Section 3 obstruction at any interpolation degree.
Copies preserve adjacency into the generic-polynomial host, may overlap
arbitrarily, and share all roots. If there are more than `b*r` copies, their
values at a common nonroot role and scalar coordinate cannot be independent
over a field containing the independent generic coefficients. -/
theorem generic_host_role_coordinates_dependent_of_degree
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (root : W → Tagged b L) (copies : I → (W ↪ Tagged b L))
    (hroot : ∀ i w, w ∉ U → copies i w = root w) (s : Finset I)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → L)
    (hcopy : ∀ i ∈ s, ∀ u v, G.Adj u v →
      (genericHost b d c).Adj (copies i u) (copies i v))
    (role : W) (hrole : role ∈ U) (k : Fin b)
    (K : IntermediateField F L) (hcmem : ∀ j, c j ∈ K)
    (hc : AlgebraicIndependent F c)
    (hd : (copyEdges G copies s).card ≤ d + 1)
    (hmore : b * (rootIndices U).card < s.card) :
    ¬ AlgebraicIndependent K (fun i : ↥s => taggedCoord (copies i role) k) := by
  intro ht
  let H := genericHost b d c
  have hunion : ∀ edge ∈ copyEdges G copies s, edge ∈ H.edgeSet := by
    intro edge he
    exact copyEdges_mem_host_edgeSet G H copies s hcopy edge he
  have hcross : ∀ edge : ↥(copyEdges G copies s),
      ∃ lr : (Fin b → L) × (Fin b → L),
        (edge : Sym2 (Tagged b L)) = s(Sum.inl lr.1, Sum.inr lr.2) := by
    intro edge
    exact genericHost_edge_cross b d c edge (hunion edge edge.property)
  let pair : ↥(copyEdges G copies s) → (Fin b → L) × (Fin b → L) :=
    fun edge => Classical.choose (hcross edge)
  have hpair : ∀ edge : ↥(copyEdges G copies s), (edge : Sym2 (Tagged b L)) =
      s(Sum.inl (pair edge).1, Sum.inr (pair edge).2) :=
    fun edge => Classical.choose_spec (hcross edge)
  have heval : ∀ (j : ↥U) (edge : ↥(copyEdges G copies s)),
      MvPolynomial.eval (Sum.elim (pair edge).1 (pair edge).2)
        (genericPolynomial d c j) = 0 := by
    intro j edge
    have he : s(Sum.inl (pair edge).1, Sum.inr (pair edge).2) ∈ copyEdges G copies s := by
      rw [← hpair edge]
      exact edge.property
    exact ((H.mem_edgeSet).mp (hunion _ he)) j
  let t : ↥s → L := fun i => taggedCoord (copies i role) k
  have htmem : ∀ i, t i ∈ IntermediateField.adjoin F
      (Set.range (unionCoordinates b U root copies s taggedCoord)) := by
    intro i
    have hm : copies i role ∈ copyVertices U copies s :=
      Finset.mem_biUnion.mpr ⟨i, i.property, Finset.mem_image.mpr ⟨role, hrole, rfl⟩⟩
    exact covered_vertex_coordinate_mem b U root copies s taggedCoord
      (copies i role) (Or.inl hm) k
  have hind := independent_coefficients_and_tests_of_intermediate K c t hc hcmem ht
  have hcount := tagged_balanced_copies_test_count G U hbalanced b d hb root copies hroot s
    pair hpair c t hd heval htmem hind
  simp only [Fintype.card_coe] at hcount
  omega

open Classical in
/-- The preceding theorem with the note's fixed degree `|s|*b - 1`; the
interpolation degree bound follows automatically from the union edge count. -/
theorem generic_host_role_coordinates_dependent
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b)
    (root : W → Tagged b L) (copies : I → (W ↪ Tagged b L))
    (hroot : ∀ i w, w ∉ U → copies i w = root w) (s : Finset I)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) (s.card * b - 1)) → L)
    (hcopy : ∀ i ∈ s, ∀ u v, G.Adj u v →
      (genericHost b (s.card * b - 1) c).Adj (copies i u) (copies i v))
    (role : W) (hrole : role ∈ U) (k : Fin b)
    (K : IntermediateField F L) (hcmem : ∀ j, c j ∈ K)
    (hc : AlgebraicIndependent F c)
    (hmore : b * (rootIndices U).card < s.card) :
    ¬ AlgebraicIndependent K (fun i : ↥s => taggedCoord (copies i role) k) := by
  have he : (copyEdges G copies s).card ≤ s.card * b := by
    simpa [hb] using copyEdges_card_le G copies s
  have hd : (copyEdges G copies s).card ≤ (s.card * b - 1) + 1 := by omega
  exact generic_host_role_coordinates_dependent_of_degree G U hbalanced b (s.card * b - 1)
    hb root copies hroot s c hcopy role hrole k K hcmem hc hd hmore

#print axioms genericHost_edge_cross
#print axioms generic_host_union_relative_trdeg_bound
#print axioms generic_host_union_relative_trdeg_bound_fixed_degree
#print axioms generic_host_role_coordinates_dependent_of_degree
#print axioms generic_host_role_coordinates_dependent

end E571LowerTrdeg
