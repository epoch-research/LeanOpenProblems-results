import Submission.LowerTrdegHost
import Submission.LowerTrdegOpen

/-!
# Generic rooted-copy fibres

This file connects independent generic-point lifting to actual injective
rooted copies in the tagged generic-polynomial host. The source field need
not be algebraically closed, and arbitrary overlap patterns are allowed.
-/

open Set Finset MvPolynomial
open scoped BigOperators

namespace E571LowerTrdeg

/-- Assemble a tagged vertex from its side and its scalar coordinates. -/
def taggedMk {b : ℕ} {K : Type*} (side : Bool) (coord : Fin b → K) : Tagged b K :=
  if side then Sum.inr coord else Sum.inl coord

@[simp] theorem taggedCoord_mk {b : ℕ} {K : Type*} (side : Bool) (coord : Fin b → K) :
    taggedCoord (taggedMk side coord) = coord := by
  cases side <;> rfl

@[simp] theorem taggedSide_mk {b : ℕ} {K : Type*} (side : Bool) (coord : Fin b → K) :
    taggedSide (taggedMk side coord) = side := by
  cases side <;> rfl

@[simp] theorem taggedMk_eta {b : ℕ} {K : Type*} (v : Tagged b K) :
    taggedMk (taggedSide v) (taggedCoord v) = v := by
  cases v <;> rfl

/-- Applying a field homomorphism to the coordinates preserves the tag. -/
def mapTagged {b : ℕ} {K L : Type*} (f : K → L) : Tagged b K → Tagged b L :=
  Sum.map (fun x => f ∘ x) (fun x => f ∘ x)

@[simp] theorem taggedSide_map {b : ℕ} {K L : Type*} (f : K → L) (v : Tagged b K) :
    taggedSide (mapTagged f v) = taggedSide v := by
  cases v <;> rfl

@[simp] theorem taggedCoord_map {b : ℕ} {K L : Type*} (f : K → L) (v : Tagged b K) :
    taggedCoord (mapTagged f v) = f ∘ taggedCoord v := by
  cases v <;> rfl

/-- An infinite set has an infinite fibre under a finite-valued map. -/
theorem exists_infinite_finite_fibre {A B : Type*} [Finite B]
    (S : Set A) (f : A → B) (hinf : S.Infinite) :
    ∃ b, {a | a ∈ S ∧ f a = b}.Infinite := by
  classical
  by_contra h
  push Not at h
  apply hinf
  apply Set.Finite.of_finite_fibers f (Set.toFinite _)
  intro b hb
  exact h b

/-- The tagged rooted embeddings preserving every pattern edge. -/
def rootedCopySet {W K : Type*} [Field K] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K) (root : W → Tagged b K) :
    Set (W ↪ Tagged b K) :=
  {f | (∀ w, w ∉ U → f w = root w) ∧
    (∀ u v, G.Adj u v → (genericHost b d c).Adj (f u) (f v))}

/-- Forget the tags and list all scalar coordinates of a copy. -/
def copyCoord {W K : Type*} {b : ℕ} (f : W ↪ Tagged b K) : W × Fin b → K :=
  fun wk => taggedCoord (f wk.1) wk.2

/-- The coloring induced by the tags of a copy. -/
def copyColor {W K : Type*} {b : ℕ} (f : W ↪ Tagged b K) : W → Bool :=
  fun w => taggedSide (f w)

/-- On copies with a fixed coloring, the scalar coordinate array uniquely
determines the entire embedding. -/
theorem copyCoord_injOn_color {W K : Type*} {b : ℕ} (S : Set (W ↪ Tagged b K))
    (color : W → Bool) :
    Set.InjOn copyCoord {f | f ∈ S ∧ copyColor f = color} := by
  intro f hf g hg hfg
  apply Function.Embedding.ext
  intro w
  have hs : taggedSide (f w) = taggedSide (g w) := by
    have hf' := congrFun hf.2 w
    have hg' := congrFun hg.2 w
    exact hf'.trans hg'.symm
  have hc : taggedCoord (f w) = taggedCoord (g w) := by
    funext k
    exact congrFun hfg (w, k)
  calc
    f w = taggedMk (taggedSide (f w)) (taggedCoord (f w)) := (taggedMk_eta _).symm
    _ = taggedMk (taggedSide (g w)) (taggedCoord (g w)) := by rw [hs, hc]
    _ = g w := taggedMk_eta _

/-- Pairs of distinct roles on the same fixed side require noncollision. -/
abbrev SameSidePair {W : Type*} (color : W → Bool) :=
  {uv : W × W // uv.1 ≠ uv.2 ∧ color uv.1 = color uv.2}

/-- Scalar coordinate differences, whose simultaneous nonvanishing encodes
that two same-side vertices are distinct. -/
noncomputable def differencePolynomial {W K : Type*} [Field K] {b : ℕ} {color : W → Bool}
    (uv : SameSidePair color) (k : Fin b) : MvPolynomial (W × Fin b) K :=
  MvPolynomial.X (uv.1.1, k) - MvPolynomial.X (uv.1.2, k)

/-- Every original injective copy satisfies the noncollision open conditions. -/
theorem copyCoord_noncollision {W K : Type*} [Field K] {b : ℕ} (color : W → Bool)
    (f : W ↪ Tagged b K) (hf : copyColor f = color) (uv : SameSidePair color) :
    ∃ k, MvPolynomial.eval (copyCoord f) (differencePolynomial (K := K) uv k) ≠ 0 := by
  have hs : taggedSide (f uv.1.1) = taggedSide (f uv.1.2) := by
    rw [show taggedSide (f uv.1.1) = color uv.1.1 from congrFun hf _,
      show taggedSide (f uv.1.2) = color uv.1.2 from congrFun hf _]
    exact uv.2.2
  have hne : taggedCoord (f uv.1.1) ≠ taggedCoord (f uv.1.2) := by
    intro hc
    apply f.injective.ne uv.2.1
    calc
      f uv.1.1 = taggedMk (taggedSide (f uv.1.1)) (taggedCoord (f uv.1.1)) :=
        (taggedMk_eta _).symm
      _ = taggedMk (taggedSide (f uv.1.2)) (taggedCoord (f uv.1.2)) := by rw [hs, hc]
      _ = f uv.1.2 := taggedMk_eta _
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨k, ?_⟩
  simpa [differencePolynomial, copyCoord, sub_ne_zero] using hk

#print axioms copyCoord_injOn_color
#print axioms copyCoord_noncollision

open Classical in
/-- Generic-host rank obstruction for an arbitrary common role (root or
nonroot) and a jointly independent coefficient/test family. -/
theorem generic_host_role_test_count
    {F L W I : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype W] [DecidableEq W] [DecidableEq L]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (root : W → Tagged b L) (copies : I → (W ↪ Tagged b L))
    (hroot : ∀ i w, w ∉ U → copies i w = root w) (s : Finset I)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → L)
    (hcopy : ∀ i ∈ s, ∀ u v, G.Adj u v →
      (genericHost b d c).Adj (copies i u) (copies i v))
    (role : W) (k : Fin b)
    (hd : (copyEdges G copies s).card ≤ d + 1)
    (hind : AlgebraicIndependent F (Sum.elim c
      (fun i : ↥s => taggedCoord (copies i role) k))) :
    s.card ≤ b * (rootIndices U).card := by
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
    apply covered_vertex_coordinate_mem b U root copies s taggedCoord
    by_cases hrole : role ∈ U
    · left
      exact Finset.mem_biUnion.mpr ⟨i, i.property, Finset.mem_image.mpr ⟨role, hrole, rfl⟩⟩
    · right
      exact ⟨role, hrole, (hroot i role hrole).symm⟩
  have hcount := tagged_balanced_copies_test_count G U hbalanced b d hb root copies hroot s
    pair hpair c t hd heval htmem hind
  simpa only [Fintype.card_coe] using hcount


/-- Rename the polynomial variables of an edge to the scalar coordinates of
its endpoints, using the left-right order dictated by the fixed coloring. -/
def edgeIndex {W : Type*} {b : ℕ} (color : W → Bool) (u v : W) :
    (Fin b ⊕ Fin b) → W × Fin b
  | Sum.inl k => (if color u then v else u, k)
  | Sum.inr k => (if color u then u else v, k)

/-- Generic polynomials commute with extension of their coefficient field. -/
theorem genericPolynomial_map {K L σ J : Type*} [Field K] [Field L] [Finite σ]
    (f : K →+* L) (d : ℕ) (c : (J × Monomial σ d) → K) (j : J) :
    MvPolynomial.map f (genericPolynomial d c j) = genericPolynomial d (f ∘ c) j := by
  classical
  simp [genericPolynomial, MvPolynomial.map_monomial]

/-- An original edge equation is a polynomial relation in the scalar
coordinates of the roles, with its variables placed in left-right order. -/
theorem copy_edge_polynomial_vanishes
    {W K : Type*} [Field K] [DecidableEq W]
    (U : Finset W) (b d : ℕ)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K)
    (f : W ↪ Tagged b K) (color : W → Bool) (hf : copyColor f = color)
    (u v : W) (hadj : (genericHost b d c).Adj (f u) (f v)) (j : ↥U) :
    MvPolynomial.eval (copyCoord f)
      (MvPolynomial.rename (edgeIndex color u v) (genericPolynomial d c j)) = 0 := by
  rw [MvPolynomial.eval_rename]
  change genericAdj b d c (f u) (f v) at hadj
  cases hu : f u with
  | inl xu =>
    have hcu : color u = false := by
      simpa [copyColor, taggedSide, hu] using (congrFun hf u).symm
    cases hv : f v with
    | inl xv =>
      rw [hu, hv] at hadj
      exact hadj.elim
    | inr xv =>
      rw [hu, hv] at hadj
      have heq : copyCoord f ∘ edgeIndex color u v = Sum.elim xu xv := by
        funext z
        cases z <;> simp [edgeIndex, hcu, copyCoord, taggedCoord, hu, hv]
      rw [heq]
      exact hadj j
  | inr xu =>
    have hcu : color u = true := by
      simpa [copyColor, taggedSide, hu] using (congrFun hf u).symm
    cases hv : f v with
    | inl xv =>
      rw [hu, hv] at hadj
      have heq : copyCoord f ∘ edgeIndex color u v = Sum.elim xv xu := by
        funext z
        cases z <;> simp [edgeIndex, hcu, copyCoord, taggedCoord, hu, hv]
      rw [heq]
      exact hadj j
    | inr xv =>
      rw [hu, hv] at hadj
      exact hadj.elim

/-- Host adjacency always joins vertices with opposite tags. -/
theorem genericHost_adj_side_ne {K J : Type*} [Field K] (b d : ℕ)
    (c : (J × Monomial (Fin b ⊕ Fin b) d) → K) (x y : Tagged b K)
    (h : (genericHost b d c).Adj x y) : taggedSide x ≠ taggedSide y := by
  cases x <;> cases y <;> simp_all [genericHost, genericAdj, taggedSide]

#print axioms generic_host_role_test_count
#print axioms genericPolynomial_map
#print axioms copy_edge_polynomial_vanishes

end E571LowerTrdeg
