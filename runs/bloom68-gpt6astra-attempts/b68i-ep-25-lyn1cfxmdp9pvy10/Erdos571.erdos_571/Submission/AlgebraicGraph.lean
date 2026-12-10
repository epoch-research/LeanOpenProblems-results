import Submission.RootedGraph
import Submission.PolynomialParameters
import Submission.ConstructiblePoints

/-!
# Algebraic bipartite graphs and rooted-copy fibers

The two vertex classes are labelled by `Bool`. An edge is an ordered pair of
coordinate tuples, with the `false` endpoint first, satisfying all the chosen
polynomial equations. In particular no symmetry of the polynomials is assumed.

Rooted-copy fibers use a fixed Boolean coloring of the source graph. Their
parameters are the polynomial coefficients and the root coordinates; their
remaining coordinates are the nonroot coordinates. Injectivity is imposed only
within each color class. The resulting family is constructible over any field,
without an algebraic closure hypothesis.
-/

namespace Erdos571Proof

open MvPolynomial SimpleGraph

section EdgePoint

variable {K L : Type*}

/-- Concatenate the coordinates of the `false` and `true` endpoints, in that order. -/
def edgePoint (b : ℕ) (x y : Fin b → K) (i : Fin (2 * b)) : K :=
  if h : i.val < b then x ⟨i.val, h⟩ else y ⟨i.val - b, by omega⟩

@[simp]
theorem edgePoint_first (b : ℕ) (x y : Fin b → K) (j : Fin b) :
    edgePoint b x y ⟨j.val, by omega⟩ = x j := by
  simp [edgePoint, j.isLt]

@[simp]
theorem edgePoint_second (b : ℕ) (x y : Fin b → K) (j : Fin b) :
    edgePoint b x y ⟨b + j.val, by omega⟩ = y j := by
  simp [edgePoint]

@[simp]
theorem edgePoint_eq_iff {b : ℕ} {x y x' y' : Fin b → K} :
    edgePoint b x y = edgePoint b x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · funext j
      simpa only [edgePoint_first] using congrFun h ⟨j.val, by omega⟩
    · funext j
      simpa only [edgePoint_second] using congrFun h ⟨b + j.val, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Ordered endpoint pairs have distinct concatenated coordinate tuples. -/
theorem edgePoint_injective (b : ℕ) :
    Function.Injective (fun p : (Fin b → K) × (Fin b → K) => edgePoint b p.1 p.2) := by
  intro p q h
  exact Prod.ext (edgePoint_eq_iff.mp h).1 (edgePoint_eq_iff.mp h).2

/-- Concatenation commutes with every map of the coordinate values. -/
theorem edgePoint_map (b : ℕ) (f : K → L) (x y : Fin b → K) :
    edgePoint b (f ∘ x) (f ∘ y) = f ∘ edgePoint b x y := by
  funext i
  by_cases h : i.val < b <;> simp [edgePoint, h]

end EdgePoint

section AlgebraicGraph

variable {K : Type*} [CommSemiring K]

/-- The bipartite algebraic graph of a block of bounded-degree polynomials.
The equations always use the `false` endpoint followed by the `true` endpoint. -/
def algebraicGraph (a b d : ℕ) (c : PolynomialCoeffIndex a (2 * b) d → K) :
    SimpleGraph (Bool × (Fin b → K)) where
  Adj v w :=
    (v.1 = false ∧ w.1 = true ∧
      ∀ i, eval (edgePoint b v.2 w.2) (paramPolynomials a (2 * b) d c i) = 0) ∨
    (v.1 = true ∧ w.1 = false ∧
      ∀ i, eval (edgePoint b w.2 v.2) (paramPolynomials a (2 * b) d c i) = 0)
  symm := ⟨by
    rintro v w (⟨hv, hw, h⟩ | ⟨hv, hw, h⟩)
    · exact Or.inr ⟨hw, hv, h⟩
    · exact Or.inl ⟨hw, hv, h⟩⟩
  loopless := ⟨by
    rintro v (⟨hf, ht, _⟩ | ⟨ht, hf, _⟩) <;> cases hf.symm.trans ht⟩

variable {a b d : ℕ} (c : PolynomialCoeffIndex a (2 * b) d → K)

@[simp]
theorem algebraicGraph_adj_false_true (x y : Fin b → K) :
    (algebraicGraph a b d c).Adj (false, x) (true, y) ↔
      ∀ i, eval (edgePoint b x y) (paramPolynomials a (2 * b) d c i) = 0 := by
  simp [algebraicGraph]

@[simp]
theorem algebraicGraph_adj_true_false (x y : Fin b → K) :
    (algebraicGraph a b d c).Adj (true, y) (false, x) ↔
      ∀ i, eval (edgePoint b x y) (paramPolynomials a (2 * b) d c i) = 0 := by
  simp [algebraicGraph]

@[simp]
theorem algebraicGraph_not_adj_same (s : Bool) (x y : Fin b → K) :
    ¬ (algebraicGraph a b d c).Adj (s, x) (s, y) := by
  cases s <;> simp [algebraicGraph]

theorem algebraicGraph_adj_fst_ne {v w : Bool × (Fin b → K)}
    (h : (algebraicGraph a b d c).Adj v w) : v.1 ≠ w.1 := by
  rcases h with ⟨hv, hw, _⟩ | ⟨hv, hw, _⟩ <;> simp [hv, hw]

/-- The first coordinate is the canonical Boolean bipartition. -/
def algebraicGraphBicoloring : (algebraicGraph a b d c).Coloring Bool :=
  Coloring.mk Prod.fst (algebraicGraph_adj_fst_ne c)

@[simp]
theorem algebraicGraphBicoloring_apply (v : Bool × (Fin b → K)) :
    algebraicGraphBicoloring c v = v.1 := rfl

theorem algebraicGraph_isBipartite : (algebraicGraph a b d c).IsBipartite :=
  ⟨(algebraicGraph a b d c).recolorOfEquiv finTwoEquiv.symm
    (algebraicGraphBicoloring c)⟩

/-- The ordered endpoint pairs satisfying all the equations. -/
def AlgebraicEdge :=
  {p : (Fin b → K) × (Fin b → K) //
    ∀ i, eval (edgePoint b p.1 p.2) (paramPolynomials a (2 * b) d c i) = 0}

/-- Forget the distinguished ordering of the two sides. -/
def algebraicGraphEdge (e : AlgebraicEdge c) : (algebraicGraph a b d c).edgeSet :=
  ⟨s((false, e.val.1), (true, e.val.2)),
    (algebraicGraph_adj_false_true c _ _).mpr e.property⟩

@[simp]
theorem algebraicGraphEdge_val (e : AlgebraicEdge c) :
    (algebraicGraphEdge c e).val = s((false, e.val.1), (true, e.val.2)) := rfl

theorem algebraicGraphEdge_injective : Function.Injective (algebraicGraphEdge c) := by
  intro p q h
  have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun v : Bool × (Fin b → K) => v.2) h₁
    · exact congrArg (fun v : Bool × (Fin b → K) => v.2) h₂
  · have : false = true := congrArg Prod.fst h₁
    cases this

theorem algebraicGraphEdge_surjective : Function.Surjective (algebraicGraphEdge c) := by
  rintro ⟨⟨⟨s, x⟩, ⟨t, y⟩⟩, h⟩
  cases s <;> cases t
  · exact (algebraicGraph_not_adj_same c false x y h).elim
  · exact ⟨⟨(x, y), (algebraicGraph_adj_false_true c x y).mp h⟩, rfl⟩
  · refine ⟨⟨(y, x), (algebraicGraph_adj_true_false c y x).mp h⟩, ?_⟩
    apply Subtype.ext
    exact Sym2.eq_swap
  · exact (algebraicGraph_not_adj_same c true x y h).elim

/-- Edges are in bijection with ordered zero pairs, with no factor of two. -/
noncomputable def algebraicGraphEdgeEquiv :
    AlgebraicEdge c ≃ (algebraicGraph a b d c).edgeSet :=
  Equiv.ofBijective (algebraicGraphEdge c)
    ⟨algebraicGraphEdge_injective c, algebraicGraphEdge_surjective c⟩

@[simp]
theorem algebraicGraphEdgeEquiv_apply (e : AlgebraicEdge c) :
    algebraicGraphEdgeEquiv c e = algebraicGraphEdge c e := rfl

/-- Instance-independent counting of unordered edges. -/
theorem natCard_algebraicGraph_edges :
    Nat.card (algebraicGraph a b d c).edgeSet = Nat.card (AlgebraicEdge c) :=
  Nat.card_congr (algebraicGraphEdgeEquiv c).symm

theorem card_algebraicGraph_edgeFinset [Fintype (algebraicGraph a b d c).edgeSet] :
    (algebraicGraph a b d c).edgeFinset.card = Nat.card (AlgebraicEdge c) := by
  rw [← natCard_algebraicGraph_edges c, Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet]

/-- The same count written as the number of solutions of the evaluation equations. -/
theorem natCard_algebraicGraph_edges_eq_zeroPairs :
    Nat.card (algebraicGraph a b d c).edgeSet =
      Nat.card {p : (Fin b → K) × (Fin b → K) //
        ∀ i, eval (edgePoint b p.1 p.2) (paramPolynomials a (2 * b) d c i) = 0} :=
  natCard_algebraicGraph_edges c

end AlgebraicGraph

/-- Over a field of size `q`, the graph has exactly `2 * q^b` vertices. -/
@[simp]
theorem card_algebraicGraph_vertices (K : Type*) [Fintype K] (b : ℕ) :
    Fintype.card (Bool × (Fin b → K)) = 2 * Fintype.card K ^ b := by
  simp

section ChangeOfScalars

variable {K L : Type*} [CommSemiring K] [CommSemiring L] {a b d : ℕ}

/-- Compatibility of the edge equations with a change of coefficient ring. -/
theorem eval_paramPolynomials_edgePoint_map (f : K →+* L)
    (c : PolynomialCoeffIndex a (2 * b) d → K) (x y : Fin b → K) (i : Fin a) :
    eval (edgePoint b (f ∘ x) (f ∘ y))
        (paramPolynomials a (2 * b) d (f ∘ c) i) =
      f (eval (edgePoint b x y) (paramPolynomials a (2 * b) d c i)) := by
  rw [edgePoint_map]
  change eval (f ∘ edgePoint b x y)
    (paramPolynomials a (2 * b) d (fun j => f (c j)) i) = _
  rw [← map_paramPolynomials, eval_map, ← eval₂_comp]

/-- An injective scalar map both preserves and reflects adjacency. -/
theorem algebraicGraph_map_adj_iff (f : K →+* L) (hf : Function.Injective f)
    (c : PolynomialCoeffIndex a (2 * b) d → K) (v w : Bool × (Fin b → K)) :
    (algebraicGraph a b d (f ∘ c)).Adj (v.1, f ∘ v.2) (w.1, f ∘ w.2) ↔
      (algebraicGraph a b d c).Adj v w := by
  have hz (z : K) : f z = 0 ↔ z = 0 := by
    rw [← f.map_zero, hf.eq_iff]
  simp only [algebraicGraph, eval_paramPolynomials_edgePoint_map, hz]

/-- Scalar extension gives an induced graph embedding, hence also an ordinary copy. -/
def algebraicGraphMapEmbedding (f : K →+* L) (hf : Function.Injective f)
    (c : PolynomialCoeffIndex a (2 * b) d → K) :
    algebraicGraph a b d c ↪g algebraicGraph a b d (f ∘ c) where
  toFun v := (v.1, f ∘ v.2)
  inj' := by
    intro v w h
    apply Prod.ext
    · exact congrArg (fun p : Bool × (Fin b → L) => p.1) h
    · funext j
      exact hf (congrFun (congrArg (fun p : Bool × (Fin b → L) => p.2) h) j)
  map_rel_iff' := fun {v w} => algebraicGraph_map_adj_iff f hf c v w

@[simp]
theorem algebraicGraphMapEmbedding_apply (f : K →+* L) (hf : Function.Injective f)
    (c : PolynomialCoeffIndex a (2 * b) d → K) (v : Bool × (Fin b → K)) :
    algebraicGraphMapEmbedding f hf c v = (v.1, f ∘ v.2) := rfl

end ChangeOfScalars

namespace RootedGraph

variable {R U K : Type*} (F : RootedGraph R U)

instance algebraicOrientedEdgeFinite [Finite R] [Finite U] (fc : F.Bicoloring) :
    Finite (F.OrientedEdge fc) := by
  unfold OrientedEdge
  infer_instance

noncomputable instance (priority := 100) algebraicOrientedEdgeFintype [Finite R] [Finite U] (fc : F.Bicoloring) :
    Fintype (F.OrientedEdge fc) := Fintype.ofFinite _

/-- The vertex map determined by a coloring, root coordinates, and nonroot coordinates. -/
def fiberVertex (fc : F.Bicoloring) {b : ℕ} (w : R → Fin b → K)
    (x : U → Fin b → K) (v : R ⊕ U) : Bool × (Fin b → K) :=
  (fc v, Sum.elim w x v)

@[simp]
theorem fiberVertex_inl (fc : F.Bicoloring) {b : ℕ} (w : R → Fin b → K)
    (x : U → Fin b → K) (r : R) :
    F.fiberVertex fc w x (.inl r) = (fc (.inl r), w r) := rfl

@[simp]
theorem fiberVertex_inr (fc : F.Bicoloring) {b : ℕ} (w : R → Fin b → K)
    (x : U → Fin b → K) (u : U) :
    F.fiberVertex fc w x (.inr u) = (fc (.inr u), x u) := rfl

section Fibers

variable [CommSemiring K] (fc : F.Bicoloring) (a b d : ℕ)

/-- The fixed-root fiber of ordinary (not necessarily induced) copies of `F`.
All edges are oriented from `false` to `true` using `fc`. -/
def rootFiber (c : PolynomialCoeffIndex a (2 * b) d → K)
    (w : R → Fin b → K) : Set (U → Fin b → K) :=
  {x | Function.Injective (F.fiberVertex fc w x) ∧
    ∀ (i : Fin a) (e : F.OrientedEdge fc),
      eval (edgePoint b (Sum.elim w x e.val.1) (Sum.elim w x e.val.2))
        (paramPolynomials a (2 * b) d c i) = 0}

variable {a b d}
variable (c : PolynomialCoeffIndex a (2 * b) d → K)
  (w : R → Fin b → K) (x : U → Fin b → K)

/-- The oriented equations impose exactly preservation of all graph edges. -/
theorem fiberVertex_map_adj_iff :
    (∀ v v', F.graph.Adj v v' →
      (algebraicGraph a b d c).Adj (F.fiberVertex fc w x v) (F.fiberVertex fc w x v')) ↔
    ∀ (i : Fin a) (e : F.OrientedEdge fc),
      eval (edgePoint b (Sum.elim w x e.val.1) (Sum.elim w x e.val.2))
        (paramPolynomials a (2 * b) d c i) = 0 := by
  constructor
  · intro h i e
    have he := h e.val.1 e.val.2 e.property.1
    simp only [fiberVertex, e.property.2.1, e.property.2.2,
      algebraicGraph_adj_false_true] at he
    exact he i
  · intro h v v' hv
    rcases F.adj_color_cases fc hv with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
    · have he := fun i => h i (⟨(v, v'), hv, hc, hc'⟩ : F.OrientedEdge fc)
      simpa only [fiberVertex, hc, hc', algebraicGraph_adj_false_true] using he
    · have he := fun i => h i (⟨(v', v), hv.symm, hc', hc⟩ : F.OrientedEdge fc)
      simpa only [fiberVertex, hc, hc', algebraicGraph_adj_true_false] using he

/-- Membership as injectivity and edge preservation. -/
theorem mem_rootFiber_iff_map_adj :
    x ∈ F.rootFiber fc a b d c w ↔
      Function.Injective (F.fiberVertex fc w x) ∧
        ∀ v v', F.graph.Adj v v' →
          (algebraicGraph a b d c).Adj
            (F.fiberVertex fc w x v) (F.fiberVertex fc w x v') := by
  exact and_congr_right fun _ => (F.fiberVertex_map_adj_iff fc c w x).symm

/-- Package a fiber point as an injective graph homomorphism. -/
def rootFiberCopy (x : F.rootFiber fc a b d c w) :
    SimpleGraph.Copy F.graph (algebraicGraph a b d c) where
  toHom := {
    toFun := F.fiberVertex fc w x.val
    map_rel' := fun {v v'} h =>
      ((F.mem_rootFiber_iff_map_adj fc c w x.val).mp x.property).2 v v' h }
  injective' := x.property.1

@[simp]
theorem rootFiberCopy_apply (x : F.rootFiber fc a b d c w) (v : R ⊕ U) :
    F.rootFiberCopy fc c w x v = F.fiberVertex fc w x.val v := rfl

/-- A point lies in the fiber precisely when its prescribed vertex map is a copy. -/
theorem mem_rootFiber_iff_exists_copy :
    x ∈ F.rootFiber fc a b d c w ↔
      ∃ f : SimpleGraph.Copy F.graph (algebraicGraph a b d c),
        ∀ v, f v = F.fiberVertex fc w x v := by
  constructor
  · intro hx
    exact ⟨F.rootFiberCopy fc c w ⟨x, hx⟩, fun _ => rfl⟩
  · rintro ⟨f, hf⟩
    rw [F.mem_rootFiber_iff_map_adj]
    constructor
    · intro v v' h
      apply f.injective
      simpa only [SimpleGraph.Copy.toHom_apply, hf] using h
    · intro v v' hv
      simpa only [SimpleGraph.Copy.toHom_apply, hf] using f.toHom.map_rel hv

/-- The same characterization with the injective homomorphism and its root and
nonroot values written out explicitly. -/
theorem mem_rootFiber_iff_exists_injective_hom :
    x ∈ F.rootFiber fc a b d c w ↔
      ∃ f : F.graph →g algebraicGraph a b d c,
        Function.Injective f ∧
          (∀ r, f (.inl r) = (fc (.inl r), w r)) ∧
          (∀ u, f (.inr u) = (fc (.inr u), x u)) := by
  rw [F.mem_rootFiber_iff_exists_copy]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.toHom, f.injective, fun r => hf (.inl r), fun u => hf (.inr u)⟩
  · rintro ⟨f, hf, hr, hu⟩
    refine ⟨f.toCopy hf, ?_⟩
    rintro (r | u)
    · exact hr r
    · exact hu u

/-- Recover a fiber point from any color-respecting copy with the prescribed roots. -/
theorem copyCoordinates_mem_rootFiber
    (f : SimpleGraph.Copy F.graph (algebraicGraph a b d c))
    (hf : ∀ v, (f v).1 = fc v) (hw : ∀ r, (f (.inl r)).2 = w r) :
    (fun u => (f (.inr u)).2) ∈ F.rootFiber fc a b d c w := by
  apply (F.mem_rootFiber_iff_exists_copy fc c w _).mpr
  refine ⟨f, ?_⟩
  intro v
  apply Prod.ext
  · exact hf v
  · cases v with
    | inl r => exact hw r
    | inr u => rfl

/-- Fibers are exactly the color-respecting copies with the prescribed root values. -/
def rootFiberCopyEquiv :
    F.rootFiber fc a b d c w ≃
      {f : SimpleGraph.Copy F.graph (algebraicGraph a b d c) //
        (∀ v, (f v).1 = fc v) ∧ ∀ r, (f (.inl r)).2 = w r} where
  toFun x := ⟨F.rootFiberCopy fc c w x, fun _ => rfl, fun _ => rfl⟩
  invFun f := ⟨fun u => (f.val (.inr u)).2,
    F.copyCoordinates_mem_rootFiber fc c w f.val f.property.1 f.property.2⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv f := by
    apply Subtype.ext
    apply SimpleGraph.Copy.ext
    intro v
    apply Prod.ext
    · exact (f.property.1 v).symm
    · cases v with
      | inl r => exact (f.property.2 r).symm
      | inr u => rfl

/-- In a fiber, different oriented source edges give different evaluation points.
This is the distinctness hypothesis needed for polynomial interpolation. -/
theorem rootFiber_edgePoint_injective (hx : x ∈ F.rootFiber fc a b d c w) :
    Function.Injective (fun e : F.OrientedEdge fc =>
      edgePoint b (Sum.elim w x e.val.1) (Sum.elim w x e.val.2)) := by
  intro e e' h
  obtain ⟨h₁, h₂⟩ := edgePoint_eq_iff.mp h
  apply Subtype.ext
  apply Prod.ext
  · apply hx.1
    apply Prod.ext
    · exact e.property.2.1.trans e'.property.2.1.symm
    · exact h₁
  · apply hx.1
    apply Prod.ext
    · exact e.property.2.2.trans e'.property.2.2.symm
    · exact h₂

end Fibers

/-- Coefficients and flattened root coordinates form the parameter block. -/
abbrev FiberParameterIndex (R : Type*) (a b d : ℕ) :=
  PolynomialCoeffIndex a (2 * b) d ⊕ (R × Fin b)

/-- Flattened nonroot coordinates form the fiber block. -/
abbrev FiberInteriorIndex (U : Type*) (b : ℕ) := U × Fin b

/-- All coordinates, with parameters on the left and fiber coordinates on the right. -/
abbrev FiberCoordinateIndex (R U : Type*) (a b d : ℕ) :=
  FiberParameterIndex R a b d ⊕ FiberInteriorIndex U b

/-- Select a vertex coordinate from the combined parameter/interior coordinate space. -/
def fiberVertexCoordinate (a b d : ℕ) (v : R ⊕ U) (j : Fin b) :
    FiberCoordinateIndex R U a b d :=
  match v with
  | .inl r => .inl (.inr (r, j))
  | .inr u => .inr (u, j)

theorem eval_fiberVertexCoordinate (a b d : ℕ)
    (z : FiberCoordinateIndex R U a b d → K) (v : R ⊕ U) :
    (fun j => z (fiberVertexCoordinate a b d v j)) =
      Sum.elim (fun r j => z (.inl (.inr (r, j)))) (fun u j => z (.inr (u, j))) v := by
  cases v <;> rfl

/-- Select the concatenated endpoint coordinates of an oriented edge. -/
def fiberEdgeCoordinate (fc : F.Bicoloring) (a b d : ℕ) (e : F.OrientedEdge fc) :
    Fin (2 * b) → FiberCoordinateIndex R U a b d :=
  edgePoint b (fiberVertexCoordinate a b d e.val.1) (fiberVertexCoordinate a b d e.val.2)

/-- These coordinate selections really evaluate to the ordered endpoint tuple. -/
theorem eval_fiberEdgeCoordinate (fc : F.Bicoloring) (a b d : ℕ)
    (z : FiberCoordinateIndex R U a b d → K) (e : F.OrientedEdge fc) :
    (fun k => z (F.fiberEdgeCoordinate fc a b d e k)) =
      edgePoint b
        (Sum.elim (fun r j => z (.inl (.inr (r, j)))) (fun u j => z (.inr (u, j))) e.val.1)
        (Sum.elim (fun r j => z (.inl (.inr (r, j)))) (fun u j => z (.inr (u, j))) e.val.2) := by
  change z ∘ edgePoint b _ _ = _
  rw [← edgePoint_map]
  simp only [Function.comp_def, eval_fiberVertexCoordinate]

/-- The constructible family whose parameters are coefficients together with roots. -/
def rootFiberFamily [CommSemiring K] (fc : F.Bicoloring) (a b d : ℕ) :
    Set (FiberCoordinateIndex R U a b d → K) :=
  {z | (fun u j => z (.inr (u, j))) ∈
    F.rootFiber fc a b d (fun e => z (.inl (.inl e))) (fun r j => z (.inl (.inr (r, j))))}

/-- The combined-coordinate family specializes to the stated fixed-root fiber. -/
@[simp]
theorem sumElim_mem_rootFiberFamily [CommSemiring K] (fc : F.Bicoloring) (a b d : ℕ)
    (c : PolynomialCoeffIndex a (2 * b) d → K) (w : R → Fin b → K)
    (x : U → Fin b → K) :
    Sum.elim (Sum.elim c (Function.uncurry w)) (Function.uncurry x) ∈
      F.rootFiberFamily fc a b d ↔ x ∈ F.rootFiber fc a b d c w := Iff.rfl

end RootedGraph

/-- Injectivity of a fixed-color coordinate map is constructible: a collision
within one color class is a finite system of coordinate equations, which is excluded.
No inequality is imposed on the coordinates of differently colored vertices. -/
theorem isPointConstructible_injective_coloredCoordinates
    {K V C σ : Type*} [Field K] [Finite V] {b : ℕ}
    (color : V → C) (v : V → Fin b → σ) :
    IsPointConstructible {z : σ → K |
      Function.Injective (fun u => (color u, fun j => z (v u j)))} := by
  let P := {p : V × V // p.1 ≠ p.2 ∧ color p.1 = color p.2}
  have h : IsPointConstructible
      (⋂ p : P, (⋂ j : Fin b,
        {z : σ → K | eval z (X (v p.val.1 j)) = eval z (X (v p.val.2 j))})ᶜ) :=
    IsPointConstructible.iInter fun p =>
      (IsPointConstructible.iInter fun j => IsPointConstructible.eq _ _).compl
  convert h using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, eval_X]
  constructor
  · intro hz p hp
    exact p.property.1 (hz (Prod.ext p.property.2 (funext hp)))
  · intro hz u u' hu
    by_contra hne
    exact hz ⟨(u, u'), hne, congrArg Prod.fst hu⟩
      (fun j => congrFun (congrArg Prod.snd hu) j)

namespace RootedGraph

variable {R U K : Type*} [Field K] [Finite R] [Finite U]
  (F : RootedGraph R U) (fc : F.Bicoloring) (a b d : ℕ)

/-- Constructibility in all coefficients, roots, and interior coordinates at once.
The equations are pulled back from the universal independently-varying point family. -/
theorem isPointConstructible_rootFiberFamily :
    IsPointConstructible (F.rootFiberFamily (K := K) fc a b d) := by
  let p : PolynomialCoeffIndex a (2 * b) d ⊕ (F.OrientedEdge fc × Fin (2 * b)) →
      MvPolynomial (FiberCoordinateIndex R U a b d) K :=
    Sum.elim (fun e => X (.inl (.inl e)))
      (fun ek => X (F.fiberEdgeCoordinate fc a b d ek.1 ek.2))
  have hi := isPointConstructible_injective_coloredCoordinates (K := K)
    (fun v => fc v) (fiberVertexCoordinate (R := R) (U := U) a b d)
  have he := (isPointConstructible_paramPolynomials_pointFamily
    (K := K) (ι := F.OrientedEdge fc) a (2 * b) d).polynomial_preimage p
  convert hi.inter he using 1
  ext z
  simp only [rootFiberFamily, rootFiber, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Set.mem_preimage, p, Sum.elim_inl, Sum.elim_inr, eval_X,
    eval_fiberVertexCoordinate, eval_fiberEdgeCoordinate]
  rfl

/-- In particular, after fixing coefficients and roots, the fiber is constructible
in the flattened interior coordinates. -/
theorem isPointConstructible_rootFiber
    (c : PolynomialCoeffIndex a (2 * b) d → K) (w : R → Fin b → K) :
    IsPointConstructible {x : FiberInteriorIndex U b → K |
      Function.curry x ∈ F.rootFiber fc a b d c w} := by
  have h := (F.isPointConstructible_rootFiberFamily (K := K) fc a b d).polynomial_preimage
    (Sum.elim (fun i => C (Sum.elim c (Function.uncurry w) i))
      (fun j : FiberInteriorIndex U b => X j))
  convert h using 1
  ext x
  simp only [Set.mem_preimage, rootFiberFamily, Set.mem_ofPred_eq,
    Sum.elim_inl, Sum.elim_inr, eval_X, eval_C]
  rfl

end RootedGraph

/-- Two Boolean colorings that agree at one vertex agree throughout its component. -/
theorem boolColoring_eq_of_reachable {V : Type*} {G : SimpleGraph V}
    (c c' : G.Coloring Bool) {u v : V} (h : G.Reachable u v)
    (hu : c u = c' u) : c v = c' v := by
  obtain ⟨p⟩ := h
  revert hu
  induction p with
  | nil => exact id
  | @cons u v w h p ih =>
    intro hu
    apply ih
    have h₁ := c.valid h
    have h₂ := c'.valid h
    cases hc : c u <;> cases hv : c v <;> cases hv' : c' v <;> simp_all

namespace RootedGraph

variable {R U K : Type*} (F : RootedGraph R U) (fc : F.Bicoloring)

/-- Reverse the two sides of a chosen bipartition. -/
def flipBicoloring : F.Bicoloring :=
  Coloring.mk (fun v => !(fc v)) (fun h he => fc.valid h (Bool.not_inj he))

@[simp]
theorem flipBicoloring_apply (v : R ⊕ U) : F.flipBicoloring fc v = !(fc v) := rfl

/-- The two possible global orientations of a chosen bipartition. -/
def orientBicoloring (s : Bool) : F.Bicoloring :=
  match s with
  | false => fc
  | true => F.flipBicoloring fc

@[simp]
theorem orientBicoloring_false : F.orientBicoloring fc false = fc := rfl

@[simp]
theorem orientBicoloring_true : F.orientBicoloring fc true = F.flipBicoloring fc := rfl

/-- Connected graphs have just the two orientations of any Boolean coloring. -/
theorem exists_bicoloring_orientation (hF : F.graph.Connected) (fc' : F.Bicoloring) :
    ∃ s : Bool, ∀ v, fc' v = F.orientBicoloring fc s v := by
  obtain ⟨v₀⟩ := hF.nonempty
  by_cases h : fc' v₀ = fc v₀
  · exact ⟨false, fun v => boolColoring_eq_of_reachable fc' fc (hF v₀ v) h⟩
  · have h' : fc' v₀ = !(fc v₀) := by
      cases hc' : fc' v₀ <;> cases hc : fc v₀ <;> simp_all
    exact ⟨true, fun v =>
      boolColoring_eq_of_reachable fc' (F.flipBicoloring fc) (hF v₀ v) h'⟩

theorem powerColoring_orientBicoloring (s : Bool) (t : ℕ) :
    F.powerColoring (F.orientBicoloring fc s) t =
      (F.power t).orientBicoloring (F.powerColoring fc t) s := by
  cases s <;> rfl

section PowerCopies

variable [CommSemiring K] {a b d t : ℕ}
  {c : PolynomialCoeffIndex a (2 * b) d → K}

/-- Root coordinates inherited from a copy of a rooted power. -/
def powerCopyRootCoordinates
    (f : SimpleGraph.Copy (F.power t).graph (algebraicGraph a b d c)) : R → Fin b → K :=
  fun r => (f (.inl r)).2

/-- The interior coordinates of the `i`-th canonical source copy. -/
def powerCopyFiberPoint
    (f : SimpleGraph.Copy (F.power t).graph (algebraicGraph a b d c))
    (i : Fin t) : U → Fin b → K :=
  fun u => (f (.inr (i, u))).2

/-- Once an orientation is fixed, every canonical copy yields a point of the
same fixed-root fiber. No connectedness assumption is needed for this step. -/
theorem powerCopyFiberPoint_mem
    (f : SimpleGraph.Copy (F.power t).graph (algebraicGraph a b d c))
    (hf : ∀ v, (f v).1 = F.powerColoring fc t v) (i : Fin t) :
    F.powerCopyFiberPoint f i ∈ F.rootFiber fc a b d c (F.powerCopyRootCoordinates f) := by
  have hc : ∀ v, (f.comp (F.powerCopy i) v).1 = fc v := by
    intro v
    change (f (copyVertex i v)).1 = fc v
    rw [hf, F.powerColoring_copyVertex]
  exact F.copyCoordinates_mem_rootFiber fc c (F.powerCopyRootCoordinates f)
    (f.comp (F.powerCopy i)) hc (fun _ => rfl)

/-- With at least one nonroot, different canonical copies yield distinct fiber points. -/
theorem powerCopyFiberPoint_injective [Nonempty U]
    (f : SimpleGraph.Copy (F.power t).graph (algebraicGraph a b d c))
    (hf : ∀ v, (f v).1 = F.powerColoring fc t v) :
    Function.Injective (F.powerCopyFiberPoint f) := by
  obtain ⟨u⟩ := ‹Nonempty U›
  intro i j hij
  have he : f (.inr (i, u)) = f (.inr (j, u)) := by
    apply Prod.ext
    · rw [hf, hf]
      rfl
    · exact congrFun hij u
  exact congrArg Prod.fst (Sum.inr.inj (f.injective he))

/-- Connectedness and a shared root force a single global orientation in every
positive power. -/
theorem powerCopy_orientation [Nonempty R] (hF : F.graph.Connected) (ht : 0 < t)
    (f : SimpleGraph.Copy (F.power t).graph (algebraicGraph a b d c)) :
    ∃ s : Bool, ∀ v, (f v).1 = F.powerColoring (F.orientBicoloring fc s) t v := by
  let g : (F.power t).Bicoloring := (algebraicGraphBicoloring c).comp f.toHom
  obtain ⟨s, hs⟩ := (F.power t).exists_bicoloring_orientation
    (F.powerColoring fc t) (F.power_connected ht hF) g
  refine ⟨s, fun v => ?_⟩
  rw [F.powerColoring_orientBicoloring]
  exact hs v

/-- A copy of the `t`-th power supplies `t` distinct points in one of the two
oriented fibers, all with the inherited root coordinates. This also includes `t = 0`.

The hypothesis `Nonempty U` is necessary: a connected one-root graph with no
nonroots has identical powers, but its coordinate fiber has at most one point. -/
theorem powerCopy_gives_distinct_rootFiber_points [Nonempty R] [Nonempty U]
    (hF : F.graph.Connected)
    (f : SimpleGraph.Copy (F.power t).graph (algebraicGraph a b d c)) :
    ∃ s : Bool, Function.Injective (F.powerCopyFiberPoint f) ∧
      ∀ i, F.powerCopyFiberPoint f i ∈
        F.rootFiber (F.orientBicoloring fc s) a b d c (F.powerCopyRootCoordinates f) := by
  by_cases ht : t = 0
  · subst t
    refine ⟨false, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  · obtain ⟨s, hs⟩ := F.powerCopy_orientation fc hF (Nat.pos_of_ne_zero ht) f
    exact ⟨s, F.powerCopyFiberPoint_injective (F.orientBicoloring fc s) f hs,
      fun i => F.powerCopyFiberPoint_mem (F.orientBicoloring fc s) f hs i⟩

/-- An embedding formulation suitable for cardinality arguments. -/
theorem exists_rootFiber_embedding_of_powerCopy [Nonempty R] [Nonempty U]
    (hF : F.graph.Connected)
    (f : SimpleGraph.Copy (F.power t).graph (algebraicGraph a b d c)) :
    ∃ s : Bool, Nonempty (Fin t ↪
      F.rootFiber (F.orientBicoloring fc s) a b d c (F.powerCopyRootCoordinates f)) := by
  obtain ⟨s, hi, hm⟩ := F.powerCopy_gives_distinct_rootFiber_points fc hF f
  refine ⟨s, ⟨⟨fun i => ⟨F.powerCopyFiberPoint f i, hm i⟩, ?_⟩⟩⟩
  intro i j h
  exact hi (congrArg Subtype.val h)

/-- Ordinary containment of a power forces one of the two orientations to have a
fiber with `t` distinct points. The root tuple is not prescribed in advance. -/
theorem exists_rootFiber_embedding_of_power_isContained [Nonempty R] [Nonempty U]
    (hF : F.graph.Connected)
    (h : (F.power t).graph.IsContained (algebraicGraph a b d c)) :
    ∃ (s : Bool) (w : R → Fin b → K),
      Nonempty (Fin t ↪ F.rootFiber (F.orientBicoloring fc s) a b d c w) := by
  obtain ⟨f⟩ := h
  obtain ⟨s, hs⟩ := F.exists_rootFiber_embedding_of_powerCopy fc hF f
  exact ⟨s, F.powerCopyRootCoordinates f, hs⟩

/-- The numerical consequence when the two relevant fibers are finite.
Finiteness is explicit, since `Set.ncard` is zero on an infinite set. -/
theorem exists_le_rootFiber_ncard_of_powerCopy [Nonempty R] [Nonempty U]
    (hF : F.graph.Connected)
    (f : SimpleGraph.Copy (F.power t).graph (algebraicGraph a b d c))
    (hfinite : ∀ s : Bool,
      (F.rootFiber (F.orientBicoloring fc s) a b d c (F.powerCopyRootCoordinates f)).Finite) :
    ∃ s : Bool,
      t ≤ (F.rootFiber (F.orientBicoloring fc s) a b d c (F.powerCopyRootCoordinates f)).ncard := by
  obtain ⟨s, ⟨e⟩⟩ := F.exists_rootFiber_embedding_of_powerCopy fc hF f
  let := (hfinite s).fintype
  exact ⟨s, by simpa only [Nat.card_fin, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective e e.injective⟩

end PowerCopies

end RootedGraph

end Erdos571Proof
