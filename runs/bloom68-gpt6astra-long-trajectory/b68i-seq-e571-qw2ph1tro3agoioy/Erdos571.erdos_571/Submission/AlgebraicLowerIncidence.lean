import Submission.AlgebraicLowerUnion
import Submission.AlgebraicLowerLinearDimension
import Submission.AlgebraicLowerBadLocus

/-!
# The graph incidence family for the random algebraic lower bound

The host has two tagged copies of affine `b`-space. Its edges are the common zeros
of a complete block of bounded-degree polynomials. We use *all* proper two-colorings
of the source graph, so no connectedness or uniqueness-of-bipartition hypothesis is
hidden in the construction.

The parameter algebra contains both polynomial coefficients and root coordinates.
Nonroot coordinates are relative affine variables. Same-side vertex collisions,
including root--nonroot and root--root collisions, are removed by finitely many
principal charts. Polynomial bases and interpolation are reused from
`AlgebraicLowerLinearDimension`; graph powers and balanced unions are not redefined.

The rootwise tensor-power dimension bound is proved in every prime quotient's function
field. Actual equalities of image vertices encode arbitrary overlaps, without explicit
identification partitions. Applying the completed bad-locus module then bounds the
number of bad coefficient/root tuples uniformly over finite extensions of `F₂`.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace Erdos571.AlgebraicLower.Incidence

open MvPolynomial SimpleGraph LinearDimension

/-- The fixed ground field. All the family equations are defined over this field. -/
abbrev GroundField := ZMod 2

/-- An ordered left/right pair has `2*b` coordinates. -/
abbrev EdgeVariable (b : ℕ) := Fin b ⊕ Fin b

/-- Complete coefficient blocks, in the field-independent monomial indexing already
used by the linear-dimension theorem. -/
abbrev Coefficients (κ : Type*) (b d : ℕ) (K : Type*) :=
  κ → DegreeMonomial (EdgeVariable b) d → K

/-- Tags distinguish the two parts even when their coordinate vectors coincide. -/
abbrev Vertex (b : ℕ) (K : Type*) := Bool × (Fin b → K)

section Host

variable {κ K : Type*} {b d : ℕ}

/-- Orient a pair from the `false` part to the `true` part. It is used only for
pairs with different tags. -/
def edgePoint (x y : Vertex b K) : EdgeVariable b → K :=
  if x.1 then Sum.elim y.2 x.2 else Sum.elim x.2 y.2

theorem edgePoint_swap {x y : Vertex b K} (h : x.1 ≠ y.1) :
    edgePoint y x = edgePoint x y := by
  rcases x with ⟨s, x⟩
  rcases y with ⟨t, y⟩
  cases s <;> cases t <;> simp_all [edgePoint]

/-- The universal bipartite polynomial graph specialized at a coefficient tuple.
Containment below means injective homomorphism, not induced containment. -/
def polynomialGraph [CommRing K] (c : Coefficients κ b d K) :
    SimpleGraph (Vertex b K) where
  Adj x y := x.1 ≠ y.1 ∧ ∀ j, eval (edgePoint x y) (coefficientPolynomial d (c j)) = 0
  symm.symm := fun _ _ h => ⟨h.1.symm, by simpa only [edgePoint_swap h.1] using h.2⟩
  loopless.irrefl := fun _ h => h.1 rfl

@[simp] theorem polynomialGraph_adj_left_right [CommRing K]
    (c : Coefficients κ b d K) (x y : Fin b → K) :
    (polynomialGraph c).Adj (false, x) (true, y) ↔
      ∀ j, eval (Sum.elim x y) (coefficientPolynomial d (c j)) = 0 := by
  simp [polynomialGraph, edgePoint]

/-- The part tag is a proper coloring of every specialization. -/
def sideColoring [CommRing K] (c : Coefficients κ b d K) :
    (polynomialGraph c).Coloring Bool :=
  Coloring.mk Prod.fst fun h => h.1

theorem polynomialGraph_isBipartite [CommRing K] (c : Coefficients κ b d K) :
    (polynomialGraph c).IsBipartite := by
  simpa using (sideColoring c).colorable

/-- Each tagged part is exactly affine `b`-space. -/
def partEquiv (s : Bool) : {x : Vertex b K // x.1 = s} ≃ (Fin b → K) where
  toFun x := x.1.2
  invFun x := ⟨(s, x), rfl⟩
  left_inv := by rintro ⟨⟨t, x⟩, rfl⟩; rfl
  right_inv := fun _ => rfl

theorem card_part [Fintype K] (s : Bool) :
    Fintype.card {x : Vertex b K // x.1 = s} = Fintype.card K ^ b := by
  classical
  simpa using Fintype.card_congr (partEquiv (b := b) (K := K) s)

theorem card_vertex [Fintype K] :
    Fintype.card (Vertex b K) = 2 * Fintype.card K ^ b := by
  simp [Vertex]

/-- Every ordinary graph copy induces one of our proper colorings, also for a
disconnected source graph and for sources with isolated vertices. -/
def copyColoring {V : Type*} {F : SimpleGraph V} [CommRing K]
    {c : Coefficients κ b d K} (f : SimpleGraph.Copy F (polynomialGraph c)) :
    F.Coloring Bool :=
  (sideColoring c).comp f.toHom

@[simp] theorem copyColoring_apply {V : Type*} {F : SimpleGraph V} [CommRing K]
    {c : Coefficients κ b d K} (f : SimpleGraph.Copy F (polynomialGraph c)) (v : V) :
    copyColoring f v = (f v).1 := rfl

/-- Taking all proper colorings costs at most `2^|V|`, not just two orientations. -/
theorem card_colorings_le {V : Type*} [Fintype V] (F : SimpleGraph V) :
    Fintype.card (F.Coloring Bool) ≤ 2 ^ Fintype.card V := by
  classical
  simpa only [Fintype.card_fun, Fintype.card_bool] using
    Fintype.card_le_of_injective (fun χ : F.Coloring Bool => (χ : V → Bool))
      RelHom.coe_fn_injective

end Host

section SourceEdges

variable {V : Type*} (F : SimpleGraph V) (χ : F.Coloring Bool)

/-- One orientation of each edge, always from `false` to `true`. -/
def OrientedEdge :=
  {p : V × V // F.Adj p.1 p.2 ∧ χ p.1 = false ∧ χ p.2 = true}

instance [Fintype V] : Fintype (OrientedEdge F χ) :=
  Fintype.ofInjective (fun e => e.1) Subtype.val_injective

/-- Forgetting the orientation gives the usual unordered graph edge. -/
def orientedEdgeMap (e : OrientedEdge F χ) : F.edgeSet :=
  ⟨s(e.1.1, e.1.2), e.2.1⟩

theorem orientedEdgeMap_injective : Function.Injective (orientedEdgeMap F χ) := by
  intro e f h
  have hpair := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases hpair with h | h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have hft : (false : Bool) = true :=
      e.2.2.1.symm.trans ((congrArg χ h.1).trans f.2.2.2)
    cases hft

theorem orientedEdgeMap_surjective : Function.Surjective (orientedEdgeMap F χ) := by
  rintro ⟨⟨v, w⟩, h⟩
  have hne := χ.valid h
  cases hv : χ v <;> cases hw : χ w
  · exact (hne (hv.trans hw.symm)).elim
  · exact ⟨⟨(v, w), h, hv, hw⟩, rfl⟩
  · refine ⟨⟨(w, v), h.symm, hw, hv⟩, ?_⟩
    exact Subtype.ext Sym2.eq_swap
  · exact (hne (hv.trans hw.symm)).elim

/-- Edge equations are not duplicated: there is one oriented point per unordered edge. -/
def orientedEdgeEquiv : OrientedEdge F χ ≃ F.edgeSet :=
  Equiv.ofBijective (orientedEdgeMap F χ)
    ⟨orientedEdgeMap_injective F χ, orientedEdgeMap_surjective F χ⟩

theorem card_orientedEdge [Fintype V] [Fintype F.edgeSet] :
    Fintype.card (OrientedEdge F χ) = Fintype.card F.edgeSet :=
  Fintype.card_congr (orientedEdgeEquiv F χ)

end SourceEdges

section Coordinates

variable {V κ K : Type*} {b d : ℕ} {F : SimpleGraph V} (χ : F.Coloring Bool)

/-- Attach a fixed proper coloring to the coordinate vectors. -/
def tagged (x : V → Fin b → K) (v : V) : Vertex b K := (χ v, x v)

/-- The actual edge equations at a vertex-coordinate assignment. -/
def EdgeEquations [CommRing K] (c : Coefficients κ b d K) (x : V → Fin b → K) : Prop :=
  ∀ (e : OrientedEdge F χ) j,
    eval (Sum.elim (x e.1.1) (x e.1.2)) (coefficientPolynomial d (c j)) = 0

/-- Collision-free solutions produce ordinary (not necessarily induced) graph copies. -/
def copyOfCoordinates [CommRing K] (c : Coefficients κ b d K) (x : V → Fin b → K)
    (hinj : Function.Injective (tagged χ x)) (hzero : EdgeEquations χ c x) :
    SimpleGraph.Copy F (polynomialGraph c) where
  toHom :=
    { toFun := tagged χ x
      map_rel' := by
        intro v w h
        refine ⟨χ.valid h, ?_⟩
        have hne := χ.valid h
        cases hv : χ v <;> cases hw : χ w
        · exact (hne (hv.trans hw.symm)).elim
        · simpa only [tagged, edgePoint, hv, Bool.false_eq_true, ↓reduceIte] using
            hzero ⟨(v, w), h, hv, hw⟩
        · simpa only [tagged, edgePoint, hv, ↓reduceIte] using
            hzero ⟨(w, v), h.symm, hw, hv⟩
        · exact (hne (hv.trans hw.symm)).elim }
  injective' := hinj

@[simp] theorem copyOfCoordinates_apply [CommRing K] (c : Coefficients κ b d K)
    (x : V → Fin b → K) (hinj : Function.Injective (tagged χ x))
    (hzero : EdgeEquations χ c x) (v : V) :
    copyOfCoordinates χ c x hinj hzero v = tagged χ x v := rfl

/-- A color-preserving copy satisfies exactly our oriented edge equations. -/
theorem edgeEquations_of_copy [CommRing K] {c : Coefficients κ b d K}
    (f : SimpleGraph.Copy F (polynomialGraph c)) (hχ : ∀ v, (f v).1 = χ v) :
    EdgeEquations χ c (fun v => (f v).2) := by
  intro e j
  have h := (f.toHom.map_adj e.2.1).2 j
  change eval (edgePoint (f e.1.1) (f e.1.2)) (coefficientPolynomial d (c j)) = 0 at h
  simpa only [edgePoint, hχ, e.2.2.1, Bool.false_eq_true, ↓reduceIte] using h

end Coordinates

section PrincipalCover

variable {V K : Type*} {b : ℕ} {F : SimpleGraph V} (χ : F.Coloring Bool)

/-- All distinct same-side pairs, not just pairs of nonroots. Ordered pairs
avoid choosing an ordering on the source vertex type; repetitions in the product
are harmless and do not duplicate the edge equations. -/
def CollisionPair := {p : V × V // p.1 ≠ p.2 ∧ χ p.1 = χ p.2}

instance [Fintype V] : Fintype (CollisionPair χ) :=
  Fintype.ofInjective (fun p => p.1) Subtype.val_injective

/-- A finite chart chooses a separating coordinate for every collision pair.
If `b = 0`, this type is empty unless there are no collision pairs. -/
abbrev Chart (b : ℕ) := CollisionPair χ → Fin b

instance [Fintype V] : Fintype (Chart χ b) := by
  classical
  infer_instance

/-- The principal open defining a collision-free chart. -/
def chartDelta [Fintype V] [CommRing K] (γ : Chart χ b) (x : V → Fin b → K) : K :=
  ∏ p : CollisionPair χ, (x p.1.1 (γ p) - x p.1.2 (γ p))

theorem chartDelta_ne_zero_iff [Fintype V] [Field K]
    (γ : Chart χ b) (x : V → Fin b → K) :
    chartDelta χ γ x ≠ 0 ↔ ∀ p : CollisionPair χ, x p.1.1 (γ p) ≠ x p.1.2 (γ p) := by
  classical
  simp only [chartDelta, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies,
    sub_ne_zero]

/-- Each principal chart imposes full injectivity of the tagged vertex map. -/
theorem injective_of_chartDelta_ne_zero [Fintype V] [Field K]
    (γ : Chart χ b) (x : V → Fin b → K) (hΔ : chartDelta χ γ x ≠ 0) :
    Function.Injective (tagged χ x) := by
  intro v w h
  by_contra hvw
  let p : CollisionPair χ := ⟨(v, w), hvw, congrArg Prod.fst h⟩
  exact (chartDelta_ne_zero_iff χ γ x).mp hΔ p
    (congrFun (congrArg Prod.snd h) (γ p))

/-- The finite principal charts cover *all* injective assignments, over every field.
No assumption on its cardinality and no algebraic-closedness assumption is needed. -/
theorem exists_chart_iff_injective [Fintype V] [Field K] (x : V → Fin b → K) :
    (∃ γ : Chart χ b, chartDelta χ γ x ≠ 0) ↔ Function.Injective (tagged χ x) := by
  classical
  constructor
  · rintro ⟨γ, hγ⟩
    exact injective_of_chartDelta_ne_zero χ γ x hγ
  · intro hx
    have hsep (p : CollisionPair χ) : ∃ j, x p.1.1 j ≠ x p.1.2 j := by
      by_contra h
      push Not at h
      exact p.2.1 (hx (Prod.ext p.2.2 (funext h)))
    choose γ hγ using hsep
    exact ⟨γ, (chartDelta_ne_zero_iff χ γ x).mpr hγ⟩

/-- A chart product commutes with every coefficient homomorphism. -/
theorem map_chartDelta [Fintype V] {A : Type*} [CommRing K] [CommRing A]
    (f : K →+* A) (γ : Chart χ b) (x : V → Fin b → K) :
    f (chartDelta χ γ x) = chartDelta χ γ (fun v j => f (x v j)) := by
  simp only [chartDelta, map_prod, map_sub]

end PrincipalCover

section RootedCopies

variable {R U κ K : Type*} {b d : ℕ} {F : SimpleGraph (R ⊕ U)}
  (χ : F.Coloring Bool) [CommRing K] (c : Coefficients κ b d K) (w : R → Fin b → K)

/-- Rooted, color-preserving injective copies into the actual polynomial graph.
Only the roots are fixed; the nonroots are free affine variables. -/
abbrev RootedCopy :=
  {f : SimpleGraph.Copy F (polynomialGraph c) //
    (∀ v, (f v).1 = χ v) ∧ ∀ r, (f (Sum.inl r)).2 = w r}

/-- Nonroot-coordinate solutions with all vertex collisions excluded. -/
abbrev RootedCoordinates :=
  {z : U → Fin b → K // Function.Injective (tagged χ (Sum.elim w z)) ∧
    EdgeEquations χ c (Sum.elim w z)}

theorem rootedCopy_coordinates (f : RootedCopy χ c w) (v : R ⊕ U) :
    Sum.elim w (fun u => (f.1 (Sum.inr u)).2) v = (f.1 v).2 := by
  cases v with
  | inl r => exact (f.2.2 r).symm
  | inr u => rfl

theorem rootedCopy_tagged (f : RootedCopy χ c w) (v : R ⊕ U) :
    tagged χ (Sum.elim w (fun u => (f.1 (Sum.inr u)).2)) v = f.1 v :=
  Prod.ext (f.2.1 v).symm (rootedCopy_coordinates χ c w f v)

/-- The equation-and-inequation description is equivalent to actual rooted copies,
with no induced-embedding condition and no nonisolation hypothesis. -/
def rootedCoordinatesEquiv : RootedCoordinates χ c w ≃ RootedCopy χ c w where
  toFun z := ⟨copyOfCoordinates χ c (Sum.elim w z.1) z.2.1 z.2.2,
    (fun _ => rfl), fun _ => rfl⟩
  invFun f := ⟨fun u => (f.1 (Sum.inr u)).2, by
    constructor
    · intro v w h
      rw [rootedCopy_tagged, rootedCopy_tagged] at h
      exact f.1.injective h
    · have h := edgeEquations_of_copy χ f.1 f.2.1
      simpa only [EdgeEquations, rootedCopy_coordinates] using h⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro f
    apply Subtype.ext
    apply SimpleGraph.Copy.ext
    exact rootedCopy_tagged χ c w f

end RootedCopies

/- ## A reusable principal-chart point correspondence -/

namespace PrincipalChart

variable {B σ K : Type*} [CommRing B]

/-- Impose an ideal and invert one polynomial. -/
abbrev Algebra (I : Ideal (MvPolynomial σ B)) (Δ : MvPolynomial σ B) :=
  Localization.Away (Ideal.Quotient.mk I Δ)

/-- The relative ambient coordinate map. -/
def ambientMap (I : Ideal (MvPolynomial σ B)) (Δ : MvPolynomial σ B) :
    MvPolynomial σ B →ₐ[B] Algebra I Δ :=
  (IsScalarTower.toAlgHom B (MvPolynomial σ B ⧸ I) (Algebra I Δ)).comp
    (Ideal.Quotient.mkₐ B I)

variable [Field K] [_root_.Algebra B K]

/-- Field-valued points of the explicit equations and one principal inequation. -/
abbrev Solution (I : Ideal (MvPolynomial σ B)) (Δ : MvPolynomial σ B) :=
  {x : σ → K // (∀ p ∈ I, aeval x p = 0) ∧ aeval x Δ ≠ 0}

/-- A solution extends uniquely over both the quotient and the localization. -/
def solutionHom (I : Ideal (MvPolynomial σ B)) (Δ : MvPolynomial σ B)
    (x : Solution (K := K) I Δ) : Algebra I Δ →ₐ[B] K :=
  IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I Δ)
    (f := Ideal.Quotient.liftₐ I (aeval x.1) x.2.1)
    (isUnit_iff_ne_zero.mpr (by change aeval x.1 Δ ≠ 0; exact x.2.2))

@[simp] theorem solutionHom_ambientMap (I : Ideal (MvPolynomial σ B))
    (Δ : MvPolynomial σ B) (x : Solution (K := K) I Δ) (p : MvPolynomial σ B) :
    solutionHom I Δ x (ambientMap I Δ p) = aeval x.1 p := by
  simp only [solutionHom, ambientMap, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    Ideal.Quotient.mkₐ_eq_mk, IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq]
  rfl

/-- Recover the affine coordinates of a chart point. -/
def homCoordinates (I : Ideal (MvPolynomial σ B)) (Δ : MvPolynomial σ B)
    (f : Algebra I Δ →ₐ[B] K) (i : σ) : K := f (ambientMap I Δ (X i))

theorem aeval_homCoordinates (I : Ideal (MvPolynomial σ B)) (Δ : MvPolynomial σ B)
    (f : Algebra I Δ →ₐ[B] K) :
    aeval (homCoordinates I Δ f) = f.comp (ambientMap I Δ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [homCoordinates]

/-- The recovered coordinates satisfy the equations and the inequation. -/
def homSolution (I : Ideal (MvPolynomial σ B)) (Δ : MvPolynomial σ B)
    (f : Algebra I Δ →ₐ[B] K) : Solution (K := K) I Δ :=
  ⟨homCoordinates I Δ f, by
    constructor
    · intro p hp
      rw [aeval_homCoordinates]
      change f (algebraMap _ _ (Ideal.Quotient.mk I p)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero, map_zero]
    · rw [aeval_homCoordinates]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := Algebra I Δ)
        (Ideal.Quotient.mk I Δ)).map f.toMonoidHom).ne_zero⟩

/-- Exact point correspondence, including empty or nonreduced charts.
The inverse of the principal denominator is unique in a field. -/
def homEquiv (I : Ideal (MvPolynomial σ B)) (Δ : MvPolynomial σ B) :
    (Algebra I Δ →ₐ[B] K) ≃ Solution (K := K) I Δ where
  toFun := homSolution I Δ
  invFun := solutionHom I Δ
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (Ideal.Quotient.mk I Δ))
    apply Ideal.Quotient.algHom_ext B
    apply MvPolynomial.algHom_ext
    intro i
    change solutionHom I Δ (homSolution I Δ f) (ambientMap I Δ (X i)) = _
    simp only [solutionHom_ambientMap, aeval_X]
    rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    exact (solutionHom_ambientMap I Δ x (X i)).trans (aeval_X _ _)

end PrincipalChart

/- ## The full coefficient-and-root base and its relative incidence algebras -/

/-- Both coefficient blocks and all root-coordinate blocks belong to the base. -/
abbrev ParameterVariable (R κ : Type*) (b d : ℕ) :=
  (R × Fin b) ⊕ (κ × DegreeMonomial (EdgeVariable b) d)

abbrev ParameterAlgebra (R κ : Type*) (b d : ℕ) :=
  MvPolynomial (ParameterVariable R κ b d) GroundField

/-- Only nonroot coordinates are relative variables over the parameter base. -/
abbrev AmbientAlgebra (R U κ : Type*) (b d : ℕ) :=
  MvPolynomial (U × Fin b) (ParameterAlgebra R κ b d)

section CoordinateAlgebras

variable {R U κ : Type*} {b d : ℕ}

/-- A root-coordinate parameter. -/
def rootParameter (r : R) (j : Fin b) : ParameterAlgebra R κ b d := X (.inl (r, j))

/-- A polynomial-coefficient parameter. -/
def coefficientParameter (a : κ) (t : DegreeMonomial (EdgeVariable b) d) :
    ParameterAlgebra R κ b d := X (.inr (a, t))

/-- The entire vertex-coordinate family in the relative ambient ring. -/
def vertexCoordinate : (R ⊕ U) → Fin b → AmbientAlgebra R U κ b d
  | .inl r, j => C (rootParameter r j)
  | .inr u, j => X (u, j)

/-- Coefficients pulled from the parameter base into the relative ambient ring. -/
def coefficientCoordinate (a : κ) (t : DegreeMonomial (EdgeVariable b) d) :
    AmbientAlgebra R U κ b d := C (coefficientParameter a t)

variable {F : SimpleGraph (R ⊕ U)} (χ : F.Coloring Bool)

/-- An actual polynomial equation, linear in one complete coefficient block. -/
def incidenceEquation (a : κ) (e : OrientedEdge F χ) : AmbientAlgebra R U κ b d :=
  eval (Sum.elim (vertexCoordinate e.1.1) (vertexCoordinate e.1.2))
    (coefficientPolynomial d (coefficientCoordinate a))

/-- The edge equations, once per polynomial block and once per unordered edge. -/
def incidenceIdeal (κ : Type*) (b d : ℕ) : Ideal (AmbientAlgebra R U κ b d) :=
  Ideal.span (Set.range (fun p : κ × OrientedEdge F χ => incidenceEquation χ p.1 p.2))

/-- The closed equation family before removing collisions. -/
abbrev IncidenceAlgebra (κ : Type*) (b d : ℕ) :=
  AmbientAlgebra R U κ b d ⧸ incidenceIdeal χ κ b d

variable [Fintype R] [Fintype U]

/-- The principal denominator, including differences between roots. -/
def ambientDelta (κ : Type*) (d : ℕ) (γ : Chart χ b) : AmbientAlgebra R U κ b d :=
  chartDelta χ γ vertexCoordinate

/-- An affine chart in the collision-free incidence family over `F₂`. -/
abbrev ChartAlgebra (κ : Type*) (d : ℕ) (γ : Chart χ b) :=
  PrincipalChart.Algebra (incidenceIdeal χ κ b d) (ambientDelta χ κ d γ)

/-- The natural map from the relative ambient ring to a chart. -/
def ambientToChart (κ : Type*) (d : ℕ) (γ : Chart χ b) :
    AmbientAlgebra R U κ b d →ₐ[ParameterAlgebra R κ b d] ChartAlgebra χ κ d γ :=
  PrincipalChart.ambientMap (incidenceIdeal χ κ b d) (ambientDelta χ κ d γ)

/-- These are genuine finite-type families, as required by the uniform-fibre and
bad-locus modules. No finite-fibre or dimension assumption is part of this statement. -/
theorem chart_finiteType (κ : Type*) (d : ℕ) (γ : Chart χ b) :
    Algebra.FiniteType (ParameterAlgebra R κ b d) (ChartAlgebra χ κ d γ) := by
  infer_instance

theorem parameter_finiteType [Finite κ] :
    Algebra.FiniteType GroundField (ParameterAlgebra R κ b d) := by
  infer_instance

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- The localization is also the explicit inverse-variable presentation `Δ*z = 1`.
Thus the inequality charts are honest affine coordinate algebras over the full base. -/
def chartInversePresentation (κ : Type*) (d : ℕ) (γ : Chart χ b) :
    (MvPolynomial Unit (IncidenceAlgebra χ κ b d) ⧸ Ideal.span
      {(C (Ideal.Quotient.mk (incidenceIdeal χ κ b d) (ambientDelta χ κ d γ)) :
        MvPolynomial Unit (IncidenceAlgebra χ κ b d)) * X () - 1})
      ≃ₐ[IncidenceAlgebra χ κ b d] ChartAlgebra χ κ d γ :=
  IsLocalization.Away.mvPolynomialQuotientEquiv _ _

end CoordinateAlgebras

/- ## Specialization and the field-valued chart/copy equivalence -/

section Specialization

variable {R U κ K : Type*} {b d : ℕ}

/-- Every coefficient-and-root tuple is a point of the full parameter base. -/
def parameterPoint [CommRing K] [Algebra GroundField K]
    (c : Coefficients κ b d K) (w : R → Fin b → K) :
    ParameterAlgebra R κ b d →ₐ[GroundField] K :=
  aeval (Sum.elim (Function.uncurry w) (Function.uncurry c))

@[simp] theorem parameterPoint_root [CommRing K] [Algebra GroundField K]
    (c : Coefficients κ b d K) (w : R → Fin b → K) (r : R) (j : Fin b) :
    parameterPoint c w (rootParameter r j) = w r j := by
  simp [parameterPoint, rootParameter]

@[simp] theorem parameterPoint_coefficient [CommRing K] [Algebra GroundField K]
    (c : Coefficients κ b d K) (w : R → Fin b → K) (a : κ)
    (t : DegreeMonomial (EdgeVariable b) d) :
    parameterPoint c w (coefficientParameter a t) = c a t := by
  simp [parameterPoint, coefficientParameter]

/-- Coefficients read from any field-valued point of the parameter base. -/
def coefficientsAt (R : Type*) (b d : ℕ) (K : Type*) [CommRing K]
    [Algebra (ParameterAlgebra R κ b d) K] : Coefficients κ b d K :=
  fun a t => algebraMap (ParameterAlgebra R κ b d) K (coefficientParameter a t)

/-- Roots read from the same point of the base. -/
def rootsAt (κ : Type*) (b d : ℕ) (K : Type*) [CommRing K]
    [Algebra (ParameterAlgebra R κ b d) K] : R → Fin b → K :=
  fun r j => algebraMap (ParameterAlgebra R κ b d) K (rootParameter r j)

variable [Field K] [Algebra (ParameterAlgebra R κ b d) K]
  {F : SimpleGraph (R ⊕ U)} (χ : F.Coloring Bool)

@[simp] theorem aeval_vertexCoordinate (x : U × Fin b → K) (v : R ⊕ U) (j : Fin b) :
    aeval x (vertexCoordinate (κ := κ) (d := d) v j) =
      Sum.elim (rootsAt (R := R) κ b d K) (Function.curry x) v j := by
  cases v <;> simp [vertexCoordinate, rootsAt, Function.curry]

@[simp] theorem aeval_coefficientCoordinate (x : U × Fin b → K) (a : κ)
    (t : DegreeMonomial (EdgeVariable b) d) :
    aeval x (coefficientCoordinate (R := R) (U := U) a t) =
      coefficientsAt (κ := κ) R b d K a t := by
  simp [coefficientCoordinate, coefficientsAt]

/-- Universal edge equations specialize to the defining equations of the actual graph. -/
theorem aeval_incidenceEquation (x : U × Fin b → K) (a : κ) (e : OrientedEdge F χ) :
    aeval x (incidenceEquation (b := b) (d := d) χ a e) =
      eval (Sum.elim (Sum.elim (rootsAt (R := R) κ b d K) (Function.curry x) e.1.1)
        (Sum.elim (rootsAt (R := R) κ b d K) (Function.curry x) e.1.2))
          (coefficientPolynomial d (coefficientsAt (κ := κ) R b d K a)) := by
  change (aeval x).toRingHom (eval _ (coefficientPolynomial d _)) = _
  rw [map_eval, map_coefficientPolynomial]
  congr 1
  · congr 1
    funext j
    cases j <;> simp
  · congr 1
    funext t
    exact aeval_coefficientCoordinate x a t

/-- Vanishing on the incidence ideal is precisely the graph's edge condition. -/
theorem vanishes_incidenceIdeal_iff (x : U × Fin b → K) :
    (∀ p ∈ incidenceIdeal χ κ b d, aeval x p = 0) ↔
      EdgeEquations χ (coefficientsAt (κ := κ) R b d K)
        (Sum.elim (rootsAt (R := R) κ b d K) (Function.curry x)) := by
  constructor
  · intro h e a
    rw [← aeval_incidenceEquation χ x a e]
    exact h _ (Ideal.subset_span ⟨(a, e), rfl⟩)
  · intro h
    have hI : incidenceIdeal χ κ b d ≤ RingHom.ker (aeval x).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨a, e⟩, rfl⟩
      change aeval x (incidenceEquation χ a e) = 0
      rw [aeval_incidenceEquation]
      exact h e a
    exact fun p hp => hI hp

variable [Fintype R] [Fintype U]

/-- The principal polynomial specializes to the product of selected coordinate differences. -/
theorem aeval_ambientDelta (x : U × Fin b → K) (γ : Chart χ b) :
    aeval x (ambientDelta χ κ d γ) =
      chartDelta χ γ (Sum.elim (rootsAt (R := R) κ b d K) (Function.curry x)) := by
  change (aeval x).toRingHom (chartDelta χ γ vertexCoordinate) = _
  rw [map_chartDelta]
  congr 1
  funext v j
  exact aeval_vertexCoordinate x v j

/-- On one chart, field-valued solutions are nonroot coordinates satisfying the graph
edge equations and the single principal inequation. -/
def chartHomCoordinatesEquiv (γ : Chart χ b) :
    (ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K) ≃
      {z : U → Fin b → K //
        EdgeEquations χ (coefficientsAt (κ := κ) R b d K) (Sum.elim (rootsAt (R := R) κ b d K) z) ∧
          chartDelta χ γ (Sum.elim (rootsAt (R := R) κ b d K) z) ≠ 0} :=
  (PrincipalChart.homEquiv (incidenceIdeal χ κ b d) (ambientDelta χ κ d γ)).trans
    { toFun := fun x => ⟨Function.curry x.1,
        (vanishes_incidenceIdeal_iff χ x.1).mp x.2.1,
        by simpa only [aeval_ambientDelta] using x.2.2⟩
      invFun := fun z => ⟨Function.uncurry z.1,
        (vanishes_incidenceIdeal_iff χ (Function.uncurry z.1)).mpr z.2.1,
        by rw [aeval_ambientDelta, Function.curry_uncurry]; exact z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Exact chart/copy correspondence.** Field-valued algebra maps over the full
parameter base are precisely rooted injective copies lying in this principal chart. -/
def chartHomEquiv (γ : Chart χ b) :
    (ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K) ≃
      {f : RootedCopy χ (coefficientsAt (κ := κ) R b d K) (rootsAt (R := R) κ b d K) //
        chartDelta χ γ (fun v => (f.1 v).2) ≠ 0} :=
  (chartHomCoordinatesEquiv χ γ).trans
    { toFun := fun z =>
        ⟨rootedCoordinatesEquiv χ _ _
          ⟨z.1, injective_of_chartDelta_ne_zero χ γ _ z.2.2, z.2.1⟩, z.2.2⟩
      invFun := fun f => ⟨fun u => (f.1.1 (Sum.inr u)).2,
        by
          have h := edgeEquations_of_copy χ f.1.1 f.1.2.1
          simpa only [EdgeEquations, rootedCopy_coordinates] using h,
        by rw [funext (rootedCopy_coordinates χ _ _ f.1)]; exact f.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro f
        apply Subtype.ext
        apply Subtype.ext
        apply SimpleGraph.Copy.ext
        exact rootedCopy_tagged χ _ _ f.1 }

/-- Forget the chosen chart but keep the actual graph copy. -/
def chartPointToCopy
    (p : Σ γ : Chart χ b, ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K) :
    RootedCopy χ (coefficientsAt (κ := κ) R b d K) (rootsAt (R := R) κ b d K) :=
  (chartHomEquiv χ p.1 p.2).1

/-- The finite family of chart point maps covers every rooted injective copy. -/
theorem chartPointToCopy_surjective : Function.Surjective (chartPointToCopy (κ := κ) (b := b) (d := d) (K := K) χ) := by
  intro f
  have hi : Function.Injective (tagged χ (fun v => (f.1 v).2)) := by
    intro v w h
    apply f.1.injective
    apply Prod.ext
    · exact (f.2.1 v).trans ((congrArg Prod.fst h).trans (f.2.1 w).symm)
    · have hs := congrArg Prod.snd h
      exact hs
  obtain ⟨γ, hγ⟩ := (exists_chart_iff_injective χ (fun v => (f.1 v).2)).mpr hi
  refine ⟨⟨γ, (chartHomEquiv χ γ).symm ⟨f, hγ⟩⟩, ?_⟩
  exact congrArg Subtype.val ((chartHomEquiv χ γ).apply_symm_apply ⟨f, hγ⟩)

/-- In a fixed chart, no auxiliary inverse-variable multiplicity is present. -/
theorem chartHomToCopy_injective (γ : Chart χ b) :
    Function.Injective (fun p : ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K =>
      (chartHomEquiv χ γ p).1) :=
  Subtype.val_injective.comp (chartHomEquiv χ γ).injective

theorem nonempty_rootedCopy_iff :
    Nonempty (RootedCopy χ (coefficientsAt (κ := κ) R b d K) (rootsAt (R := R) κ b d K)) ↔
      ∃ γ : Chart χ b, Nonempty (ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K) := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨⟨γ, p⟩, -⟩ := chartPointToCopy_surjective (κ := κ) (b := b) (d := d) (K := K) χ f
    exact ⟨γ, ⟨p⟩⟩
  · rintro ⟨γ, ⟨p⟩⟩
    exact ⟨chartPointToCopy χ ⟨γ, p⟩⟩

/-- Uniform chart bounds can now be transferred to actual rooted copies. -/
theorem finite_rootedCopy_of_finite_charts
    [∀ γ : Chart χ b, Finite (ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K)] :
    Finite (RootedCopy χ (coefficientsAt (κ := κ) R b d K) (rootsAt (R := R) κ b d K)) :=
  Finite.of_surjective _ (chartPointToCopy_surjective (κ := κ) (b := b) (d := d) (K := K) χ)

theorem card_rootedCopy_le_sum
    [∀ γ : Chart χ b, Finite (ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K)] :
    Nat.card (RootedCopy χ (coefficientsAt (κ := κ) R b d K) (rootsAt (R := R) κ b d K)) ≤
      ∑ γ : Chart χ b, Nat.card (ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K) := by
  classical
  have h := Nat.card_le_card_of_surjective _ (chartPointToCopy_surjective (κ := κ) (b := b) (d := d) (K := K) χ)
  rwa [Nat.card_sigma] at h

end Specialization

section ExplicitSpecialization

variable {R U κ K : Type*} [Fintype R] [Fintype U] {b d : ℕ}
  {F : SimpleGraph (R ⊕ U)} (χ : F.Coloring Bool) [Field K] [Algebra GroundField K]

/-- Specializing the full parameter base at any supplied coefficient/root tuple gives
exactly the expected rooted-copy family, with no genericity assumption on the tuple. -/
theorem rootedCopy_iff_chartPoint (c : Coefficients κ b d K) (w : R → Fin b → K) :
    letI : Algebra (ParameterAlgebra R κ b d) K := (parameterPoint c w).toRingHom.toAlgebra
    Nonempty (RootedCopy χ c w) ↔
      ∃ γ : Chart χ b, Nonempty (ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K) := by
  let : Algebra (ParameterAlgebra R κ b d) K := (parameterPoint c w).toRingHom.toAlgebra
  have hc : coefficientsAt (κ := κ) R b d K = c := by
    funext a t
    exact parameterPoint_coefficient c w a t
  have hw : rootsAt (R := R) κ b d K = w := by
    funext r j
    exact parameterPoint_root c w r j
  simpa only [hc, hw] using nonempty_rootedCopy_iff (κ := κ) (b := b) (d := d) (K := K) χ

end ExplicitSpecialization

/- ## Rootwise tensor powers: points and factors -/

open scoped TensorProduct

universe u
section TensorPoints

set_option backward.isDefEq.respectTransparency false
variable (B A : Type u) [CommRing B] [CommRing A] [Algebra B A]

/-- The individual factor maps of the existing rootwise tensor power. -/
def tensorFactor : (n : ℕ) → Fin n → A →ₐ[B] Dimension.tensorPower B A n
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases Algebra.TensorProduct.includeRight
      (fun j => Algebra.TensorProduct.includeLeft.comp (tensorFactor n j)) i

@[simp] theorem tensorFactor_zero (n : ℕ) :
    tensorFactor B A (n + 1) 0 = Algebra.TensorProduct.includeRight := rfl

@[simp] theorem tensorFactor_succ (n : ℕ) (i : Fin n) :
    tensorFactor B A (n + 1) i.succ =
      Algebra.TensorProduct.includeLeft.comp (tensorFactor B A n i) := rfl

variable {L : Type*} [CommRing L] [Algebra B L]

/-- Extend a family of points over the common base to the fibre-product point. -/
def tensorLift : (n : ℕ) → (Fin n → A →ₐ[B] L) →
    Dimension.tensorPower B A n →ₐ[B] L
  | 0, _ => Algebra.ofId B L
  | n + 1, f => Algebra.TensorProduct.lift (tensorLift n (fun i => f i.succ)) (f 0)
      (fun _ _ => Commute.all _ _)

@[simp] theorem tensorLift_comp_factor (n : ℕ) (f : Fin n → A →ₐ[B] L) (i : Fin n) :
    (tensorLift B A n f).comp (tensorFactor B A n i) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact Algebra.TensorProduct.lift_comp_includeRight' _ _ _
    | succ i =>
      rw [tensorFactor_succ, ← AlgHom.comp_assoc]
      rw [show (tensorLift B A (n + 1) f).comp Algebra.TensorProduct.includeLeft =
          tensorLift B A n (fun i => f i.succ) from
        Algebra.TensorProduct.lift_comp_includeLeft _ _ _]
      exact ih _ i

/-- Tensor-product maps are determined by their individual factor maps. -/
theorem tensorPower_hom_ext (n : ℕ) (f g : Dimension.tensorPower B A n →ₐ[B] L)
    (h : ∀ i, f.comp (tensorFactor B A n i) = g.comp (tensorFactor B A n i)) : f = g := by
  induction n with
  | zero =>
    apply AlgHom.ext
    intro b
    exact (f.commutes b).trans (g.commutes b).symm
  | succ n ih =>
    apply Algebra.TensorProduct.ext
    · apply ih
      intro i
      simpa only [tensorFactor_succ, AlgHom.comp_assoc] using h i.succ
    · exact h 0

/-- Points of an `s`-fold tensor power are exactly `s` points over the same base.
There is no condition on coincidences between different factors. -/
def tensorPowerHomEquiv (n : ℕ) :
    (Dimension.tensorPower B A n →ₐ[B] L) ≃ (Fin n → A →ₐ[B] L) where
  toFun f i := f.comp (tensorFactor B A n i)
  invFun := tensorLift B A n
  left_inv _f := tensorPower_hom_ext B A n _ _ (fun i => tensorLift_comp_factor B A n _ i)
  right_inv f := funext (tensorLift_comp_factor B A n f)
end TensorPoints

/- ## Actual overlap data in a field -/

section OverlapData
variable {R U I κ K : Type*} [Fintype R] [Fintype U] [Fintype I] [Field K]
  {b d : ℕ} {F : SimpleGraph (R ⊕ U)} {χ : F.Coloring Bool}
  {c : Coefficients κ b d K} {w : R → Fin b → K}

local instance : DecidableEq K := Classical.decEq K

/-- Deduplicate the actual oriented image edges, not their role labels. -/
def familyOrientedPairs (f : I → RootedCopy χ c w) : Finset (Vertex b K × Vertex b K) := by
  classical
  exact Finset.univ.image (fun p : I × OrientedEdge F χ =>
    ((f p.1).1 p.2.1.1, (f p.1).1 p.2.1.2))

@[simp] theorem mem_familyOrientedPairs (f : I → RootedCopy χ c w)
    (p : Vertex b K × Vertex b K) : p ∈ familyOrientedPairs f ↔
      ∃ (i : I) (e : OrientedEdge F χ), ((f i).1 e.1.1, (f i).1 e.1.2) = p := by
  classical
  simp [familyOrientedPairs]

theorem familyOrientedPairs_sides (f : I → RootedCopy χ c w)
    {p : Vertex b K × Vertex b K} (hp : p ∈ familyOrientedPairs f) :
    p.1.1 = false ∧ p.2.1 = true := by
  obtain ⟨i, e, rfl⟩ := (mem_familyOrientedPairs f p).mp hp
  exact ⟨((f i).2.1 _).trans e.2.2.1, ((f i).2.1 _).trans e.2.2.2⟩

/-- The same edge set used in the balanced-union theorem, without orientation duplicates. -/
theorem image_familyOrientedPairs [Fintype F.edgeSet] (f : I → RootedCopy χ c w) :
    (familyOrientedPairs f).image (fun p => s(p.1, p.2)) =
      Union.unionEdges F (fun i => (f i).1) Finset.univ := by
  classical
  ext e
  constructor
  · rintro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i, q, rfl⟩ := (mem_familyOrientedPairs f p).mp hp
    exact (Union.mem_unionEdges F _ _ _).mpr
      ⟨i, Finset.mem_univ _, s(q.1.1, q.1.2), SimpleGraph.mem_edgeFinset.mpr q.2.1, rfl⟩
  · intro he
    obtain ⟨i, -, e, hbase, rfl⟩ := (Union.mem_unionEdges F _ _ _).mp he
    obtain ⟨q, hq⟩ := orientedEdgeMap_surjective F χ ⟨e, SimpleGraph.mem_edgeFinset.mp hbase⟩
    refine Finset.mem_image.mpr ⟨((f i).1 q.1.1, (f i).1 q.1.2),
      (mem_familyOrientedPairs f _).mpr ⟨i, q, rfl⟩, ?_⟩
    have hval := congrArg Subtype.val hq
    change s(q.1.1, q.1.2) = e at hval
    rw [← hval]
    rfl

theorem card_familyOrientedPairs [Fintype F.edgeSet] (f : I → RootedCopy χ c w) :
    (familyOrientedPairs f).card = (Union.unionEdges F (fun i => (f i).1) Finset.univ).card := by
  classical
  rw [← image_familyOrientedPairs f]
  symm
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  rcases Sym2.eq_iff.mp hpq with h | h
  · exact Prod.ext h.1 h.2
  · have hft : (false : Bool) = true := (familyOrientedPairs_sides f hp).1.symm.trans
      ((congrArg Prod.fst h.1).trans (familyOrientedPairs_sides f hq).2)
    cases hft

/-- Affine evaluation points for the distinct oriented image edges. -/
def familyEdgePoint (f : I → RootedCopy χ c w) (p : familyOrientedPairs f) :
    EdgeVariable b → K := Sum.elim p.1.1.2 p.1.2.2

/-- Different unordered image edges give different evaluation points, even when
vertices in different copies or different roles have been identified. -/
theorem familyEdgePoint_injective (f : I → RootedCopy χ c w) :
    Function.Injective (familyEdgePoint f) := by
  intro p q hpq
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · exact (familyOrientedPairs_sides f p.2).1.trans (familyOrientedPairs_sides f q.2).1.symm
    · funext j
      exact congrFun hpq (Sum.inl j)
  · apply Prod.ext
    · exact (familyOrientedPairs_sides f p.2).2.trans (familyOrientedPairs_sides f q.2).2.symm
    · funext j
      exact congrFun hpq (Sum.inr j)

theorem familyEdgePoint_zero (f : I → RootedCopy χ c w) (a : κ)
    (p : familyOrientedPairs f) :
    eval (familyEdgePoint f p) (coefficientPolynomial d (c a)) = 0 := by
  obtain ⟨i, e, he⟩ := (mem_familyOrientedPairs f p.1).mp p.2
  change eval (Sum.elim p.1.1.2 p.1.2.2) _ = 0
  rw [← he]
  exact edgeEquations_of_copy χ (f i).1 (f i).2.1 e a

/-- Original role-indexed coordinates, before discarding cross-copy repetitions. -/
def familyCoordinates (f : I → RootedCopy χ c w) : (R ⊕ (I × U)) × Fin b → K
  | (.inl r, j) => w r j
  | (.inr (i, u), j) => ((f i).1 (.inr u)).2 j

/-- The interpolation degree hypothesis follows from the elementary union-edge bound. -/
theorem family_degree_bound [Fintype F.edgeSet] (f : I → RootedCopy χ c w)
    (hd : Fintype.card I * F.edgeFinset.card - 1 ≤ d) :
    Fintype.card (familyOrientedPairs f) - 1 ≤ d := by
  rw [Fintype.card_coe, card_familyOrientedPairs]
  have hm : (Union.unionEdges F (fun i => (f i).1) Finset.univ).card ≤
      Fintype.card I * F.edgeFinset.card := by
    simpa using Union.card_unionEdges_le F (fun i => (f i).1) Finset.univ
  exact (Nat.sub_le_sub_right hm 1).trans hd

theorem familyEdges_le_monomials [Fintype F.edgeSet] (f : I → RootedCopy χ c w)
    (hd : Fintype.card I * F.edgeFinset.card - 1 ≤ d) :
    (Union.unionEdges F (fun i => (f i).1) Finset.univ).card ≤
      Fintype.card (DegreeMonomial (EdgeVariable b) d) := by
  have h := card_points_le_card_monomials d (familyEdgePoint f)
    (familyEdgePoint_injective f) (family_degree_bound f hd)
  simpa only [Fintype.card_coe, card_familyOrientedPairs] using h

end OverlapData

section FamilyDimension
variable {k K R U I κ : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype R] [Fintype U] [Fintype I] [Fintype κ]
  {b d : ℕ} {F : SimpleGraph (R ⊕ U)} [Fintype F.edgeSet] {χ : F.Coloring Bool}
  {c : Coefficients κ b d K} {w : R → Fin b → K}

/-- Over a quotient field, actual equalities between vertex images automatically select
an overlap pattern. The dimension count uses distinct image vertices and edges, without
Bell partitions and without independence assumptions on points or coefficients. -/
theorem trdeg_rootedFamily_le (f : I → RootedCopy χ c w)
    (hd : Fintype.card I * F.edgeFinset.card - 1 ≤ d)
    (hgen : IntermediateField.adjoin k
      (Set.range (familyCoordinates f) ∪ Set.range (Function.uncurry c)) = ⊤) :
    Algebra.trdeg k K ≤
      ((Fintype.card R + (Union.unionNonroots (fun i => (f i).1) Finset.univ).card) * b +
        Fintype.card κ * (Fintype.card (DegreeMonomial (EdgeVariable b) d) -
          (Union.unionEdges F (fun i => (f i).1) Finset.univ).card) : ℕ) := by
  classical
  let N := Union.unionNonroots (fun i => (f i).1) Finset.univ
  let x : (R ⊕ N) × Fin b → K := fun p => Sum.elim (w · p.2) (fun v => v.1.2 p.2) p.1
  have hrange : Set.range (familyCoordinates f) = Set.range x := by
    ext z
    constructor
    · rintro ⟨⟨r | ⟨i, u⟩, j⟩, rfl⟩
      · exact ⟨(.inl r, j), rfl⟩
      · refine ⟨(.inr ⟨(f i).1 (.inr u), ?_⟩, j), rfl⟩
        exact (Union.mem_unionNonroots _ _ _).mpr ⟨i, Finset.mem_univ _, u, rfl⟩
    · rintro ⟨⟨r | v, j⟩, rfl⟩
      · exact ⟨(.inl r, j), rfl⟩
      · obtain ⟨i, -, u, hu⟩ := (Union.mem_unionNonroots _ _ _).mp v.2
        refine ⟨(.inr (i, u), j), ?_⟩
        change ((f i).1 (.inr u)).2 j = v.1.2 j
        rw [hu]
  have hcoord (i : I) (v : R ⊕ U) (j : Fin b) :
      ((f i).1 v).2 j ∈ IntermediateField.adjoin k (Set.range x) := by
    apply IntermediateField.subset_adjoin
    cases v with
    | inl r =>
      refine ⟨(.inl r, j), ?_⟩
      exact (congrFun ((f i).2.2 r) j).symm
    | inr u =>
      refine ⟨(.inr ⟨(f i).1 (.inr u), ?_⟩, j), rfl⟩
      exact (Union.mem_unionNonroots _ _ _).mpr ⟨i, Finset.mem_univ _, u, rfl⟩
  have hzmem (p : familyOrientedPairs f) (j : EdgeVariable b) :
      familyEdgePoint f p j ∈ IntermediateField.adjoin k (Set.range x) := by
    obtain ⟨i, e, he⟩ := (mem_familyOrientedPairs f p.1).mp p.2
    change Sum.elim p.1.1.2 p.1.2.2 j ∈ _
    rw [← he]
    cases j with
    | inl j => exact hcoord i e.1.1 j
    | inr j => exact hcoord i e.1.2 j
  have hgen' : IntermediateField.adjoin k
      (Set.range x ∪ Set.range (Function.uncurry c)) = ⊤ := by rwa [← hrange]
  have hdim := trdeg_le_of_polynomial_system d x c (familyEdgePoint f) hzmem
    (familyEdgePoint_injective f) (family_degree_bound f hd) (familyEdgePoint_zero f) hgen'
  simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
    card_familyOrientedPairs, N] using hdim

end FamilyDimension
section BalancedFamilyDimension

variable {k K R U I : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype R] [Fintype U] [Fintype I] {b d : ℕ}
  {F : SimpleGraph (R ⊕ U)} [Fintype F.edgeSet] {χ : F.Coloring Bool}
  {c : Coefficients U b d K} {w : R → Fin b → K}

/-- Balance cancels the contribution of *distinct* nonroot images against the independent
edge conditions. The family can be empty, repeat copies, or identify different roles. -/
theorem trdeg_balanced_rootedFamily_le (f : I → RootedCopy χ c w)
    (hF : Union.Balanced F) (hb : b = F.edgeFinset.card)
    (hd : Fintype.card I * F.edgeFinset.card - 1 ≤ d)
    (hgen : IntermediateField.adjoin k
      (Set.range (familyCoordinates f) ∪ Set.range (Function.uncurry c)) = ⊤) :
    Algebra.trdeg k K ≤
      (Fintype.card R * b + Fintype.card U * Fintype.card (DegreeMonomial (EdgeVariable b) d) : ℕ) := by
  classical
  let v := (Union.unionNonroots (fun i => (f i).1) Finset.univ).card
  let m := (Union.unionEdges F (fun i => (f i).1) Finset.univ).card
  have hbal : b * v ≤ Fintype.card U * m := by
    cases isEmpty_or_nonempty I with
    | inl hI =>
      let : IsEmpty I := hI
      simp [v, m]
    | inr hI =>
      let i₀ : I := Classical.choice hI
      let ρ : R ↪ Vertex b K :=
        ⟨fun r => (f i₀).1 (.inl r), fun r t h => Sum.inl.inj ((f i₀).1.injective h)⟩
      have hroot (i : I) (r : R) : (f i).1 (.inl r) = ρ r := by
        apply Prod.ext
        · exact ((f i).2.1 _).trans ((f i₀).2.1 _).symm
        · exact ((f i).2.2 r).trans ((f i₀).2.2 r).symm
      calc
        b * v = F.edgeFinset.card * v := by rw [hb]
        _ ≤ Fintype.card U * m :=
          Union.balanced_copy_union F hF ρ (fun i => (f i).1) hroot Finset.univ
  have hm : m ≤ Fintype.card (DegreeMonomial (EdgeVariable b) d) :=
    familyEdges_le_monomials f hd
  have hnum : (Fintype.card R + v) * b + Fintype.card U *
      (Fintype.card (DegreeMonomial (EdgeVariable b) d) - m) ≤
      Fintype.card R * b + Fintype.card U * Fintype.card (DegreeMonomial (EdgeVariable b) d) := by
    have hsub : Fintype.card U * (Fintype.card (DegreeMonomial (EdgeVariable b) d) - m) +
        Fintype.card U * m = Fintype.card U * Fintype.card (DegreeMonomial (EdgeVariable b) d) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hm]
    nlinarith
  exact (trdeg_rootedFamily_le f hd hgen).trans (by exact_mod_cast hnum)

end BalancedFamilyDimension

section TensorChartPoints

variable {R U κ : Type u} [Fintype R] [Fintype U] {b d : ℕ}
  {F : SimpleGraph (R ⊕ U)} (χ : F.Coloring Bool)
  {K : Type*} [Field K] [Algebra (ParameterAlgebra R κ b d) K]

/-- The nonroot coordinates in the graph copy are the images of the corresponding
polynomial variables, not merely coordinates of some noncanonical equivalent point. -/
@[simp] theorem chartHomEquiv_nonroot (γ : Chart χ b)
    (p : ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K) (u : U) (j : Fin b) :
    (((chartHomEquiv χ γ p).1.1) (.inr u)).2 j =
      p (ambientToChart χ κ d γ (X (u, j))) := rfl

/-- The existing `Dimension.tensorPower`, over the *full* coefficient-and-root base,
represents tuples of rooted copies. Cross-copy collisions are deliberately unrestricted. -/
def tensorChartHomEquiv (γ : Chart χ b) (s : ℕ) :
    (Dimension.tensorPower (ParameterAlgebra R κ b d) (ChartAlgebra χ κ d γ) s
      →ₐ[ParameterAlgebra R κ b d] K) ≃
      (Fin s → {f : RootedCopy χ (coefficientsAt (κ := κ) R b d K) (rootsAt (R := R) κ b d K) //
        chartDelta χ γ (fun v => (f.1 v).2) ≠ 0}) :=
  (tensorPowerHomEquiv (ParameterAlgebra R κ b d) (ChartAlgebra χ κ d γ) s).trans
    (Equiv.piCongrRight fun _ => chartHomEquiv χ γ)

/-- The rootwise family obtained from a tensor-power field-valued point. -/
def tensorCopies (γ : Chart χ b) (s : ℕ)
    (p : Dimension.tensorPower (ParameterAlgebra R κ b d) (ChartAlgebra χ κ d γ) s
      →ₐ[ParameterAlgebra R κ b d] K) :
    Fin s → RootedCopy χ (coefficientsAt (κ := κ) R b d K) (rootsAt (R := R) κ b d K) :=
  fun i => (tensorChartHomEquiv χ γ s p i).1

@[simp] theorem tensorCopies_nonroot (γ : Chart χ b) (s : ℕ)
    (p : Dimension.tensorPower (ParameterAlgebra R κ b d) (ChartAlgebra χ κ d γ) s
      →ₐ[ParameterAlgebra R κ b d] K) (i : Fin s) (u : U) (j : Fin b) :
    ((tensorCopies χ γ s p i).1 (.inr u)).2 j =
      p (tensorFactor (ParameterAlgebra R κ b d) (ChartAlgebra χ κ d γ) s i
        (ambientToChart χ κ d γ (X (u, j)))) := rfl

end TensorChartPoints

/- ## Generating every tensor-power quotient field -/

section SubfieldGeneration
variable {k K B σ : Type*} [Field k] [Field K] [Algebra k K] [CommRing B]

/-- A polynomial map takes values in a subfield once its constants and variables do. -/
theorem polynomial_map_mem (E : IntermediateField k K) (f : MvPolynomial σ B →+* K)
    (hC : ∀ a, f (C a) ∈ E) (hX : ∀ i, f (X i) ∈ E) (p : MvPolynomial σ B) : f p ∈ E := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => simpa only [map_add] using E.add_mem hp hq
  | mul_X p i hp => simpa only [map_mul] using E.mul_mem hp (hX i)

/-- Inverting the principal denominator introduces no new field generator. -/
theorem localization_map_mem {A : Type*} [CommRing A] [Algebra B A]
    (Δ : B) [IsLocalization.Away Δ A] (E : IntermediateField k K) (f : A →+* K)
    (h : ∀ a : B, f (algebraMap B A a) ∈ E) (x : A) : f x ∈ E := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj Δ x
  have hn : f (algebraMap B A Δ) ^ n ≠ 0 := pow_ne_zero _
    (((IsLocalization.Away.algebraMap_isUnit (S := A) Δ).map f.toMonoidHom).ne_zero)
  have hx : f x = f (algebraMap B A a) / f (algebraMap B A Δ) ^ n :=
    (eq_div_iff hn).mpr (by simpa only [map_mul, map_pow] using congrArg f ha)
  rw [hx]
  exact E.div_mem (h a) (pow_mem (h Δ) n)

end SubfieldGeneration

section TensorImageGeneration
set_option backward.isDefEq.respectTransparency false
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable (B A : Type u) [CommRing B] [CommRing A] [Algebra B A] [Algebra B K]

/-- The image of a tensor power lies in any subfield containing the base and the
images of all individual factors. No tensor product is assumed to be a domain. -/
theorem tensor_map_mem (E : IntermediateField k K) (s : ℕ)
    (f : Dimension.tensorPower B A s →ₐ[B] K)
    (hB : ∀ b : B, algebraMap B K b ∈ E)
    (hA : ∀ i a, f (tensorFactor B A s i a) ∈ E)
    (x : Dimension.tensorPower B A s) : f x ∈ E := by
  induction s with
  | zero =>
    change f (algebraMap B (Dimension.tensorPower B A 0) x) ∈ E
    rw [f.commutes]
    exact hB x
  | succ s ih =>
    have hprev (i : Fin s) (a : A) :
        (f.comp Algebra.TensorProduct.includeLeft) (tensorFactor B A s i a) ∈ E := by
      exact hA i.succ a
    induction x using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using E.zero_mem
    | tmul x a =>
      have hx := ih (f.comp Algebra.TensorProduct.includeLeft) hprev x
      have ha := hA 0 a
      have heq : x ⊗ₜ[B] a = (Algebra.TensorProduct.includeLeft (R := B) (S := B) x) *
          (Algebra.TensorProduct.includeRight a : Dimension.tensorPower B A s ⊗[B] A) := by
        simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [heq, map_mul]
      exact E.mul_mem hx ha
    | add x y hx hy => simpa only [map_add] using E.add_mem hx hy

end TensorImageGeneration

section ChartImageGeneration
variable {R U κ : Type*} [Fintype R] [Fintype U] {b d : ℕ}
  {F : SimpleGraph (R ⊕ U)} (χ : F.Coloring Bool)
  {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra (ParameterAlgebra R κ b d) K]

/-- Every element of a chart maps into the field generated by its base and nonroot
coordinates. In particular, the principal-chart inverse costs no generator. -/
theorem chart_map_mem (γ : Chart χ b) (E : IntermediateField k K)
    (p : ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K)
    (hB : ∀ r : ParameterAlgebra R κ b d, algebraMap _ K r ∈ E)
    (hX : ∀ u j, p (ambientToChart χ κ d γ (X (u, j))) ∈ E)
    (x : ChartAlgebra χ κ d γ) : p x ∈ E := by
  apply localization_map_mem (Ideal.Quotient.mk (incidenceIdeal χ κ b d) (ambientDelta χ κ d γ))
    E p.toRingHom _ x
  intro r
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  change p (ambientToChart χ κ d γ a) ∈ E
  apply polynomial_map_mem E (p.comp (ambientToChart χ κ d γ)).toRingHom _ _ a
  · intro r
    change (p.comp (ambientToChart χ κ d γ)) (algebraMap _ _ r) ∈ E
    rw [AlgHom.commutes]
    exact hB r
  · rintro ⟨u, j⟩
    exact hX u j

end ChartImageGeneration

section TensorFieldGeneration
variable {R U κ : Type} [Fintype R] [Fintype U] {b d : ℕ}
  {F : SimpleGraph (R ⊕ U)} (χ : F.Coloring Bool)

/-- The actual family of rooted copies over a prime quotient's function field.
Equalities in this field encode all cross-copy identifications automatically. -/
def residueTensorCopies (γ : Chart χ b) (s : ℕ)
    (q : Ideal (Dimension.tensorPower (ParameterAlgebra R κ b d) (ChartAlgebra χ κ d γ) s))
    [q.IsPrime] : Fin s →
      RootedCopy χ (coefficientsAt (κ := κ) R b d q.ResidueField)
        (rootsAt (R := R) κ b d q.ResidueField) :=
  tensorCopies χ γ s (IsScalarTower.toAlgHom (ParameterAlgebra R κ b d) _ q.ResidueField)

/-- The coefficient blocks and role-indexed root/nonroot coordinates generate the
function field of every tensor-power prime quotient. This proves, rather than assumes,
the generation hypothesis needed by `trdeg_balanced_rootedFamily_le`. -/
theorem tensorChart_residueField_generated (γ : Chart χ b) (s : ℕ)
    (q : Ideal (Dimension.tensorPower (ParameterAlgebra R κ b d) (ChartAlgebra χ κ d γ) s))
    [q.IsPrime] :
    IntermediateField.adjoin GroundField
      (Set.range (familyCoordinates (residueTensorCopies χ γ s q)) ∪
        Set.range (Function.uncurry (coefficientsAt (κ := κ) R b d q.ResidueField))) = ⊤ := by
  let B := ParameterAlgebra R κ b d
  let A := ChartAlgebra χ κ d γ
  let T := Dimension.tensorPower B A s
  let L := q.ResidueField
  let f : T →ₐ[B] L := IsScalarTower.toAlgHom B T L
  let copies := residueTensorCopies χ γ s q
  let E := IntermediateField.adjoin GroundField
    (Set.range (familyCoordinates copies) ∪
      Set.range (Function.uncurry (coefficientsAt (κ := κ) R b d L)))
  have hr (r : R) (j : Fin b) : rootsAt (R := R) κ b d L r j ∈ E :=
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨(.inl r, j), rfl⟩)
  have hc (a : κ) (t : DegreeMonomial (EdgeVariable b) d) :
      coefficientsAt (κ := κ) R b d L a t ∈ E :=
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨(a, t), rfl⟩)
  have hB (r : B) : algebraMap B L r ∈ E := by
    apply polynomial_map_mem E (algebraMap B L) _ _ r
    · intro a
      change algebraMap B L (algebraMap GroundField B a) ∈ E
      rw [← IsScalarTower.algebraMap_apply]
      exact E.algebraMap_mem a
    · rintro (⟨r, j⟩ | ⟨a, t⟩)
      · exact hr r j
      · exact hc a t
  have hA (i : Fin s) (a : A) : f (tensorFactor B A s i a) ∈ E := by
    apply chart_map_mem χ γ E (f.comp (tensorFactor B A s i)) hB _ a
    intro u j
    have h : familyCoordinates copies (.inr (i, u), j) ∈ E :=
      IntermediateField.subset_adjoin _ _ (Or.inl ⟨(.inr (i, u), j), rfl⟩)
    exact h
  have hT (x : T) : algebraMap T L x ∈ E := tensor_map_mem B A E s f hB hA x
  have hfull : IntermediateField.adjoin GroundField
      (Set.range (fun x : T => algebraMap T L x)) = ⊤ :=
    adjoin_range_residueField_eq_top (k := GroundField) (fun x : T => x)
      (by simp) q
  change E = ⊤
  apply top_unique
  rw [← hfull]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x, rfl⟩
  exact hT x

end TensorFieldGeneration
/- ## The actual graph incidence dimension bound -/

section IncidenceDimension

variable {R U : Type} [Fintype R] [Fintype U] {b d : ℕ}
  {F : SimpleGraph (R ⊕ U)} [Fintype F.edgeSet] (χ : F.Coloring Bool)

/-- The `s`-fold rootwise incidence family has dimension at most the dimension of
its full parameter base. This is proved in every prime quotient's function field;
all arbitrary cross-copy identifications are included automatically. -/
theorem trdeg_tensorChart_residueField_le (γ : Chart χ b) (s : ℕ)
    (hF : Union.Balanced F) (hb : b = F.edgeFinset.card)
    (hd : s * F.edgeFinset.card - 1 ≤ d)
    (q : Ideal (Dimension.tensorPower (ParameterAlgebra R U b d) (ChartAlgebra χ U d γ) s))
    [q.IsPrime] :
    Algebra.trdeg GroundField q.ResidueField ≤
      (Fintype.card R * b + Fintype.card U * Fintype.card (DegreeMonomial (EdgeVariable b) d) : ℕ) :=
  trdeg_balanced_rootedFamily_le (residueTensorCopies χ γ s q) hF hb
    (by simpa only [Fintype.card_fin] using hd) (tensorChart_residueField_generated χ γ s q)

/-- Componentwise form accepted by the completed bad-locus codimension module. -/
theorem trdeg_tensorChart_primeQuotient_le (γ : Chart χ b) (s : ℕ)
    (hF : Union.Balanced F) (hb : b = F.edgeFinset.card)
    (hd : s * F.edgeFinset.card - 1 ≤ d)
    (q : Ideal (Dimension.tensorPower (ParameterAlgebra R U b d) (ChartAlgebra χ U d γ) s))
    [q.IsPrime] :
    Algebra.trdeg GroundField
      ((Dimension.tensorPower (ParameterAlgebra R U b d) (ChartAlgebra χ U d γ) s) ⧸ q) ≤
      (Fintype.card R * b + Fintype.card U * Fintype.card (DegreeMonomial (EdgeVariable b) d) : ℕ) := by
  rw [← Dimension.trdeg_residueField_eq q]
  exact trdeg_tensorChart_residueField_le χ γ s hF hb hd q

/-- The whole tensor-power chart has the same bound, whether or not it is reduced,
integral, or nonempty. The empty tensor power is included. -/
theorem trdeg_tensorChart_le (γ : Chart χ b) (s : ℕ)
    (hF : Union.Balanced F) (hb : b = F.edgeFinset.card)
    (hd : s * F.edgeFinset.card - 1 ≤ d) :
    Algebra.trdeg GroundField
      (Dimension.tensorPower (ParameterAlgebra R U b d) (ChartAlgebra χ U d γ) s) ≤
      (Fintype.card R * b + Fintype.card U * Fintype.card (DegreeMonomial (EdgeVariable b) d) : ℕ) := by
  apply Dimension.trdeg_le_of_prime_quotients
  intro q hq
  let : q.IsPrime := hq
  exact trdeg_tensorChart_primeQuotient_le χ γ s hF hb hd q

end IncidenceDimension

/- ## The all-coloring family and the completed bad-locus interface -/

/-- A single finite index for every proper coloring and each of its principal charts. -/
abbrev EmbeddingChart {V : Type*} (F : SimpleGraph V) (b : ℕ) :=
  Σ χ : F.Coloring Bool, Chart χ b

section ParameterEquivalence

variable {R κ K : Type*} {b d : ℕ} [CommRing K] [Algebra GroundField K]

/-- Coefficient/root tuples are exactly all points of the parameter algebra. -/
def parameterEquiv : (Coefficients κ b d K × (R → Fin b → K)) ≃
    (ParameterAlgebra R κ b d →ₐ[GroundField] K) where
  toFun p := parameterPoint p.1 p.2
  invFun g := (fun a t => g (coefficientParameter a t), fun r j => g (rootParameter r j))
  left_inv p := by
    apply Prod.ext
    · funext a t
      exact parameterPoint_coefficient p.1 p.2 a t
    · funext r j
      exact parameterPoint_root p.1 p.2 r j
  right_inv g := by
    apply MvPolynomial.algHom_ext
    rintro (⟨r, j⟩ | ⟨a, t⟩)
    · exact parameterPoint_root _ _ r j
    · exact parameterPoint_coefficient _ _ a t

/-- Exact cardinality of the complete coefficient-and-root parameter space over a
finite target algebra. In particular it is `q^(a*P+b*r)` over a finite field. -/
theorem card_parameterPoints [Fintype R] [Fintype κ] [Fintype K] :
    Nat.card (ParameterAlgebra R κ b d →ₐ[GroundField] K) =
      Fintype.card K ^ (Fintype.card R * b +
        Fintype.card κ * Fintype.card (DegreeMonomial (EdgeVariable b) d)) := by
  classical
  calc
    _ = Nat.card (Coefficients κ b d K × (R → Fin b → K)) :=
      (Nat.card_congr parameterEquiv).symm
    _ = (Fintype.card K ^ Fintype.card (DegreeMonomial (EdgeVariable b) d)) ^ Fintype.card κ *
        (Fintype.card K ^ b) ^ Fintype.card R := by
      simp [Coefficients, Nat.card_eq_fintype_card]
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ac_rfl

/-- The dimension appearing in the incidence bound is exactly that of the full base. -/
theorem trdeg_parameterAlgebra [Fintype R] [Fintype κ] :
    Algebra.trdeg GroundField (ParameterAlgebra R κ b d) =
      (Fintype.card R * b + Fintype.card κ *
        Fintype.card (DegreeMonomial (EdgeVariable b) d) : ℕ) := by
  classical
  simp [ParameterAlgebra, ParameterVariable, MvPolynomial.trdeg_of_isDomain,
    Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_sum]

end ParameterEquivalence

section BadLocusAssembly

variable {R U : Type} [Fintype R] [Fintype U] {b d : ℕ}
  (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]

/-- Bad parameters for the actual collision-free graph incidence family: some proper
coloring and some principal chart has a positive-dimensional geometric fibre. -/
def incidenceBadLocus : Set (PrimeSpectrum (ParameterAlgebra R U b d)) :=
  ⋃ i : EmbeddingChart F b,
    Dimension.badFibreLocus (ParameterAlgebra R U b d) (ChartAlgebra i.1 U d i.2)

/-- The completed AG bridge applied to the actual graph incidence algebras.
Constructibility, tensor growth, and affine-closure dimension are reused, not assumed. -/
theorem trdeg_incidenceBadLocus_le (s : ℕ) (hF : Union.Balanced F)
    (hb : b = F.edgeFinset.card) (hd : s * F.edgeFinset.card - 1 ≤ d) :
    Algebra.trdeg GroundField
      (ParameterAlgebra R U b d ⧸ PrimeSpectrum.vanishingIdeal (incidenceBadLocus (b := b) (d := d) F)) ≤
      (Fintype.card R * b + Fintype.card U *
        Fintype.card (DegreeMonomial (EdgeVariable b) d) - s : ℕ) := by
  apply BadLocus.codimension_finite_chart_union (ParameterAlgebra R U b d)
    (fun i : EmbeddingChart F b => ChartAlgebra i.1 U d i.2) GroundField s
  intro i q hq
  let : q.IsPrime := hq.isPrime
  exact trdeg_tensorChart_primeQuotient_le i.1 i.2 s hF hb hd q

/-- A uniform finite-field upper count for bad coefficient-and-root *base points*.
The constant precedes the extension field. There is no Lang--Weil input. -/
theorem exists_incidenceBadPoint_bound (s : ℕ) (hF : Union.Balanced F)
    (hb : b = F.edgeFinset.card) (hd : s * F.edgeFinset.card - 1 ≤ d) :
    ∃ C : ℕ, ∀ (K : Type*) [Field K] [Algebra GroundField K] [Fintype K],
      Finite (BadLocus.locusPoints GroundField (ParameterAlgebra R U b d) K
        (incidenceBadLocus (b := b) (d := d) F)) ∧
      Nat.card (BadLocus.locusPoints GroundField (ParameterAlgebra R U b d) K
        (incidenceBadLocus (b := b) (d := d) F)) ≤
        C * Fintype.card K ^ (Fintype.card R * b + Fintype.card U *
          Fintype.card (DegreeMonomial (EdgeVariable b) d) - s) :=
  BadLocus.exists_locusPoints_bound_of_trdeg_le GroundField (ParameterAlgebra R U b d)
    (incidenceBadLocus F) _ (trdeg_incidenceBadLocus_le F s hF hb hd)

/-- The same badness predicate written on concrete coefficient/root tuples. -/
def badParameterTuples (K : Type*) [Field K] [Algebra GroundField K] :
    Set (Coefficients U b d K × (R → Fin b → K)) :=
  {p | parameterPoint p.1 p.2 ∈ BadLocus.locusPoints GroundField (ParameterAlgebra R U b d) K
    (incidenceBadLocus (b := b) (d := d) F)}

/-- Direct counting interface for the random polynomial graph construction. -/
theorem exists_badParameterTuple_bound (s : ℕ) (hF : Union.Balanced F)
    (hb : b = F.edgeFinset.card) (hd : s * F.edgeFinset.card - 1 ≤ d) :
    ∃ C : ℕ, ∀ (K : Type*) [Field K] [Algebra GroundField K] [Fintype K],
      Finite (badParameterTuples (b := b) (d := d) F K) ∧
      Nat.card (badParameterTuples (b := b) (d := d) F K) ≤
        C * Fintype.card K ^ (Fintype.card R * b + Fintype.card U *
          Fintype.card (DegreeMonomial (EdgeVariable b) d) - s) := by
  obtain ⟨C, hC⟩ := exists_incidenceBadPoint_bound F s hF hb hd
  refine ⟨C, ?_⟩
  intro K _ _ _
  let lift : badParameterTuples (b := b) (d := d) F K →
      BadLocus.locusPoints GroundField (ParameterAlgebra R U b d) K
        (incidenceBadLocus (b := b) (d := d) F) :=
    fun p => ⟨parameterPoint p.1.1 p.1.2, p.2⟩
  have hlift : Function.Injective lift := by
    intro p q h
    apply Subtype.ext
    exact parameterEquiv.injective (congrArg Subtype.val h)
  let : Finite (BadLocus.locusPoints GroundField (ParameterAlgebra R U b d) K
      (incidenceBadLocus (b := b) (d := d) F)) := (hC K).1
  exact ⟨Finite.of_injective lift hlift,
    (Nat.card_le_card_of_injective lift hlift).trans (hC K).2⟩

end BadLocusAssembly

end Erdos571.AlgebraicLower.Incidence
