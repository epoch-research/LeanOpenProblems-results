import Submission.PolynomialGraph
import Submission.PolynomialEscape
import Submission.OverlapDensity
import Submission.CoefficientElimination
import Submission.PathCountingEmbedding

/-!
# Uniform escape for every balanced admissible rooted graph

The formula includes every same-part disequality, including root-root and
root-nonroot pairs.  The transcendence argument counts actual overlapping
vertices and unordered edges.  Both orientations are treated before passing
to unrooted power freeness.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

universe v

namespace TuranLower.GraphEscape

open scoped BigOperators
open PolynomialGraph PolynomialEscape FirstOrder FirstOrder.Language

attribute [local instance 50] ZMod.algebra

variable (F : Turan.RootedGraph)

abbrev RootCoord := F.Roots × Fin F.b
abbrev NonrootCoord := F.Nonroots × Fin F.b

def fiberDimension : ℕ := F.a * F.b

def coeffEquiv : CoeffIndex F ≃ Fin (coeffCount F) := Fintype.equivFin _
def rootEquiv : RootCoord F ≃ Fin (rootDimension F) :=
  Fintype.equivFinOfCardEq (by simp [RootCoord, rootDimension, Nat.mul_comm])
def nonrootEquiv : NonrootCoord F ≃ Fin (fiberDimension F) :=
  Fintype.equivFinOfCardEq (by simp only [NonrootCoord, Fintype.card_prod, F.card_nonroots, Fintype.card_fin, fiberDimension])

/-- Fixed coefficient reindexing for the first-order escape interface. -/
def coefficients {K : Type*} (C : Fin (coeffCount F) → K) : CoeffIndex F → K :=
  C ∘ coeffEquiv F

/-- Recover the point of an old vertex from its root or nonroot block. -/
def coordinates {K : Type*} (W : Fin (rootDimension F) → K)
    (X : Fin (fiberDimension F) → K) (v : F.Vertex) : Fin F.b → K :=
  fun j => if h : v ∈ F.roots then W (rootEquiv F (⟨v, h⟩, j))
    else X (nonrootEquiv F (⟨v, h⟩, j))

@[simp] theorem coordinates_root {K : Type*} (W : Fin (rootDimension F) → K)
    (X : Fin (fiberDimension F) → K) (r : F.Roots) (j : Fin F.b) :
    coordinates F W X r.val j = W (rootEquiv F (r, j)) := by
  simp [coordinates, r.property]

@[simp] theorem coordinates_nonroot {K : Type*} (W : Fin (rootDimension F) → K)
    (X : Fin (fiberDimension F) → K) (v : F.Nonroots) (j : Fin F.b) :
    coordinates F W X v.val j = X (nonrootEquiv F (v, j)) := by
  simp [coordinates, v.property]

/-- `false` is the specified orientation and `true` reverses it. -/
def orientedColor (o : Bool) (v : F.Vertex) : Bool :=
  if o then !(F.color v) else F.color v

def pointMap {K : Type*} (o : Bool) (W : Fin (rootDimension F) → K)
    (X : Fin (fiberDimension F) → K) (v : F.Vertex) : Vertex F K :=
  (orientedColor F o v, coordinates F W X v)

/-- Ordered evaluation point of an old edge in a chosen orientation. -/
def edgePoint {K : Type*} (o : Bool) (z : F.Vertex → Fin F.b → K)
    (e : F.Edge) : Coord F → K :=
  if o then pairPoint F (z e.val.2) (z e.val.1)
    else pairPoint F (z e.val.1) (z e.val.2)

theorem edgeCoordinates_pointMap {K : Type*} (o : Bool)
    (W : Fin (rootDimension F) → K) (X : Fin (fiberDimension F) → K) (e : F.Edge) :
    edgeCoordinates F (pointMap F o W X e.val.1) (pointMap F o W X e.val.2) =
      edgePoint F o (coordinates F W X) e := by
  cases o <;> simp [edgeCoordinates, pointMap, orientedColor, edgePoint, e.property.2.1]

abbrev Variables := Fin (coeffCount F) ⊕ (Fin (rootDimension F) ⊕ Fin (fiberDimension F))

def vertexVariable (v : F.Vertex) (j : Fin F.b) : Variables F :=
  if h : v ∈ F.roots then Sum.inr (Sum.inl (rootEquiv F (⟨v, h⟩, j)))
    else Sum.inr (Sum.inr (nonrootEquiv F (⟨v, h⟩, j)))

@[simp] theorem assignment_vertexVariable {K : Type*}
    (C : Fin (coeffCount F) → K) (W : Fin (rootDimension F) → K)
    (X : Fin (fiberDimension F) → K) (v : F.Vertex) (j : Fin F.b) :
    assignment C W X (vertexVariable F v j) = coordinates F W X v j := by
  classical
  simp only [vertexVariable, coordinates]
  split <;> rfl

/-- The universal edge equation is a polynomial over the fixed prime field. -/
def universalEquation (o : Bool) (e : F.Edge) (i : Fin F.a) :
    MvPolynomial (Variables F) (ZMod 2) :=
  ∑ m : Mono F, MvPolynomial.X (Sum.inl (coeffEquiv F (i, m))) *
    ∏ j : Coord F, MvPolynomial.X (edgePoint F o (vertexVariable F) e j) ^ (m j).val

@[simp] theorem aeval_universalEquation {K : Type*} [Field K] [CharP K 2]
    (o : Bool) (e : F.Edge) (i : Fin F.a)
    (C : Fin (coeffCount F) → K) (W : Fin (rootDimension F) → K)
    (X : Fin (fiberDimension F) → K) :
    MvPolynomial.aeval (assignment C W X) (universalEquation F o e i) =
      evaluate F (coefficients F C) i (edgePoint F o (coordinates F W X) e) := by
  classical
  simp only [universalEquation, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_X,
    evaluate, monomialValue, coefficients, Function.comp_apply, assignment, Sum.elim_inl]
  congr 1
  funext m
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  cases o <;> rcases j with ⟨c, j⟩ <;> cases c <;>
    exact assignment_vertexVariable F C W X _ _

abbrev SamePartPair := {p : F.Vertex × F.Vertex // p.1 ≠ p.2 ∧ F.color p.1 = F.color p.2}

/-- All same-side vertices must be distinct, even when some or all are roots. -/
def DistinctCoordinates {K : Type*} (W : Fin (rootDimension F) → K)
    (X : Fin (fiberDimension F) → K) : Prop :=
  ∀ p : SamePartPair F, coordinates F W X p.val.1 ≠ coordinates F W X p.val.2

def Fiber {K : Type*} [CommSemiring K] (o : Bool) (C : CoeffIndex F → K)
    (W : Fin (rootDimension F) → K) (X : Fin (fiberDimension F) → K) : Prop :=
  DistinctCoordinates F W X ∧
    ∀ e : F.Edge, ∀ i : Fin F.a, evaluate F C i (edgePoint F o (coordinates F W X) e) = 0

/-- The fixed finite ring formula fed to compactness. -/
def formula (o : Bool) : FiberFormula (coeffCount F) (rootDimension F) (fiberDimension F) :=
  (Formula.iInf fun p : SamePartPair F =>
    ModelTheory.tupleNe (vertexVariable F p.val.1) (vertexVariable F p.val.2)) ⊓
  (Formula.iInf fun e : F.Edge => Formula.iInf fun i : Fin F.a =>
    ModelTheory.primeZero (universalEquation F o e i))

theorem holds_formula_iff {K : Type*} [Field K] [CharP K 2] (o : Bool)
    (C : Fin (coeffCount F) → K) (W : Fin (rootDimension F) → K)
    (X : Fin (fiberDimension F) → K) :
    (formula F o).Holds C W X ↔ Fiber F o (coefficients F C) W X := by
  let := Ring.compatibleRingOfRing K
  rw [FiberFormula.holds_iff_realize]
  simp only [formula, Formula.realize_inf, Formula.realize_iInf, ModelTheory.realize_tupleNe,
    ModelTheory.realize_primeZero, aeval_universalEquation, Fiber, DistinctCoordinates]
  have heq (v : F.Vertex) : assignment C W X ∘ vertexVariable F v = coordinates F W X v :=
    funext (assignment_vertexVariable F C W X v)
  simp only [heq]

theorem pointMap_injective {K : Type*} (o : Bool)
    (W : Fin (rootDimension F) → K) (X : Fin (fiberDimension F) → K)
    (h : DistinctCoordinates F W X) : Function.Injective (pointMap F o W X) := by
  intro v w hvw
  have hc : F.color v = F.color w := by
    have hh := congrArg Prod.fst hvw
    cases o <;> simpa [pointMap, orientedColor] using hh
  by_contra hne
  exact h ⟨(v, w), hne, hc⟩ (congrArg Prod.snd hvw)

/-- A fiber realization is an actual injective graph copy. -/
def fiberCopy {K : Type*} [CommSemiring K] {o : Bool} {C : CoeffIndex F → K}
    {W : Fin (rootDimension F) → K} {X : Fin (fiberDimension F) → K}
    (h : Fiber F o C W X) : F.graph.Copy (graph F C) where
  toHom := {
    toFun := pointMap F o W X
    map_rel' := by
      intro v w hvw
      have hc := F.proper hvw
      have hedge (v w : F.Vertex) (hvw : F.graph.Adj v w)
          (hv : F.color v = false) (hw : F.color w = true) :
          (graph F C).Adj (pointMap F o W X v) (pointMap F o W X w) := by
        let e : F.Edge := ⟨(v, w), hvw, hv, hw⟩
        have he := h.2 e
        cases o <;> simpa [graph, pointMap, orientedColor, hv, hw,
          EdgeCondition, edgePoint, e] using he
      cases hv : F.color v <;> cases hw : F.color w
      · exact False.elim (hc (hv.trans hw.symm))
      · exact hedge v w hvw hv hw
      · exact (hedge w v hvw.symm hw hv).symm
      · exact False.elim (hc (hv.trans hw.symm)) }
  injective' := pointMap_injective F o W X h.1

theorem fiberCopy_root {K : Type*} [CommSemiring K] {o : Bool} {C : CoeffIndex F → K}
    {W : Fin (rootDimension F) → K} {X Y : Fin (fiberDimension F) → K}
    (hX : Fiber F o C W X) (hY : Fiber F o C W Y) (r : F.Roots) :
    fiberCopy F hX r.val = fiberCopy F hY r.val := by
  change pointMap F o W X r.val = pointMap F o W Y r.val
  apply Prod.ext
  · rfl
  funext j
  exact (coordinates_root F W X r j).trans (coordinates_root F W Y r j).symm

/-- Balance plus full-row-rank interpolation gives the intrinsic transcendence
bound, with arbitrary overlaps and over every characteristic-two field. -/
theorem transcendenceBound (hF : F.Balanced) (o : Bool) :
    TranscendenceBound (formula F o) (sampleSize F) := by
  classical
  intro K _ _ C W X hX
  let : DecidableEq (Vertex F K) := Classical.decEq _
  let c := coefficients F C
  have h : ∀ i, Fiber F o c W (X i) := fun i => (holds_formula_iff F o C W (X i)).mp (hX i)
  let f : Fin (sampleSize F) → F.Vertex ↪ Vertex F K :=
    fun i => (fiberCopy F (h i)).toEmbedding
  have hroot (i j : Fin (sampleSize F)) (r : F.Roots) : f i r.val = f j r.val :=
    fiberCopy_root F (h i) (h j) r
  let V := F.overlapVertices Finset.univ f
  let E := F.overlapEdges Finset.univ f
  let z : Fin (rootDimension F) ⊕ (V × Fin F.b) → K :=
    Sum.elim W (fun p => p.1.val.2 p.2)
  let L := IntermediateField.adjoin (ZMod 2) (Set.range z)
  have hW (j : Fin (rootDimension F)) : W j ∈ L :=
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩
  have hcoord (i : Fin (sampleSize F)) (v : F.Vertex) (j : Fin F.b) :
      (f i v).2 j ∈ L := by
    by_cases hv : v ∈ F.roots
    · change coordinates F W (X i) v j ∈ L
      simpa only [coordinates, dif_pos hv] using hW (rootEquiv F (⟨v, hv⟩, j))
    · have hmem : f i v ∈ V := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_map.mpr ⟨v, (F.mem_nonroots v).mpr hv, rfl⟩⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr (⟨f i v, hmem⟩, j), rfl⟩
  have hreps (e : E) : ∃ p : Fin (sampleSize F) × F.Edge,
      F.edgeEmbedding (f p.1) p.2 = e.val := by
    obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp e.property
    obtain ⟨g, _, hg⟩ := Finset.mem_map.mp he
    exact ⟨(i, g), hg⟩
  choose rep hrep using hreps
  have hadj (e : E) : (graph F c).Adj
      (f (rep e).1 (rep e).2.val.1) (f (rep e).1 (rep e).2.val.2) :=
    (fiberCopy F (h (rep e).1)).toHom.map_adj (rep e).2.property.1
  have hrow_mem (e : E) (j : Coord F) :
      edgeCoordinates F (f (rep e).1 (rep e).2.val.1)
        (f (rep e).1 (rep e).2.val.2) j ∈ L := by
    dsimp only [edgeCoordinates, pairPoint]
    split <;> split <;> exact hcoord _ _ _
  let x : E → Coord F → L := fun e j => ⟨_, hrow_mem e j⟩
  have hx : Function.Injective x := by
    intro e g heg
    apply Subtype.ext
    rw [← hrep e, ← hrep g]
    apply edgeCoordinates_eq_imp F (hadj e).1 (hadj g).1
    funext j
    exact congrArg Subtype.val (congrFun heg j)
  have hm : Fintype.card E ≤ sampleSize F * F.b := by
    simpa only [Fintype.card_coe, Finset.card_univ, Fintype.card_fin] using
      F.card_overlapEdges_le (Finset.univ : Finset (Fin (sampleSize F))) f
  have hA := evaluationMatrix_surjective F x hx (Nat.sub_le_sub_right hm 1)
  have hc (i : Fin F.a) (e : E) :
      ∑ m, ((evaluationMatrix F x e m : L) : K) * c (i, m) = 0 := by
    have hh := (hadj e).2 i
    simpa [evaluationMatrix, monomialValue, evaluate, x, edgeCoordinates, mul_comm] using hh
  have hconfig : configurationField C W X ≤
      L ⊔ IntermediateField.adjoin (ZMod 2) (Set.range c) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro y ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
    · apply (show IntermediateField.adjoin (ZMod 2) (Set.range c) ≤
          L ⊔ IntermediateField.adjoin (ZMod 2) (Set.range c) from le_sup_right)
      apply IntermediateField.subset_adjoin
      exact ⟨(coeffEquiv F).symm j, by simp [c, coefficients]⟩
    · exact (show L ≤ L ⊔ IntermediateField.adjoin (ZMod 2) (Set.range c) from le_sup_left) (hW j)
    · apply (show L ≤ L ⊔ IntermediateField.adjoin (ZMod 2) (Set.range c) from le_sup_left)
      have hh := hcoord i ((nonrootEquiv F).symm j).1.val ((nonrootEquiv F).symm j).2
      change coordinates F W (X i) _ _ ∈ L at hh
      simpa only [coordinates_nonroot, Prod.mk.eta, Equiv.apply_symm_apply] using hh
  have hL : Algebra.trdeg (ZMod 2) L ≤ (rootDimension F + V.card * F.b : ℕ) := by
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      using CoefficientElimination.trdeg_adjoin_range_le (E := ZMod 2) z
  have hbound := CoefficientElimination.trdeg_le_of_le_adjoin_coefficients
    L (configurationField C W X) c (evaluationMatrix F x) hA hc hconfig hL
  have hmL : E.card ≤ Fintype.card (Mono F) := by
    simpa using LinearMap.finrank_le_finrank_of_surjective hA
  have hd : F.b * V.card ≤ F.a * E.card := F.overlap_density hF Finset.univ f hroot
  have hmul := Nat.mul_le_mul_left F.a hmL
  have hnum : rootDimension F + V.card * F.b +
      F.a * (Fintype.card (Mono F) - E.card) ≤ coeffCount F + rootDimension F := by
    rw [Nat.mul_sub]
    simp only [coeffCount, card_coeffIndex]
    rw [Nat.mul_comm V.card] 
    omega
  apply hbound.trans
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    (show ((rootDimension F + V.card * F.b + F.a * (Fintype.card (Mono F) - E.card) : ℕ) : Cardinal)
      ≤ ((coeffCount F + rootDimension F : ℕ) : Cardinal) by exact_mod_cast hnum)

/-- A coefficient-only escape condition for one orientation, in the native
coefficient indexing of `PolynomialGraph.graph`. -/
theorem exists_orientation_escape (hF : F.Balanced) (o : Bool) :
    ∃ d : MvPolynomial (CoeffIndex F) (ZMod 2), d ≠ 0 ∧ ∃ T : ℕ, 1 ≤ T ∧
      ∀ (K : Type v) [Field K] [CharP K 2] (C : CoeffIndex F → K)
        (W : Fin (rootDimension F) → K) (X : Fin (T + 1) → Fin (fiberDimension F) → K),
        MvPolynomial.aeval C d ≠ 0 → (∀ i, Fiber F o C W (X i)) → ¬ Function.Injective X := by
  obtain ⟨d, hd, T, hTpos, hT⟩ := PolynomialEscape.exists_escape_polynomial_pos.{v}
    (formula F o) (by simp [sampleSize]) (transcendenceBound F hF o)
  refine ⟨MvPolynomial.rename (coeffEquiv F).symm d, ?_, T, hTpos, ?_⟩
  · intro hz
    apply hd
    apply MvPolynomial.rename_injective (coeffEquiv F).symm (coeffEquiv F).symm.injective
    simpa only [map_zero] using hz
  · intro K _ _ C W X hC hX
    let C' : Fin (coeffCount F) → K := C ∘ (coeffEquiv F).symm
    apply hT K C' W X
    · simpa only [MvPolynomial.aeval_rename] using hC
    · intro i
      apply (holds_formula_iff F o C' W (X i)).mpr
      have hc : coefficients F C' = C := by funext j; simp [coefficients, C']
      simpa only [hc] using hX i

/-- One nonzero polynomial and one positive bound control **both** orientations
and every root tuple, uniformly over arbitrary characteristic-two fields. -/
theorem exists_both_orientation_escape (hF : F.Balanced) :
    ∃ d : MvPolynomial (CoeffIndex F) (ZMod 2), d ≠ 0 ∧ ∃ T : ℕ, 1 ≤ T ∧
      ∀ (K : Type v) [Field K] [CharP K 2] (C : CoeffIndex F → K) (o : Bool)
        (W : Fin (rootDimension F) → K) (X : Fin (T + 1) → Fin (fiberDimension F) → K),
        MvPolynomial.aeval C d ≠ 0 → (∀ i, Fiber F o C W (X i)) → ¬ Function.Injective X := by
  obtain ⟨d₀, hd₀, T₀, hp₀, h₀⟩ := exists_orientation_escape.{v} F hF false
  obtain ⟨d₁, hd₁, T₁, _, h₁⟩ := exists_orientation_escape.{v} F hF true
  refine ⟨d₀ * d₁, mul_ne_zero hd₀ hd₁, max T₀ T₁, hp₀.trans (le_max_left _ _), ?_⟩
  intro K _ _ C o W X hC hX hInj
  have hC₀ : MvPolynomial.aeval C d₀ ≠ 0 := by
    intro hz
    apply hC
    simp only [map_mul, hz, zero_mul]
  have hC₁ : MvPolynomial.aeval C d₁ ≠ 0 := by
    intro hz
    apply hC
    simp only [map_mul, hz, mul_zero]
  cases o
  · let e := Fin.castLEEmb (Nat.succ_le_succ (le_max_left T₀ T₁))
    exact h₀ K C W (X ∘ e) hC₀ (fun i => hX (e i)) (hInj.comp e.injective)
  · let e := Fin.castLEEmb (Nat.succ_le_succ (le_max_right T₀ T₁))
    exact h₁ K C W (X ∘ e) hC₁ (fun i => hX (e i)) (hInj.comp e.injective)

/-- Conversely, a copy with the specified coordinates realizes the fiber. -/
theorem fiber_of_copy {K : Type*} [CommSemiring K] {o : Bool} {C : CoeffIndex F → K}
    {W : Fin (rootDimension F) → K} {X : Fin (fiberDimension F) → K}
    (f : F.graph.Copy (graph F C)) (hf : ∀ v, pointMap F o W X v = f v) :
    Fiber F o C W X := by
  constructor
  · intro p hp
    apply p.property.1
    apply f.injective
    change f p.val.1 = f p.val.2
    rw [← hf p.val.1, ← hf p.val.2]
    apply Prod.ext
    · simp only [pointMap, orientedColor, p.property.2]
    · exact hp
  · intro e i
    have he := f.toHom.map_adj e.property.1
    change (graph F C).Adj (f e.val.1) (f e.val.2) at he
    rw [← hf e.val.1, ← hf e.val.2] at he
    have hh := he.2 i
    change evaluate F C i (edgeCoordinates F (pointMap F o W X e.val.1)
      (pointMap F o W X e.val.2)) = 0 at hh
    rwa [edgeCoordinates_pointMap] at hh

/-- A bound on every root fiber in both orientations rules out an unrooted
power copy.  Connectedness gives a global orientation, and one nonroot makes
the petal coordinate tuples distinct. -/
theorem power_free_of_fiber_bounds {K : Type*} [CommSemiring K]
    (hF : F.Admissible) (C : CoeffIndex F → K) (T : ℕ)
    (hbound : ∀ (o : Bool) (W : Fin (rootDimension F) → K)
      (X : Fin (T + 1) → Fin (fiberDimension F) → K),
      (∀ i, Fiber F o C W (X i)) → ¬ Function.Injective X) :
    (F.power (T + 1)).Free (graph F C) := by
  classical
  rintro ⟨g⟩
  have hd : Turan.ProperBoolColor (F.power (T + 1)) (fun v => (g v).1) :=
    fun _ _ h => (proper F C) (g.toHom.map_adj h)
  have hor := Turan.properBoolColor_eq_or_complement
    (F.power_connected (Nat.succ_pos T) hF.1 hF.2.1) (F.powerColor_proper (T + 1)) hd
  have ho : ∃ o : Bool, ∀ v, (g v).1 = orientedColor F o (F.projection v) := by
    rcases hor with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨o, ho⟩ := ho
  let W : Fin (rootDimension F) → K := fun j =>
    (g (Sum.inl ((rootEquiv F).symm j).1)).2 ((rootEquiv F).symm j).2
  let X : Fin (T + 1) → Fin (fiberDimension F) → K := fun i j =>
    (g (Sum.inr (i, ((nonrootEquiv F).symm j).1))).2 ((nonrootEquiv F).symm j).2
  have hpoint (i : Fin (T + 1)) (v : F.Vertex) :
      pointMap F o W (X i) v = g (F.petal i v) := by
    apply Prod.ext
    · simpa only [pointMap, F.projection_petal] using (ho (F.petal i v)).symm
    · funext j
      by_cases hv : v ∈ F.roots <;>
        simp [pointMap, coordinates, hv, W, X, Turan.RootedGraph.petal]
  have hFib (i : Fin (T + 1)) : Fiber F o C W (X i) :=
    fiber_of_copy F (g.comp (F.petalCopy i)) (hpoint i)
  apply hbound o W X hFib
  intro i j hij
  obtain ⟨v, hv⟩ := hF.2.2
  let v' : F.Nonroots := ⟨v, (F.mem_nonroots v).mp hv⟩
  have heq := congrArg (fun Y => pointMap F o W Y v'.val) hij
  rw [hpoint i, hpoint j] at heq
  have hh := g.injective heq
  simpa only [F.petal_nonroot, Sum.inr.injEq, Prod.mk.injEq, and_true] using hh

/-- **Central graph escape interface.** Every balanced admissible rooted graph
has a fixed nonzero coefficient specialization polynomial and a fixed positive
fiber bound.  Good coefficients make the corresponding polynomial graph free
of the `(T+1)`-fold rooted power, over every characteristic-two field.

No finite-field cardinality, algebraic closedness, or disjoint-copy hypothesis
is assumed.  In particular this applies to cyclic rooted graphs. -/
theorem exists_escape_polynomial (hbal : F.Balanced) (hF : F.Admissible) :
    ∃ d : MvPolynomial (CoeffIndex F) (ZMod 2), d ≠ 0 ∧ ∃ T : ℕ, 1 ≤ T ∧
      ∀ (K : Type v) [Field K] [CharP K 2] (C : CoeffIndex F → K),
        MvPolynomial.aeval C d ≠ 0 → (F.power (T + 1)).Free (graph F C) := by
  obtain ⟨d, hd, T, hT, hescape⟩ := exists_both_orientation_escape.{v} F hbal
  refine ⟨d, hd, T, hT, ?_⟩
  intro K _ _ C hC
  exact power_free_of_fiber_bounds F hF C T (fun o W X hX => hescape K C o W X hC hX)

end TuranLower.GraphEscape
