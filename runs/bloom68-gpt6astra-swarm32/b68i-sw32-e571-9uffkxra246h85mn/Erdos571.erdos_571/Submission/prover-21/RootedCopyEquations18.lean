import Submission.RootedCopyGerms
import Submission.FiberMultiplicity

/-! Actual rooted maps into bipartite polynomial graphs embed in their coordinate fibers. -/

namespace Erdos571.RootedCopyEquations

open Function
open Erdos571.RootedCopyGerms

variable {V η κ M K X : Type*}

/-- Forget the side of a point in a two-part graph. -/
def point : X ⊕ X → X := Sum.elim id id

/-- We use `false` on the first part, matching `RootedCopyGerms.edgePoint`. -/
def side : X ⊕ X → Bool
  | .inl _ => false
  | .inr _ => true

/-- Restore the side of a point. -/
def tagged : Bool → X → X ⊕ X
  | false, x => .inl x
  | true, x => .inr x

@[simp] theorem tagged_side_point (x : X ⊕ X) : tagged (side x) (point x) = x := by
  cases x <;> rfl

@[simp] theorem point_tagged (b : Bool) (x : X) : point (tagged b x) = x := by
  cases b <;> rfl

@[simp] theorem side_tagged (b : Bool) (x : X) : side (tagged b x) = b := by
  cases b <;> rfl

theorem eq_of_side_eq_point_eq {x y : X ⊕ X}
    (hs : side x = side y) (hp : point x = point y) : x = y := by
  rw [← tagged_side_point x, ← tagged_side_point y, hs, hp]

variable [Field K] [Fintype M]

/-- The only graph-facing assumptions: cross edges are the polynomial zeros and
there are no edges inside either part. -/
def Realizes (H : SimpleGraph ((η → K) ⊕ (η → K)))
    (mon : M → ((η ⊕ η) →₀ ℕ)) (c : κ × M → K) : Prop :=
  (∀ x y, H.Adj (.inl x) (.inr y) ↔
    ∀ j : κ, value mon (fun m ↦ c (j, m)) (Sum.elim x y) = 0) ∧
  (∀ x y, ¬ H.Adj (.inl x) (.inl y)) ∧
  (∀ x y, ¬ H.Adj (.inr x) (.inr y))

/-- This is definitionally the plain rooted-map fiber used by `RootedFiberBound19`. -/
abbrev RootMapFiber (F : SimpleGraph V)
    (H : SimpleGraph ((η → K) ⊕ (η → K))) (R : Set V)
    (r : R → (η → K) ⊕ (η → K)) :=
  {f : V → (η → K) ⊕ (η → K) // Injective f ∧
    (∀ u v, F.Adj u v → H.Adj (f u) (f v)) ∧ ∀ v : R, f v = r v}

/-- The fixed root-coordinate tuple induced by a root assignment. -/
def rootCoordinates (R : Set V) (r : R → (η → K) ⊕ (η → K)) : RootCoord R η → K :=
  fun vi ↦ point (r vi.1) vi.2

/-- Free coordinates obtained from a graph map. -/
def freeCoordinates (R : Set V) (f : V → (η → K) ⊕ (η → K)) : FreeCoord R η → K :=
  fun vi ↦ point (f vi.1) vi.2

omit [Field K] in
/-- Root and free coordinates reconstruct the underlying point at every vertex. -/
theorem coordinates_freeCoordinates (R : Set V) (r : R → (η → K) ⊕ (η → K))
    (f : V → (η → K) ⊕ (η → K)) (hr : ∀ v : R, f v = r v) :
    coordinates R (rootCoordinates R r) (freeCoordinates R f) = fun v ↦ point (f v) := by
  classical
  ext v i
  by_cases hv : v ∈ R
  · simpa [coordinates, rootCoordinates, hv] using
      congrArg (fun z : (η → K) ⊕ (η → K) ↦ point z i) (hr ⟨v, hv⟩).symm
  · simp [coordinates, freeCoordinates, hv]

/-- A graph map determines a proper coloring and a solution of the coordinate equations. -/
theorem freeCoordinates_mem_colorFiber (F : SimpleGraph V)
    (H : SimpleGraph ((η → K) ⊕ (η → K))) (R : Set V)
    (r : R → (η → K) ⊕ (η → K))
    (mon : M → ((η ⊕ η) →₀ ℕ)) (c : κ × M → K)
    (hH : Realizes H mon c) (f : RootMapFiber F H R r) :
    freeCoordinates R f.val ∈ colorFiber F R mon (fun v ↦ side (f.val v))
      c (rootCoordinates R r) := by
  have hcoord := coordinates_freeCoordinates R r f.val f.property.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv hs
    have he := f.property.2.1 u v huv
    cases hu : f.val u <;> cases hv : f.val v
    · exact hH.2.1 _ _ (by simpa [hu, hv] using he)
    · simp [hu, hv, side] at hs
    · simp [hu, hv, side] at hs
    · exact hH.2.2 _ _ (by simpa [hu, hv] using he)
  · intro u v hs he
    rw [hcoord] at he
    exact f.property.1 (eq_of_side_eq_point_eq hs he)
  · intro u v huv j
    rw [hcoord]
    have he := f.property.2.1 u v huv
    cases hu : f.val u <;> cases hv : f.val v
    · exact (hH.2.1 _ _ (by simpa [hu, hv] using he)).elim
    · simpa [edgePoint, hu, hv, side, point] using (hH.1 _ _).mp
        (by simpa [hu, hv] using he) j
    · simpa [edgePoint, hu, hv, side, point] using (hH.1 _ _).mp
        (by simpa [hu, hv] using he.symm) j
    · exact (hH.2.2 _ _ (by simpa [hu, hv] using he)).elim

/-- The map-to-coordinates encoder. The coloring is retained because two opposite
parts may contain the very same coordinate vector. -/
noncomputable def rootMapEmbedding (F : SimpleGraph V)
    (H : SimpleGraph ((η → K) ⊕ (η → K))) (R : Set V)
    (r : R → (η → K) ⊕ (η → K))
    (mon : M → ((η ⊕ η) →₀ ℕ)) (c : κ × M → K)
    (hH : Realizes H mon c) :
    RootMapFiber F H R r ↪
      (V → Bool) × copyFiber F R mon c (rootCoordinates R r) where
  toFun f := (fun v ↦ side (f.val v),
    ⟨freeCoordinates R f.val, _, freeCoordinates_mem_colorFiber F H R r mon c hH f⟩)
  inj' := by
    intro f g h
    have hs := congrArg Prod.fst h
    have hx := congrArg (fun z : (V → Bool) ×
        copyFiber F R mon c (rootCoordinates R r) ↦ z.2.val) h
    apply Subtype.ext
    funext v
    apply eq_of_side_eq_point_eq (congrFun hs v)
    by_cases hv : v ∈ R
    · rw [f.property.2.2 ⟨v, hv⟩, g.property.2.2 ⟨v, hv⟩]
    · funext i
      exact congrFun hx (⟨v, hv⟩, i)

/-- A bounded coordinate fiber bounds graph-map fibers, with only the finite cost
of the possible side assignments. No finiteness assumption on the field is needed. -/
theorem no_rootMapEmbedding [Finite V] (F : SimpleGraph V)
    (H : SimpleGraph ((η → K) ⊕ (η → K))) (R : Set V)
    (r : R → (η → K) ⊕ (η → K))
    (mon : M → ((η ⊕ η) →₀ ℕ)) (c : κ × M → K)
    (hH : Realizes H mon c) (m : ℕ)
    (h : ¬ Nonempty (Fin m ↪ copyFiber F R mon c (rootCoordinates R r))) :
    ¬ Nonempty (Fin (2 ^ Nat.card V * m) ↪ RootMapFiber F H R r) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rintro ⟨f⟩
  apply h
  apply Erdos571.FiberMultiplicity.nonempty_embedding_of_finite_color_product
    (C := V → Bool) m
  simpa [Nat.card_eq_fintype_card] using
    f.trans (rootMapEmbedding F H R r mon c hH)

end Erdos571.RootedCopyEquations
