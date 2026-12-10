import Submission.Proof.WeakBernoulliBound
import Submission.Proof.WeakSourceAssembly
import Submission.Proof.WeakMiddle

/-! The exact fixed-width SINGLE-weak targets. These definitions do not assert
any forcing theorem. The full original carrier and all physical roots are used. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

noncomputable def physicalKey (G : SimpleGraph V) (C : ℕ) (U : ℝ) : SquareKey V → Prop :=
  Sym2.lift ⟨fun p q => (pairCodeg G p ≤ C ∨ pairCodeg G q ≤ C) ∧
    (pairCodeg G p : ℝ) ≤ U ∧ (pairCodeg G q : ℝ) ≤ U,
    fun _ _ => propext (by tauto)⟩

noncomputable def physicalSquares (G K : SimpleGraph V) (C : ℕ) (U : ℝ) :
    Finset (SquareKey V) := (squares K).filter (physicalKey G C U)

@[simp] lemma physicalKey_mk (G : SimpleGraph V) (C : ℕ) (U : ℝ) (r s : Rung V) :
    physicalKey G C U (squareKey r s) ↔
      (codeg G r.1 s.2 ≤ C ∨ codeg G r.2 s.1 ≤ C) ∧
      (codeg G r.1 s.2 : ℝ) ≤ U ∧ (codeg G r.2 s.1 : ℝ) ≤ U := Iff.rfl

/-- At least ONE full-root weighted normalizer is at most R. -/
noncomputable def singleKey (G : SimpleGraph V) (t : Sym2 V → ℝ) (R : ℝ) : SquareKey V → Prop :=
  Sym2.lift ⟨fun p q => diagonalZ G t p ≤ R ∨ diagonalZ G t q ≤ R,
    fun _ _ => propext or_comm⟩

noncomputable def singleSquares (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (B : Set (Sym2 V)) (R : ℝ) : Finset (SquareKey V) :=
  (squares G).filter fun q => allowedKey B q ∧ singleKey G t R q

noncomputable def singleMass (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (B : Set (Sym2 V)) (R b : ℝ) : ℝ :=
  ∑ q ∈ singleSquares G t B R, b * squareProduct t q

/-- Only DISTINCT off-B physical pairs are capped. There is no diagonal/loop
cap: codeg(x,x)=degree(x) is deliberately unrestricted here. -/
def OffBMesocap (G : SimpleGraph V) (B : Set (Sym2 V)) (U : ℝ) : Prop :=
  ∀ x y : V, x ≠ y → s(x,y) ∉ B → (codeg G x y : ℝ) ≤ U

lemma physicalKey_min_max (G : SimpleGraph V) (C : ℕ) (U : ℝ) (p q : Sym2 V) :
    physicalKey G C U s(p,q) ↔
      min (pairCodeg G p) (pairCodeg G q) ≤ C ∧
      max (pairCodeg G p : ℝ) (pairCodeg G q : ℝ) ≤ U := by
  change ((pairCodeg G p ≤ C ∨ pairCodeg G q ≤ C) ∧
    (pairCodeg G p : ℝ) ≤ U ∧ (pairCodeg G q : ℝ) ≤ U) ↔ _
  simp only [min_le_iff,max_le_iff]

lemma singleKey_min (G : SimpleGraph V) (t : Sym2 V → ℝ) (R : ℝ) (p q : Sym2 V) :
    singleKey G t R s(p,q) ↔ min (diagonalZ G t p) (diagonalZ G t q) ≤ R := by
  change (diagonalZ G t p ≤ R ∨ diagonalZ G t q ≤ R) ↔ _
  simp only [min_le_iff]

universe u
/-- Requested unconditional physical statement, with u,N BEFORE the host. -/
def PhysicalLaw (D : ℝ) (C : ℕ) (ζ : ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      (∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
      ζ * (Fintype.card V : ℝ)^2 ≤
        (physicalSquares G G C (u * Real.sqrt (Fintype.card V))).card →
      Nonempty (F160.graph.Copy G)

/-- Requested unconditional weighted statement on arbitrary coherent edge factors. -/
def WeightedLaw (D k R ε : ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (B : Set (Sym2 V))
      (t : Sym2 V → ℝ), N ≤ Fintype.card V → F160.graph.Free G →
      (∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
      (∀ e ∈ G.edgeFinset, 0 ≤ t e ∧ t e ≤ 1) →
      OffBMesocap G B (u * Real.sqrt (Fintype.card V)) →
      singleMass G t B R (k / Real.sqrt (Fintype.card V)) ≤
        ε * Fintype.card V * Real.sqrt (Fintype.card V)

end SingleWeak
