import Submission.TreeCutOriented

/-!
# From physical proper-state tests to stationary cut mass

This module connects the combinatorial recursion to the stationary cut law.
The hypotheses are selected-core no-packing and light physical tests at every
proper state. The completion count `B` is a proved consequence, not an assumed
probability or count estimate. Arbitrary selection/avoidance conditions remain
inside `E` at every stage.
-/

noncomputable section
open scoped Classical

namespace Erdos571.TreeCut
open Finset SimpleGraph StationaryTree RootedPacking

variable {W V : Type*} [Fintype W] [Fintype V]

/-- The selected full assignments in one exterior fibre. -/
def cutFibre (D : W → Prop) (E : (W → V) → Prop) (ψ : Exterior D → V) : Finset (W → V) :=
  Finset.univ.filter (fun φ => E φ ∧ (fun w : Exterior D => φ w.val) = ψ)

/-- The moving coordinates, without role tags on their host images. -/
def movingArray (D : W → Prop) (φ : W → V) : Moving D → V := fun w => φ w.val

lemma movingArray_injOn_cutFibre (D : W → Prop) (E : (W → V) → Prop) (ψ : Exterior D → V) :
    Set.InjOn (movingArray D) (cutFibre D E ψ : Set (W → V)) := by
  intro φ hφ η hη he
  have hφ' := (Finset.mem_filter.mp hφ).2.2
  have hη' := (Finset.mem_filter.mp hη).2.2
  funext w
  by_cases hw : D w
  · exact congrFun he ⟨w, hw⟩
  · exact (congrFun hφ' ⟨w, hw⟩).trans (congrFun hη' ⟨w, hw⟩).symm

/-- Explicit physical tests on unknown coordinates of every selected partial
fibre. Tests may depend on the fixed exterior and all earlier assignments. -/
def CutFibreTests (D : W → Prop) (E : (W → V) → Prop) (q : ℕ) : Prop :=
  ∀ (ψ : Exterior D → V) (A : Finset (Moving D)) (z : Moving D → V),
    A.Nonempty → A ≠ Finset.univ → ∃ P : Finset (Moving D), Disjoint P A ∧
      ¬HasPacking (fun c : fibre (cutFibre D E ψ) (movingArray D) A z =>
        Set.range (fun u : P => movingArray D c.val u.val)) q

/-- The macro selected-completion bound, uniformly in the fixed exterior. -/
theorem cutFibre_card_le (D : W → Prop) (E : (W → V) → Prop) (t q : ℕ)
    (hno : ∀ ψ : Exterior D → V,
      ¬HasPacking (fun c : cutFibre D E ψ => Set.range (movingArray D c.val)) t)
    (htest : CutFibreTests D E q) (ψ : Exterior D → V) :
    (cutFibre D E ψ).card ≤ fibreConstant (Fintype.card (Moving D)) t q :=
  selected_completion_bound (cutFibre D E ψ) (movingArray D) t q
    (movingArray_injOn_cutFibre D E ψ) (hno ψ) (htest ψ)

variable [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The full physical-tests-to-cut-probability implication. -/
theorem stationary_selected_cut (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {T : SimpleGraph W} (hT : T.IsTree) (D : W → Prop) (hr : ∃ r, ¬D r)
    (E : (W → V) → Prop) (t q : ℕ)
    (hno : ∀ ψ : Exterior D → V,
      ¬HasPacking (fun c : cutFibre D E ψ => Set.range (movingArray D c.val)) t)
    (htest : CutFibreTests D E q) :
    prob G T E ≤ (fibreConstant (Fintype.card (Moving D)) t q : ℝ) *
      (Fintype.card V : ℝ)^((incidentGraph T D).edgeFinset.card - Fintype.card (Moving D)) /
        d^(incidentGraph T D).edgeFinset.card := by
  apply stationary_cut_bound G hG hd hmin hT D hr E
    (fibreConstant (Fintype.card (Moving D)) t q)
  intro ψ
  exact cutFibre_card_le D E t q hno htest ψ

/-- The same selected-cut theorem in any recorded orientation. -/
theorem oriented_selected_cut (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {T : SimpleGraph W} (hT : T.IsTree) (side : V → Bool) (σ : W → Bool)
    (D : W → Prop) (hr : ∃ r, ¬D r) (E : (W → V) → Prop) (t q : ℕ)
    (hno : ∀ ψ : Exterior D → V,
      ¬HasPacking (fun c : cutFibre D E ψ => Set.range (movingArray D c.val)) t)
    (htest : CutFibreTests D E q) :
    orientedProb G T side σ E ≤ 2 * (fibreConstant (Fintype.card (Moving D)) t q : ℝ) *
      (Fintype.card V : ℝ)^((incidentGraph T D).edgeFinset.card - Fintype.card (Moving D)) /
        d^(incidentGraph T D).edgeFinset.card := by
  apply oriented_cut_bound G hG hd hmin hT side σ D hr E
    (fibreConstant (Fintype.card (Moving D)) t q)
  intro ψ
  exact cutFibre_card_le D E t q hno htest ψ

end Erdos571.TreeCut
