import Submission.PlaneRow
import Submission.QuarticRow
import Submission.RealLifts

/-! # Projecting a plane row to a quartic row

Both charts keep the square as first coordinate. The second coordinate can be
chosen after the plane section is classified, preserving the marks, size bound, and cap.
-/

noncomputable section
namespace Erdos104.PlaneRows
open Polynomial Finset
open scoped ComplexConjugate
universe u

/-- The ordinate of the split lift: conjugate square in one chart, height in the other. -/
def ord (j : Bool) (z : ℂ) : ℂ :=
  if j then (LiftedQuartic.height z : ℂ) else conj (z ^ 2)

private theorem joined_ord (j : Bool) (z : Fin 3 → ℂ) (q : ℂ)
    (hu : ∀ i, dist (z i) q = 1) (hf : ‖z 0 + z 1 + z 2 - q‖ = 1)
    (hp : Function.Injective (fun i ↦ z i ^ 2)) :
    (ord j (z 0) - ord j (z 1)) * (z 2 ^ 2 - z 1 ^ 2) =
      (ord j (z 2) - ord j (z 1)) * (z 0 ^ 2 - z 1 ^ 2) := by
  obtain ⟨w, _, _, hw⟩ := QuarticCarrier.branched_weight z q hu hf hp
  simp only [QuarticCarrier.real_lift] at hw
  have hx : z 0 ^ 2 = (1 - w) * z 1 ^ 2 + w * z 2 ^ 2 := congrFun hw 0
  have hy : ord j (z 0) = (1 - w) * ord j (z 1) + w * ord j (z 2) := by
    cases j
    · exact congrFun hw 1
    · exact congrFun hw 2
  rw [hy, hx]
  ring

/-- Project the entire two-snapshot row into either chart of a classified quartic. -/
def Row.quartic {I : Type u} [Fintype I] {n : ℕ} (R : Row I n) {j : Bool}
    (p : ℂ[X][X]) (irred : Irreducible p) (dY : 2 ≤ p.natDegree)
    (bounded : p.natDegree ≤ 4 ∧ ∀ k ≤ 4, (p.coeff k).natDegree ≤ 4 - k)
    (top : ∃ k ≤ 4, (p.coeff k).coeff (4 - k) ≠ 0)
    (on : ∀ z, R.r * LiftedQuartic.height z + 2 * (R.s * z ^ 2).re + R.d = 0 →
      p.eval₂ (aeval (z ^ 2)).toRingHom (ord j z) = 0) : QuarticRows.Row I n 8 := by
  classical
  let xy (z : ℂ) := (z ^ 2, ord j z)
  refine {
    p := p
    irred := irred
    dY := dY
    bounded := bounded
    top := top
    pt := fun t r e ↦ xy (R.z t r e)
    onCurve := fun t r e ↦ on _ (R.plane t r e)
    joined := fun t e ↦ joined_ord j (fun i ↦ R.z t i e) (R.q t e)
      (R.unit t e) (R.fourth t e) (R.proper t e)
    fixed := fun e ↦ congrArg xy (R.fixed e)
    moves := R.moves
    proper := R.proper
    size := ?_
    cap := R.cap }
  intro r _
  change (univ.image (Prod.map xy xy ∘ fun e ↦ (R.z false r e, R.z true r e))).card ≤ n
  rw [image_comp]
  exact card_image_le.trans (R.size r)

end Erdos104.PlaneRows
