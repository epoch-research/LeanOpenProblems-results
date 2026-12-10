import Submission.Proof.ChordDivisor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Actual Euclidean unit circles in the complex plane

This is a theorem about generic real plane points written as `(z, conj z)`,
not about unconstrained pairs of complex branches or a formal real locus. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField
open scoped ComplexConjugate

private theorem complex_unit_iff (z : ℂ) : z * conj z = 1 ↔ ‖z‖ = 1 := by
  rw [Complex.mul_conj,show (1:ℂ) = ((1:ℝ):ℂ) from rfl,Complex.ofReal_inj,Complex.normSq_eq_norm_sq]
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; rw [h,one_pow]

/-- For algebraically closed conjugation-stable constants, the chord is a
square over the actual separate-closure compositum **iff** the two generic
points have a common radius-one center with coordinates in the constants. -/
theorem complex_closures_iff (k : Subfield ℂ) [IsAlgClosed k] (hc : ∀ z ∈ k, conj z ∈ k)
    {x y : ℂ} (hx : Transcendental k x) (hy : Transcendental k⟮x⟯ y)
    {s r : curveField k x} {t w : curveField k y}
    (hr : (r : ℂ) = conj (s : ℂ)) (hw : (w : ℂ) = conj (t : ℂ))
    (hs : (s : ℂ) ∉ k) (ht : (t : ℂ) ∉ k) :
    IsSquare (chord s r t w) ↔ ∃ h : k, ‖(s : ℂ)-h‖ = 1 ∧ ‖(t : ℂ)-h‖ = 1 := by
  let τ : k →+* k := ((starRingEnd ℂ).comp k.subtype).codRestrict k (fun c ↦ hc c c.2)
  have he := real_closures_iff hx hy (starRingEnd ℂ) (fun z ↦ star_star z) τ (fun _ ↦ rfl) hr hw
    (fun c h ↦ hs (h ▸ c.2)) (fun c h ↦ ht (h ▸ c.2))
  have hh (h : k) : algebraMap k ℂ h = (h : ℂ) := rfl
  simpa only [← map_sub,complex_unit_iff,hh] using he

/-- The nonsquare statement in unbundled ambient-field language: quantify
only over roots *belonging to the compositum*, not over the algebraic closure. -/
theorem complex_no_root (k : Subfield ℂ) [IsAlgClosed k] (hc : ∀ z ∈ k, conj z ∈ k)
    {x y : ℂ} (hx : Transcendental k x) (hy : Transcendental k⟮x⟯ y)
    {s r : curveField k x} {t w : curveField k y}
    (hr : (r : ℂ) = conj (s : ℂ)) (hw : (w : ℂ) = conj (t : ℂ)) (hs : (s : ℂ) ∉ k) (ht : (t : ℂ) ∉ k)
    (exc : ¬ ∃ h : k, ‖(s : ℂ)-h‖ = 1 ∧ ‖(t : ℂ)-h‖ = 1) :
    let D := ((s : ℂ)-t)*((r : ℂ)-w)
    ¬ ∃ z ∈ curveField k x ⊔ curveField k y, z^2 = (4-D)/D := by
  dsimp only
  rintro ⟨z,hz,e⟩
  apply exc ((complex_closures_iff k hc hx hy hr hw hs ht).mp ?_)
  refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
  change (4-((s : ℂ)-t)*((r : ℂ)-w))/(((s : ℂ)-t)*((r : ℂ)-w)) = z*z
  simpa only [sq] using e.symm

end
end Audit104.ChordDivisor
