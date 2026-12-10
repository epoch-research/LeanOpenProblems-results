import Submission.CloudInputs
import Submission.LocalProjectedRank

/-! # Physical hypotheses for projected-charge bounds on local rich-motion packets -/

noncomputable section
open scoped Matrix
namespace Erdos1083.MotionMoment3
open CayleyCenter CloudCharge Hilbert BaseSupport

variable {Z : Type*} {a b : Z → Fin 3 → ℝ} {T : Finset Z} {D q : ℕ}

/-- A two-step extension of the real packet data supplies the *presentation-uniform*
regular-component estimate, in the target-first convention of the charge. -/
theorem PointReady.pointReg (h : PointReady a b T D q) {k K : Type} [Field k] [Field K]
    [Algebra k K] (ι : ℝ →+* k) :
    CloudCharge.PointReg (K := K) T (fun z => ι ∘ a z) (fun z => ι ∘ b z) (q * D) 1 := by
  intro B hB A _ _ φ hker
  rw [one_mul]
  apply h.regular ((algebraMap k K).comp ι) φ B hB
  intro z hz
  have he : ((algebraMap k K).comp ι) ∘ Sum.elim (b z) (a z) =
      algebraMap k K ∘ Sum.elim (ι ∘ b z) (ι ∘ a z) := by
    funext v; cases v <;> rfl
  rw [he]; exact hker z hz

/-- Constant-field split-null cliques inherit the real packet cap, including both
three-dimensional spherical parity cases. -/
theorem PointReady.pointClip (h : PointReady a b T D q) {k : Type} [Field k] (ι : ℝ →+* k) :
    CloudCharge.PointClip T (fun z => ι ∘ a z) (fun z => ι ∘ b z) D 1 := by
  intro B hB hn
  simpa only [one_mul, show 3-1=2 from rfl] using h.nullsMap ι B hB hn

/-- Import point estimates over the constant/frame field without changing either parity or
projected sites. This specialization has `m=b₀=1`, intrinsic budget `4D` and visible budget `D`.
The law need be available on each finite family of *labels*, not only the set of sites. -/
theorem localProjectionLaw_of_pointCharge {k K : Type} [Field k] [Field K] [Algebra k K]
    (ι : ℝ →+* k) (t : Fin 3) (u : Edge 3 → K) (fee : ℕ)
    (h : ∀ (Z : Type) (a b : Z → Fin 3 → k) (T : Finset Z) (D : ℕ), 0 < D →
      T.card ≤ D^3 → CloudCharge.PointReg (K := K) T a b (4 * D) 1 →
      CloudCharge.PointClip T a b D 1 → ∀ s : Bool,
      T.card ≤ fee * imageHilbert (cloud (fun z : T => (algebraMap k K ∘ b z) -
        (cayley u * Matrix.diagonal (fun j => if j = t then (if s then (-1 : K) else 1) else 1)) *ᵥ
          (algebraMap k K ∘ a z))) D) :
    LocalProjectionLaw K ((algebraMap k K).comp ι) t u fee 1 := by
  intro Z a b T D hd hT s
  simpa only [one_mul, translatedHilbert, RealFrame.visible, RingHom.coe_comp, Function.comp_assoc] using h Z _ _ T D hd hT.mass (hT.pointReg ι) (hT.pointClip ι) s

end Erdos1083.MotionMoment3
