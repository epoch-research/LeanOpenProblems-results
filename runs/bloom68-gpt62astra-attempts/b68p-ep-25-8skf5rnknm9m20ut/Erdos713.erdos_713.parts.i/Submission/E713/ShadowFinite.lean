import Submission.E713.ShadowOwners
import Submission.E713.ShadowBound

/-! # Finite bridge for the ordered distinct-pair shadow -/
namespace E713.Shadow
open SimpleGraph
open scoped Classical
noncomputable section

/-- `p` counts mutual used arcs with no multiplicity. Only the cost of
unused row positions involves the first-moment tail. Thresholds may be real. -/
theorem finite_bound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hf : J.Free G) (t : ℝ) {r D T : ℝ} (hr : 30 ≤ r) (hn : r ≤ size V)
    (hD : ∀ x, (G.degree x : ℝ) ≤ D) (hT : 26 ≤ T) : ∃ p : ℝ,
    (shadow G t : ℝ) / (size V)^2 ≤ p + 2*r*tail G t/(size V)^2 ∧
    p^4 ≤ 1152*(1/r + D/size V + 3*Real.sqrt (15*(2*D/T)^13/r + T*D/size V)) + 144*((1+D)/size V) := by
  exact ⟨_,owner_bound G t r (by linarith), (rowData G t r).density_bound hf hn hr hT hD⟩

end
end E713.Shadow
