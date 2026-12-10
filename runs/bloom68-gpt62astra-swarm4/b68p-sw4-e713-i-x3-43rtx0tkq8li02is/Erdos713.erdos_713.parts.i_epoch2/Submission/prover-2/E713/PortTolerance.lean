import Submission.E713.PortData

/-! # Finite relative error bounds used before diagonal selection -/
namespace E713.Port
noncomputable section

def Panels.Within {n : ℕ} {H : SimpleGraph (Fin n)} (r : Panels H) (ε : ℝ) : Prop :=
  (r.badW : ℝ) ≤ ε * (n : ℝ)^2 ∧
  (r.mass : ℝ) ≤ 3 * (PoorDarts H : ℝ) + ε * (n * Real.sqrt n) ∧
  (r.missing : ℝ) ≤ ε * n

def HasApprox {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) : Prop :=
  ∃ H : SimpleGraph (Fin n), H ≤ G ∧ ∃ r : Panels H,
    (Darts G : ℝ) - Darts H ≤ ε * (n * Real.sqrt n) ∧ r.Within ε

end
end E713.Port
