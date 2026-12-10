import Submission.Cast4
import Submission.QCert4

/-! The root near the given dyadic center. -/
namespace E97Cert
open E97Num

theorem root_exists : ∃ z : Fin 56 → ℝ,
    (∀ i, |z i - (C i : ℝ) / 2^96| ≤ (1:ℝ) / 2^48) ∧
    ∀ r, (∑ k, (H r k : ℝ) * z k)^2 + 3*(∑ k, (L r k : ℝ) * z k)^2 = 4 := by
  obtain ⟨z, hz, hrow⟩ := E97Cast.ratRoot qa qb qK qJ qc qF (1/2^48) (2^37) (1/4) 6 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ (checked i).1) (fun i ↦ (checked i).2.1) (fun i ↦ (checked i).2.2.1)
    (fun i ↦ (checked i).2.2.2.1) (fun i ↦ (checked i).2.2.2.2.1)
    (fun i ↦ (checked i).2.2.2.2.2.1) (fun i ↦ (checked i).2.2.2.2.2.2)
    (by norm_num)
  refine ⟨z, fun i ↦ ?_, fun r ↦ ?_⟩
  · simpa [E97Cast.cv, qc] using hz i
  · simpa [E97Cast.cm, qa, qb, Matrix.mulVec, dotProduct] using hrow r
end E97Cert
