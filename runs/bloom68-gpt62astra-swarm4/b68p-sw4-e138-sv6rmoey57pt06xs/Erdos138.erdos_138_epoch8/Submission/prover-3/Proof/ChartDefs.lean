import Submission.Proof.DigitKernel
import Submission.Proof.FlagRows

/-! Address convention for the uniform digit chart. Coordinates are indexed
by `Fin (m-1)`: coordinate `i` tests digit boundary `i.val+1`, never 0 or m. -/
namespace Erdos138.Bootstrap
open Finset Guide FiberTransfer
abbrev ChartLabel (m : ℕ) := (Fin (m-1) → ℤ) × ℤ
noncomputable def chartOutside (m Λ R : ℕ) (ξ : ℝ) (n : ℕ) : Bool := by
  classical exact decide (∀ i : Fin (m-1), ξ < Int.fract (((Λ*n:ℕ):ℝ)/(R:ℝ)^(i.val+1)) ∧
    Int.fract (((Λ*n:ℕ):ℝ)/(R:ℝ)^(i.val+1)) < 1-ξ)
noncomputable def chartTag (m Λ R k : ℕ) (n : ℕ) : ChartLabel m :=
  (fun i ↦ mesh (8*k) (Λ*n) R (i.val+1), digitNorm (Λ*n) R m)

-- Quantitative certificate for the sparse refit and the subsequent lift.
structure ChartCertificate (m Λ R L k C e : ℕ) (ε ξ : ℝ) (h : ℕ → Fin 2)
    (T : Finset (FlagTemplate k (ChartLabel m))) : Prop where
  two : ∀ a d, Fits L k a d → ∀ x : ChartLabel m,
    (univ.filter (fun j : Fin k ↦ chartTag m Λ R k (a+j.val*d) = x)).card ≤ 2
  size : T.card ≤ C*(k+1)^e*R^6
  cases : ∀ a d, Fits L k a d →
    ε*(k:ℝ) ≤ ((univ.filter (fun j : Fin k ↦ chartOutside m Λ R ξ (a+j.val*d) = true)).card : ℝ) →
    (∀ c : Fin 2, ε*(k:ℝ) ≤ 8*((univ.filter (fun j : Fin k ↦
      chartOutside m Λ R ξ (a+j.val*d) = true ∧ h (a+j.val*d) = c)).card : ℝ)) ∨
      flagTemplate k a d (chartOutside m Λ R ξ) h (chartTag m Λ R k) ∈ T
  skew : ∀ (l : ℕ) (w : Fin l → ℕ), (Skew h w).card ≤ C*(l+1)^e

end Erdos138.Bootstrap
