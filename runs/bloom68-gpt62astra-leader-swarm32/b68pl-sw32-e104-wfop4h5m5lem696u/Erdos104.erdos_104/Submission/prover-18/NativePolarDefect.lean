import Submission.ParabolicSidon
import Submission.ParabolicTransverse
import Submission.YieldQuota
import Submission.PolarDefect

/-! # Nontangent budget at the actual opposite-pole node -/
noncomputable section
open scoped Classical
namespace Erdos104.ParabolicSidon
open Finset FixedSpokes ParabolicScale ParabolicChart ParabolicFiber
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) [CharZero (Residue v)] (P : Family I A B C F)
    {E : Finset I} {o s γ μ r o₀ w₀ : F}

/-- `tS T j` is any common threshold for the genuine low-degree scalar quota.
The line and parabola supply that roster without hypotheses off marked edges. -/
theorem defect (D : Chart v P E o s γ μ) (d j n : ℕ)
    (tV tG : ℕ→ℕ) (tS : ℕ→ℕ→ℕ) (Q : YieldQuota.Budget v E P.a P.b P.c tV tG)
    (marks : ∀ e∈E, Opp v P r o₀ w₀ e) (inj : Set.InjOn P.q ↑E)
    (sca : ∀ T q U, U⊆E → Nonempty (PolarScores.ScalarRoster U P.b P.c P.a D.ξ T) →
      ∀ m:ℕ, tS T q ≤ m → PolarScores.width U P.a P.b P.c ≤ m → q*U.card ≤ m^2)
    (hn : PolarDefect.threshold j d tV tS ≤ n) (w : PolarScores.width E P.a P.b P.c ≤ n)
    (ab : PolarScores.Cap E P.a P.b d) (cb : PolarScores.Cap E P.c P.b d)
    (ac : PolarScores.Cap E P.a P.c d) : j*(E.filter (fun e => ¬Tangent v P s o μ e)).card ≤ n^2 := by
  have H := PolarDefect.defect (scores v P D) d j tV tS (fun q U sub nonTan ⟨p,hp⟩ m hm hw =>
    Q.lines q U sub (ParabolicTransverse.point v P D sub (fun _ he => marks _ (sub he))
      (inj.mono (Finset.coe_subset.mpr sub)) p.1 (fun e he => congrArg Prod.fst (hp e he)) nonTan) m hm hw)
    sca n hn w ab cb ac
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) H
  intro e he; exact mem_filter.mpr (mem_filter.mp he)

end Erdos104.ParabolicSidon
