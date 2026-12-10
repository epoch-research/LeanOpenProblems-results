import Submission.Proof.EntryStarRetune
import Submission.Proof.CoreNearEndpoint

/-! NEW R135 Retune713 ↔ NEW R135 SquareCore, on the SAME physical type,
original order, frozen B, factors, root coordinates, and activity.
The seven shared Balance713 source modules are hash-identical; these lemmas
also check the actual types and definitional identifications in the kernel. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace CoreBridge
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

theorem high_eq (n : ℕ) : SquareCore.high n = Retune713.highThreshold n := rfl

theorem rootAtom_eq (G : SimpleGraph V) (t : Sym2 V → ℝ) (a c u : V) :
    SquareCore.rootAtom G t a c u = Retune713.rootAtom G t a c u := by
  simp only [SquareCore.rootAtom,Retune713.rootAtom,mem_inter,mem_neighborFinset]

/-- Exact weights on ALL actual roots, not a fresh/current reservoir normalizer. -/
theorem width_eq (G : SimpleGraph V) (t : Sym2 V → ℝ) (p : Sym2 V) :
    SquareCore.width G t p = WeakSector.diagonalZ G t p := by
  induction p using Sym2.inductionOn with
  | _ a c =>
    change (∑ u, SquareCore.rootAtom G t a c u) = WeakSector.pairZ G t a c
    simp_rw [rootAtom_eq]
    exact Retune713.rootAtom_total G t a c

theorem mid_mem_iff (G B : SimpleGraph V) (t : Sym2 V → ℝ) (R H : ℝ) (p : Sym2 V) :
    p ∈ (Retune713.midPairs G B t R H).edgeFinset ↔ SquareCore.Mid G B t R H p := by
  rw [Retune713.mem_midPairs]
  simp only [SquareCore.Mid,width_eq]

namespace Normalization
variable {J : SimpleGraph V} {v : SquareWeight J} {D σ₀ k u₀ : ℝ}
    (O : Retune713.Normalization J v D σ₀ k u₀)

/-- Complete product with exactly the original physical squares and B-holes. -/
theorem completeProduct (hk : 0 < k) (hn : 0 < Fintype.card V) :
    SquareCore.CompleteProduct O.host (Retune713.frozen J u₀)
      (k/SquareCore.sqrtOrder V) O.residual.factor O.pack := by
  refine ⟨div_pos hk (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)),
    O.residual.factor_pos,O.residual.factor_le_one,?_⟩
  intro Q hQ
  by_cases ha : SquareCore.Allowed (Retune713.frozen J u₀) Q
  · rw [if_pos ha]
    exact O.residual.product Q ((Gibbs713.mem_allowedSquares _ _ _).mpr ⟨hQ,ha⟩)
  · rw [if_neg ha]
    exact O.residual.off_family Q (fun h => ha ((Gibbs713.mem_allowedSquares _ _ _).mp h).2)

/-- ALL fields of the square-core input are produced by the real star/Gibbs
normalization; no geometric, current-core, or balancing oracle is introduced. -/
theorem squareInput {a0 : Sym2 V → ℝ} (I : Retune713.Input J v D σ₀ k a0)
    (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) (hn : 0 < Fintype.card V) :
    SquareCore.Input O.host (Retune713.frozen J u₀) O.pack O.residual.factor
      D k (Retune713.sigma σ₀) (Retune713.theta D σ₀) (Retune713.vertexFloor σ₀) a0 := by
  refine {
    order_pos := hn
    D_pos := hD
    k_pos := hk
    sigma_pos := by dsimp [Retune713.sigma]; positivity
    theta_pos := by dsimp [Retune713.theta]; positivity
    d_pos := by dsimp [Retune713.vertexFloor]; positivity
    product := completeProduct O hk hn
    degree := O.degree I
    density := O.mass
    edge_floor := O.residual.edge_floor
    vertex_floor := O.residual.vertex_floor
    activity := ?_
    local_nine := ?_ }
  · intro e
    exact ⟨by linarith [O.budget e,I.activity e],I.original_cap e⟩
  · intro a u hau
    have he : (O.host.neighborFinset a).filter ((Retune713.frozen J u₀).Adj u) =
        O.host.neighborFinset a ∩ (Retune713.frozen J u₀).neighborFinset u := by
      ext z
      simp
    rw [he]
    exact O.local_degree a u hau

/-- The two APIs count the identical ONCE-counted BOTH-mid error. -/
theorem midError_eq (R H : ℝ) :
    SquareCore.midError O.pack (Retune713.frozen J u₀) O.residual.factor R H = O.bothBadMass R H := by
  unfold SquareCore.midError Retune713.Normalization.bothBadMass
  apply sum_congr rfl
  intro Q _
  have he : (¬∀ p ∈ Q, SquareCore.Mid O.host (Retune713.frozen J u₀) O.residual.factor R H p) ↔
      ∃ p ∈ Q, p ∉ (O.mid R H).edgeFinset := by
    simp only [Retune713.Normalization.mid,mid_mem_iff,not_forall,exists_prop]
  simp only [he]
end Normalization

namespace Retuned
variable {J : SimpleGraph V} {v : SquareWeight J} {D σ₀ k M : ℝ} {a0 : Sym2 V → ℝ}
    {T : Retune713.Schedule.{u} D σ₀ k} (E : Retune713.Endpoint J v D σ₀ k M a0 T)

/-- SAME original M, all original root coordinates, new current q/2 funds.
Only whole-square restriction occurs after the original normalization. -/
def maskedFunds (A : Finset (SquareKey V)) (_hk : 0 < k) (hM : 0 < M) :
    FundedPack E.normalization.host (k/Real.sqrt (Fintype.card V)) M :=
  (E.normalization.pack.restrict A).fundedBalanced _ M
    (fun Q hQ => by
      have ho := E.normalization.residual.off_family Q
        (fun h => hQ ((Gibbs713.mem_allowedSquares _ _ _).mp h).1)
      change (if Q ∈ A then E.normalization.pack.weight Q else 0) = 0
      change E.normalization.pack.weight Q = 0 at ho
      simp only [ho,ite_self])
    (fun Q => (E.normalization.pack.restrict_le A Q).trans (E.normalization.residual.cap Q))
    (fun p y => by
      have hm := div_le_div_of_nonneg_right
        (E.normalization.pack.q_mono (E.normalization.pack.restrict_le A) p y) (by norm_num : (0:ℝ) ≤ 2)
      exact hm.trans ((E.balanced p y) ▸ E.funds.mu_le hM (p,y)))
    (fun e _ => by
      have hm := E.normalization.pack.edgeLoad_mono (E.normalization.pack.restrict_le A) e
      have hi := E.normalization.budget e
      have hc := E.input_provenance.load_cap e
      linarith)

@[simp] theorem maskedFunds_pack (A : Finset (SquareKey V)) (hk : 0 < k) (hM : 0 < M) :
    (maskedFunds E A hk hM).pack = E.normalization.pack.restrict A := rfl
@[simp] theorem maskedFunds_mu (A : Finset (SquareKey V)) (hk : 0 < k) (hM : 0 < M) (p : Sym2 V) (y : V) :
    (maskedFunds E A hk hM).mu (p,y) = (E.normalization.pack.restrict A).q p y/2 := rfl

theorem maskedFunds_tight (A : Finset (SquareKey V)) (hk : 0 < k) (hM : 0 < M) :
    (maskedFunds E A hk hM).Tight := (E.normalization.pack.restrict A).balanced_tight
end Retuned
end
end CoreBridge
