import Submission.FoldQuota

/-! # Finite-index specialization for the stable-pocket input -/
namespace Erdos104.FoldQuota
open Finset SnapshotCore CircleJacobian

theorem fin (HQ : AdditiveStatic.StaticQuota ℝ) :
    ∀ j:ℕ, ∃N:ℕ,∀n, N≤n → ∀m,∀s:Shot (Fin m) (Fin n),
      ∀g:Fin n→Pt ℝ,∀col:Fin n→Fin 3,∀(v:Fin 3)(T:Finset (Fin m)),
      (∀e∈T,s.foldedFlag g v e ∧ ∀r,col (s.idx e r)=r) → j*T.card < n^2 := by
  intro j
  obtain ⟨N,H⟩ := colored HQ j
  exact ⟨N,fun n hn _ s => H n hn s (by simp)⟩
end Erdos104.FoldQuota
