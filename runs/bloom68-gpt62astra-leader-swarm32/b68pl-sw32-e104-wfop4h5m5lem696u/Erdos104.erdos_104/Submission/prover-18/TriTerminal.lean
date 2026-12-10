import Submission.TriLaw
import Submission.TriForbidden

/-! # Verified finite obstruction, consuming the actual proper snapshot of the marked diagram -/
namespace Erdos104
universe u v w

theorem triTerminal (d K R : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, 0 < m ∧ ∃ N, TriLaw.{u,v,w} d K R m N := by
  obtain ⟨m,hm,N,cap⟩ := TriForbidden.all_pairs.{u,v,w} d K R hd
  exact ⟨m,hm,N,fun D J γ h H rh hK s ↦ cap D J γ h H rh hK (fun _ _ _ _ he ↦ s.Z_inj (congrArg Prod.fst he))⟩

end Erdos104
