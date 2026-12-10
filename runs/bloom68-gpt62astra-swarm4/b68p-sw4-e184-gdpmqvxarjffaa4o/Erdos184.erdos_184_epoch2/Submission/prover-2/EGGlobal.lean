import Submission.EGInduct
import Submission.EGPosaCard
import Submission.EGPosaWeight

/-! # Linear decomposition from the one-sided estimate -/
namespace EG

theorem rotationLaw (V : Type*) [DecidableEq V] : RotationLaw V := by
  intro E hs he hl
  obtain ⟨p, hp⟩ := exists_longest he
  exact ⟨ends E p, hp.ends_nonempty, hp.ends_subset_verts,
    posa_card hs hp, posa_weight hp hl⟩

theorem linear_of_one_sided {V : Type*} [DecidableEq V] (h : OneSided V) :
    ∃ C : ℕ, ∀ E : Finset (Sym2 V), simple E → cost E ≤ C*(verts E).card :=
  linear_of_local h (rotationLaw V)
end EG
