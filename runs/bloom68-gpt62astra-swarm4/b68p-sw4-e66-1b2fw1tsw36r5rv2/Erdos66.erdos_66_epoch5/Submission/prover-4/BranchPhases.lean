import Submission.BranchRows
import Submission.BranchTorus

/-! # Torus coordinates and small residual vectors -/

namespace Erdos66.Branch
namespace Rows
variable {R : Type} [CommRing R] {b p r d : ℕ} [Fact p.Prime] [Fact r.Prime]
  {e : Module.Basis (Fin b) ℤ R} {φ : R →+* ZMod p} {ψ : R →+* ZMod r}

noncomputable def phase (S : Rows e φ ψ d) (z : ZMod p) (j : Fin d) (l : Fin b) : ZMod p :=
  S.a j * z * φ (e l)

noncomputable def bins (S : Rows e φ ψ d) (T : ℕ) (hT : 0 < T) (z : ZMod p) :
    Fin d → Fin b → Fin T := fun j l ↦ ⟨coarse T (S.phase z j l), coarse_lt hT _⟩

noncomputable def samples (S : Rows e φ ψ d) (T : ℕ) (z : ZMod p) : Fin d → ZMod r :=
  fun j ↦ S.L (fun l ↦ (resid T (S.phase z j l) : ZMod r))

end Rows
end Erdos66.Branch
