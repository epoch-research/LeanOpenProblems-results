import Submission.Erdos713.Link
import Submission.Erdos713.CleanCell
import Submission.Erdos713.RouteSelect

/-! Compatibility between link certificates, local cell kernels, and normalized adjacency. -/

open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace E713
noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W]

theorem boundedCovers_of_linkFree {s : ℕ} (G : SimpleGraph V) (h : LinkFree G s) :
    Wedge.HasBoundedCovers G (4*s) := by
  intro a u hau
  obtain ⟨S,hs,hcov⟩ := link_cover G h hau.symm
  refine ⟨S,S,by omega,?_⟩
  intro b v h
  obtain ⟨hba,hvu,hub,hbv,hva⟩ := h
  exact hcov b v hub hbv hva.symm hba hvu

def linkCopy {s : ℕ} {G : SimpleGraph W} {D : SimpleGraph V} (ι : V ↪ W) (hι : D ≤ G.comap ι)
    {a b : V} (M : LinkConfig D s a b) : LinkConfig G s (ι a) (ι b) where
  left i := ι (M.left i)
  right i := ι (M.right i)
  injLeft := ι.injective.comp M.injLeft
  injRight := ι.injective.comp M.injRight
  disj _ _ h := M.disj _ _ (ι.injective h)
  ax i := hι (M.ax i)
  edge i := hι (M.edge i)
  ay i := hι (M.ay i)
  notY i h := M.notY i (ι.injective h)
  notX i h := M.notX i (ι.injective h)

theorem linkFree_sub {s : ℕ} {G : SimpleGraph W} {D : SimpleGraph V} (ι : V ↪ W) (hι : D ≤ G.comap ι)
    (hf : LinkFree G s) : LinkFree D s := by
  rintro a b hab ⟨Q⟩
  exact hf _ _ (hι hab) ⟨linkCopy ι hι Q⟩

namespace Wedge

@[simp] theorem ind_eq_adjMatrix (D : SimpleGraph V) (a b : V) : ind D a b = D.adjMatrix ℝ a b := by
  simp only [ind,SimpleGraph.adjMatrix_apply]

theorem adjWeight_eq_scaled (D : SimpleGraph V) (Δ : ℝ) :
    (adjWeight D Δ : Matrix V V ℝ) = Δ⁻¹ • D.adjMatrix ℝ := by
  ext i j
  simp [adjWeight,div_eq_mul_inv,mul_comm]

theorem adjWeight_eq_adjWeight_swap (D : SimpleGraph V) (Δ : ℝ) (a b : V) :
    adjWeight D Δ a b = adjWeight D Δ b a := by rw [adjWeight,adjWeight,ind_comm D a b]

end Wedge
end
end E713
