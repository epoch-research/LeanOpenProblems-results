import Submission.HNSix.Rep

/-! The continuous-orbit subspace of a not necessarily continuous translation
representation is closed: nearby input vectors have uniformly nearby orbits. -/
noncomputable section
namespace HNSix.TrRep
open Set
variable {G E : Type*} [AddCommGroup G] [PseudoMetricSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous vectors, without assuming any continuity of the representation. -/
def contSubmodule (π : TrRep G E) : Submodule ℝ E where
  carrier := {w | Continuous (fun t => π.U t w)}
  zero_mem' := by simpa using (continuous_const : Continuous (fun _ : G => (0:E)))
  add_mem' {u v} hu hv := by
    simp only [mem_ofPred_eq] at *; simp only [map_add]; fun_prop
  smul_mem' a v hv := by
    simp only [mem_ofPred_eq] at *; simp only [map_smul]; fun_prop

theorem isClosed_contSubmodule (π : TrRep G E) : IsClosed (π.contSubmodule : Set E) := by
  apply closure_subset_iff_isClosed.mp
  intro v hv
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨u,hu,hvu⟩ := Metric.mem_closure_iff.mp hv (ε/3) (by linarith)
  obtain ⟨δ,hδ,H⟩ := Metric.continuous_iff.mp (show Continuous (fun t => π.U t u) from hu) x (ε/3) (by linarith)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  calc dist (π.U y v) (π.U x v) ≤ dist (π.U y v) (π.U y u) + dist (π.U y u) (π.U x u) +
        dist (π.U x u) (π.U x v) := dist_triangle4 _ _ _ _
    _ < ε := by rw [LinearIsometryEquiv.dist_map,LinearIsometryEquiv.dist_map,dist_comm u v]; linarith [H y hy]

/-- Orthogonal projection gives an actual decomposition in the Hilbert space,
not just an approximation of the coefficient by continuous functions. -/
theorem exists_continuous_add_sing [CompleteSpace E] (π : TrRep G E) (v : E) :
    ∃ c e : E, v = c + e ∧ Continuous (fun t => π.U t c) ∧ π.Sing e := by
  let K := π.contSubmodule
  let : CompleteSpace K := π.isClosed_contSubmodule.isComplete.completeSpace_coe
  refine ⟨K.starProjection v, v - K.starProjection v, by abel, K.starProjection_apply_mem _, ?_⟩
  intro w hw
  exact K.sub_starProjection_mem_orthogonal v w hw

end HNSix.TrRep
