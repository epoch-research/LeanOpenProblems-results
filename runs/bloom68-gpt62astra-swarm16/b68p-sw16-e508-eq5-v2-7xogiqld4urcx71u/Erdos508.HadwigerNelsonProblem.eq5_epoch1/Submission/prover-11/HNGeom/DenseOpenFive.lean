import Submission.HNGeom.Crescent4
import Submission.HNGeom.TagBridge
import Submission.HNGeom.MeshDriver

/-! # A dense open five-colouring of the plane cannot avoid unit distance -/

namespace HNGeom

/-- Five pairwise disjoint open classes with dense union cannot all be independent
for unit distance. The complement of the union need not be empty. -/
theorem no_dense_open_five (O : Fin 5 → Set ℂ) (hopen : ∀ i, IsOpen (O i))
    (hdisj : Pairwise fun i j => Disjoint (O i) (O j))
    (hfree : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, ‖x - y‖ ≠ 1)
    (hdense : Dense (⋃ i, O i)) : False := by
  have hlink : TagBridge.LinkedUnitFree O := TriRigidity.no_linked_unit O hopen hdense hfree
  obtain ⟨n, A, D, hpos, hcard, hchord, htri⟩ :=
    TagBridge.exists_vote_data hopen hfree hdense hlink (HNMesh.isCompact_box 12)
  have hcover (x : ℂ) : ∃ i, x ∈ closure (O i) := by
    have hx := hdense x
    rw [closure_iUnion_of_finite] at hx
    exact Set.mem_iUnion.mp hx
  have hbox : HNMesh.box 10 ⊆ HNMesh.box 12 := fun _ hx =>
    HNMesh.ball_near_box hx (Metric.mem_ball_self (by norm_num))
  exact HNMeshDriver.no_mesh A D hopen (fun i {_ _} hx hy => hfree i _ hx _ hy)
    hdisj hcover hpos (fun x _ => hcard x) (fun x _ => hchord x) (fun x hx => htri x (hbox hx))

end HNGeom
