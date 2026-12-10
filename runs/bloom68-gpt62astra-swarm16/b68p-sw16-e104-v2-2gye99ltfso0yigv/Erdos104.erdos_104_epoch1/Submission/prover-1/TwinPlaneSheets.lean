import Mathlib

/-! # Plane partition: TwinPlaneSheets -/
noncomputable section
open Set Topology
open scoped Topology
namespace Erdos104.TwinPlane
variable {X : Type*} [TopologicalSpace X] {p : X → ℝ}
structure Sheet (p : X → ℝ) (U : Set X) : Prop where
  isOpen : IsOpen U
  preconnected : IsPreconnected U
  injOn : U.InjOn p
private theorem Sheet.inverse_continuous [Nonempty X] {U : Set X} (h : Sheet p U)
    (hp : IsLocalHomeomorph p) : ContinuousOn (Function.invFunOn p U) (p '' U) := by
  let e := OpenPartialHomeomorph.ofContinuousOpen (h.injOn.toPartialEquiv)
    hp.continuous.continuousOn hp.isOpenMap h.isOpen
  exact e.continuousOn_invFun
theorem Sheet.union [T2Space X] {U V : Set X} (h : Sheet p U) (h' : Sheet p V)
    (hp : IsLocalHomeomorph p) {x : X} (hx : x ∈ U) (hx' : x ∈ V) : Sheet p (U ∪ V) := by
  let : Nonempty X := ⟨x⟩
  let s := p '' U ∩ p '' V
  have hc : IsPreconnected s :=
    ((h.preconnected.image p hp.continuous.continuousOn).ordConnected.inter
      (h'.preconnected.image p hp.continuous.continuousOn).ordConnected).isPreconnected
  have he : s.EqOn (Function.invFunOn p U) (Function.invFunOn p V) := by
    apply (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hp.isLocallyInjective hc
      ((h.inverse_continuous hp).mono inter_subset_left) ((h'.inverse_continuous hp).mono inter_subset_right)
      (fun y hy => (Function.invFunOn_eq hy.1).trans (Function.invFunOn_eq hy.2).symm)
      (show p x ∈ s from ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx'⟩)
    exact (h.injOn.leftInvOn_invFunOn hx).trans (h'.injOn.leftInvOn_invFunOn hx').symm
  have cross {y z : X} (hy : y ∈ U) (hz : z ∈ V) (heq : p y = p z) : y = z := by
    have hyz : p y ∈ s := ⟨mem_image_of_mem _ hy, heq ▸ mem_image_of_mem p hz⟩
    calc y = Function.invFunOn p U (p y) := (h.injOn.leftInvOn_invFunOn hy).symm
         _ = Function.invFunOn p V (p y) := he hyz
         _ = z := heq ▸ h'.injOn.leftInvOn_invFunOn hz
  refine ⟨h.isOpen.union h'.isOpen, h.preconnected.union x hx hx' h'.preconnected, ?_⟩
  intro y hy z hz heq
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact h.injOn hy hz heq
  · exact cross hy hz heq
  · exact (cross hz hy heq.symm).symm
  · exact h'.injOn hy hz heq
private theorem exists_sheet (hp : IsLocalHomeomorph p) (x : X) : ∃ U, Sheet p U ∧ x ∈ U := by
  obtain ⟨e,hx,he⟩ := hp x
  obtain ⟨lo,hi,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (e.open_target.mem_nhds (e.map_source hx))
  let S := e.symm '' Ioo lo hi
  have hsource : S ⊆ e.source := image_subset_iff.mpr (e.mapsTo_symm.mono_left hsub)
  refine ⟨S, ⟨e.symm.isOpen_image_of_subset_source isOpen_Ioo hsub,
      isPreconnected_Ioo.image _ (e.continuousOn_invFun.mono hsub), he ▸ e.injOn.mono hsource⟩, ?_⟩
  exact ⟨e x, ht, e.left_inv hx⟩
theorem sheet_component [T2Space X] (hp : IsLocalHomeomorph p) (x : X) :
    Sheet p (connectedComponent x) := by
  let U := ⋃₀ {V : Set X | Sheet p V ∧ x ∈ V}
  have hop : IsOpen U := isOpen_sUnion fun _ hV => hV.1.isOpen
  have hx : x ∈ U := by
    obtain ⟨V,hV,hxV⟩ := exists_sheet hp x
    exact mem_sUnion.mpr ⟨V, ⟨hV,hxV⟩, hxV⟩
  have hcop : IsOpen Uᶜ := by
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨V,hV,hyV⟩ := exists_sheet hp y
    refine ⟨V, ?_, hV.isOpen, hyV⟩
    intro z hz hzu
    obtain ⟨W,⟨hW,hxW⟩,hzW⟩ := mem_sUnion.mp hzu
    exact hy (mem_sUnion.mpr ⟨W ∪ V, ⟨hW.union hV hp hzW hz, Or.inl hxW⟩, Or.inr hyV⟩)
  have hcl : IsClopen U := ⟨isOpen_compl_iff.mp hcop,hop⟩
  have hpc : IsPreconnected U := isPreconnected_sUnion x _ (fun _ h => h.2) (fun _ h => h.1.preconnected)
  have eq : connectedComponent x = U := (hcl.connectedComponent_subset hx).antisymm
    (hpc.subset_connectedComponent hx)
  rw [eq]
  refine ⟨hop, hpc, ?_⟩
  intro y hy z hz heq
  obtain ⟨V,⟨hV,hxV⟩,hyV⟩ := mem_sUnion.mp hy
  obtain ⟨W,⟨hW,hxW⟩,hzW⟩ := mem_sUnion.mp hz
  exact (hV.union hW hp hxV hxW).injOn (Or.inl hyV) (Or.inr hzW) heq
end Erdos104.TwinPlane
