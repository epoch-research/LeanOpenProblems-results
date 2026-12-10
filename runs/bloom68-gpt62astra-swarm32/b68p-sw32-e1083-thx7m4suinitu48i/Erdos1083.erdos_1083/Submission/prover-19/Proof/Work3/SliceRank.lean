import FormalConjecturesUtil

/-! # Interior rank of a projectively normalized linear fiber

Only the real span of a fiber is required. In particular no basis, equations, or defining
field of the fiber subspace are needed to price normalized labels after projecting to arbitrary
endpoint coordinates. -/

noncomputable section
namespace Erdos1083.SliceRank
open Set
open scoped Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {J : Type*} [Fintype J]

/-- A nonempty open image of a grade-one slice takes *strictly fewer* coordinates than
its containing vector rank. No injectivity of the map, or properties of the other points
in the subspace, are required. -/
theorem card_lt_rank (U : Submodule ℝ V) (p : V →ₗ[ℝ] (J → ℝ)) (g : V →ₗ[ℝ] ℝ)
    {S : Set V} (hu : ∀ v ∈ S, v ∈ U) (hg : ∀ v ∈ S, g v = 1)
    (h : (interior (p '' S)).Nonempty) : Fintype.card J < Module.finrank ℝ U := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,hv,rfl⟩ := interior_subset hw
  let D := U ⊓ g.ker
  have hlt : D < U := by
    refine lt_of_le_of_ne inf_le_left (fun he => ?_)
    have hvD : v ∈ D := he.symm ▸ hu v hv
    have hzero : g v = 0 := hvD.2
    linarith [hg v hv]
  let T := {z : J → ℝ | p v + z ∈ interior (p '' S)}
  have ho : IsOpen T := isOpen_interior.preimage (continuous_const.add continuous_id)
  have hT : (0 : J → ℝ) ∈ T := by simpa [T] using hw
  have hsub : T ⊆ D.map p := by
    intro z hz
    obtain ⟨u,hu',he⟩ := interior_subset (show p v + z ∈ interior (p '' S) from hz)
    refine ⟨u-v, ⟨U.sub_mem (hu u hu') (hu v hv),?_⟩, ?_⟩
    · change g (u - v) = 0
      rw [map_sub,hg u hu',hg v hv,sub_self]
    · rw [map_sub,he]; abel
  have htop : D.map p = ⊤ := Submodule.eq_top_of_nonempty_interior' _
    ⟨0,interior_mono hsub (ho.interior_eq.symm ▸ hT)⟩
  have hr := Submodule.finrank_map_le p D
  rw [htop, finrank_top, Module.finrank_pi] at hr
  exact hr.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)

/-- Convenient empty-interior version when endpoint coordinates themselves are a linear
readout of the source. -/
theorem projected_empty {ι : Type*} (U : Submodule ℝ V) (p : V →ₗ[ℝ] (ι → ℝ))
    (g : V →ₗ[ℝ] ℝ) {S : Set V} (hu : ∀ v ∈ S, v ∈ U) (hg : ∀ v ∈ S, g v = 1)
    (f : J → ι) (hj : Module.finrank ℝ U ≤ Fintype.card J) :
    interior ((fun v : V => p v ∘ f) '' S) = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro hi
  let p' : V →ₗ[ℝ] (J → ℝ) := LinearMap.pi (fun j => (LinearMap.proj (f j)).comp p)
  exact (not_lt_of_ge hj) (card_lt_rank U p' g hu hg hi)

end Erdos1083.SliceRank
