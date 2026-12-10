import Submission.HN.ResearchDense4.RepairAnchors

/-! A uniform independent region for each name. For a solid site `x` with anchor
`p`, keep the ball about `p` of radius `2 * dist x p` clear of the old unit shadow.
This certificate compares different anchors, not just sites in the same patch. -/
namespace HN4.Chart
open Set Filter Metric
open scoped Topology
noncomputable section
variable (C : Chart)

private def shadow (i : Label) : Set Plane := {x | ∃ z ∈ C.F i, dist x z = 1}
private def hull (i : Label) : Set Plane := {x | ∀ y, dist x y = 1 → y ∈ shadow C i}
private def solidSites (i : Label) : Set Plane :=
  {x | ∃ p ∈ C.F i, closedBall p (2 * dist x p) ⊆ (shadow C i)ᶜ}

private theorem closed_shadow (i : Label) : IsClosed (shadow C i) := by
  let f (q : Plane × Circle) : Plane := q.1 + q.2
  have e : shadow C i = Prod.fst '' (f ⁻¹' C.F i) := by
    ext x; constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨v,rfl⟩ := rim_witness ((dist_comm ..).trans h)
      exact ⟨(x,v),hz,rfl⟩
    · rintro ⟨⟨x,v⟩,hv,rfl⟩
      exact ⟨x+(v:ℂ),hv,by simp [dist_comm x,Circle.norm_coe]⟩
  rw [e]
  have hf : Continuous f := by unfold f; fun_prop
  exact isClosedMap_fst_of_compactSpace _ (isClosed_closure.preimage hf)

private theorem hull_no_shadow {i : Label} {x : Plane} (hx : x ∈ interior (hull C i)) :
    x ∉ shadow C i := by
  rintro ⟨z,hz,h⟩
  apply C.not_mem_support_of_eventual_unit_neighbor (p := z) ?_ hz
  have ht : Tendsto (fun v : Plane => x + (v-z)) (𝓝 z) (𝓝 x) := by
    have hc : Continuous (fun v : Plane => x+(v-z)) := by fun_prop
    simpa using hc.continuousAt.tendsto (x := z)
  filter_upwards [ht (mem_interior_iff_mem_nhds.mp hx)] with v hv
  apply hv v
  simpa only [Complex.dist_eq,show x+(v-z)-v=x-z by abel] using h

private theorem solid_no_shadow {i : Label} {x : Plane} (hx : x ∈ solidSites C i) :
    x ∉ shadow C i := by
  obtain ⟨p,_,hp⟩ := hx
  exact hp (mem_closedBall.mpr (by linarith [dist_nonneg (x := x) (y := p)]))

private theorem solid_clash {i : Label} {x y p q : Plane} (hp : p ∈ C.F i)
    (hq : closedBall q (2 * dist y q) ⊆ (shadow C i)ᶜ) (h : dist x p ≤ dist y q)
    (he : dist x y = 1) : False := by
  let z := y + (p-x)
  have hzy : dist z y = dist x p := by
    rw [dist_comm x p]; simp only [z,Complex.dist_eq,show y+(p-x)-y=p-x by abel]
  have hzp : dist z p = 1 := by
    rw [dist_comm] at he
    simpa only [z,Complex.dist_eq,show y+(p-x)-p=y-x by abel] using he
  exact hq (mem_closedBall.mpr (by linarith [dist_triangle z y q])) ⟨p,hp,hzp⟩

/-- All safe fills and enveloped leaves, across both arbitrarily close and distant
anchors, can use one globally unit-independent region for each name. -/
def surgeryGuard : PaintGuard C where
  sites i := interior (hull C i) ∪ solidSites C i
  old i x hx := Or.inl (interior_maximal (fun w (hw : w ∈ C.U i) y h =>
      ⟨w,subset_closure hw,(dist_comm ..).trans h⟩ : C.U i ⊆ hull C i) (C.opened i) hx)
  proper {i x y} hx hy he := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hull_no_shadow C hy (interior_subset hx y he)
    · exact solid_no_shadow C hy (interior_subset hx y he)
    · exact solid_no_shadow C hx (interior_subset hy x ((dist_comm ..).trans he))
    · obtain ⟨p,hp,hs⟩ := hx; obtain ⟨q,hq,ht⟩ := hy
      rcases le_total (dist x p) (dist y q) with h | h
      · exact solid_clash C hp ht h he
      · exact solid_clash C hq hs h ((dist_comm ..).trans he)
  solid {p i} hi safe := by
    have hs : p ∉ shadow C i := fun ⟨z,hz,hd⟩ => safe z (mem_sphere.mpr ((dist_comm ..).trans hd)) hz
    obtain ⟨e,he,hclear⟩ := nhds_basis_closedBall.mem_iff.mp ((closed_shadow C i).isOpen_compl.mem_nhds hs)
    filter_upwards [ball_mem_nhds p (half_pos he)] with x hx
    have h2 : 2 * dist x p ≤ e := by linarith [mem_ball.mp hx]
    have hw : x ∈ solidSites C i := ⟨p,C.mem_L.mp hi,(closedBall_subset_closedBall h2).trans hclear⟩
    exact ⟨Or.inr hw,fun z hz hF => solid_no_shadow C hw ⟨z,hF,(dist_comm ..).trans hz⟩⟩
  leaf {p a d} dom := by
    filter_upwards [eventually_eventually_nhds.mpr dom] with x hx
    intro hu; apply Or.inl (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [hx,(C.opened a).mem_nhds hu] with w hw hwa
    exact hw hwa

end
end HN4.Chart
