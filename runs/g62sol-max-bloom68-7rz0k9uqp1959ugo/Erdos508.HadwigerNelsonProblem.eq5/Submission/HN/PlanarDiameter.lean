import Submission.HN.Core
import Submission.HN.PlanarCompact
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform diameter bounds near a closed support

We use compactness of the relation of lying in the same component of a compact set.
This avoids any reliance on a separate theorem about Hausdorff limits of continua.
-/

open Set Metric Topology

namespace HN.Planar

/-- The relation of lying in the same component of a compact Hausdorff set is compact. -/
theorem isCompact_componentPairs {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) : IsCompact {p : X × X | p.2 ∈ connectedComponentIn K p.1} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R : Set (K × K) := {p | ConnectedComponents.mk p.2 = ConnectedComponents.mk p.1}
  have hR : IsClosed R := isClosed_eq
    (ConnectedComponents.continuous_coe.comp continuous_snd)
    (ConnectedComponents.continuous_coe.comp continuous_fst)
  let f (p : K × K) : X × X := (p.1, p.2)
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  convert hR.isCompact.image hf using 1
  ext p
  constructor
  · intro hp
    have hx : p.1 ∈ K := connectedComponentIn_nonempty_iff.mp ⟨p.2, hp⟩
    have hy : p.2 ∈ K := connectedComponentIn_subset _ _ hp
    let q : K × K := (⟨p.1, hx⟩, ⟨p.2, hy⟩)
    refine ⟨q, ConnectedComponents.coe_eq_coe'.mpr ?_, rfl⟩
    change p.2 ∈ connectedComponentIn K p.1 at hp
    rw [connectedComponentIn_eq_image hx] at hp
    obtain ⟨y, hy, heq⟩ := hp
    exact (Subtype.ext heq : y = q.2) ▸ hy
  · rintro ⟨p, hp, rfl⟩
    change (p.2 : X) ∈ connectedComponentIn K (p.1 : X)
    rw [connectedComponentIn_eq_image p.1.2]
    exact ⟨p.2, ConnectedComponents.coe_eq_coe'.mp hp, rfl⟩

private abbrev Radius := {r : ℝ // 0 < r}

private instance : Nonempty Radius := ⟨⟨1, zero_lt_one⟩⟩

private theorem iInter_cthickening {X : Type*} [MetricSpace X] {F : Set X} (hF : IsClosed F) :
    (⋂ r : Radius, cthickening (r : ℝ) F) = F := by
  calc
    _ = closure F := by
      rw [closure_eq_iInter_cthickening]
      ext x
      simp only [mem_iInter]
      exact ⟨fun h r hr => h ⟨r, hr⟩, fun h r => h r.val r.2⟩
    _ = F := hF.closure_eq

/-- If an open set contains the portion of a closed support in a compact window, then it also
contains the portion of a small closed thickening in the window. -/
theorem exists_cthickening_inter_subset_of_isOpen {X : Type*} [MetricSpace X]
    {Q F U : Set X} (hQ : IsCompact Q) (hF : IsClosed F) (hU : IsOpen U) (h : Q ∩ F ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ Q ∩ cthickening ε F ⊆ U := by
  have hD : Directed (· ⊇ ·) (fun r : Radius => cthickening (r : ℝ) F) := by
    intro r s
    refine ⟨⟨min r.val s.val, lt_min r.2 s.2⟩, cthickening_mono (min_le_left _ _) _,
      cthickening_mono (min_le_right _ _) _⟩
  have hE : ((Q ∩ Uᶜ) ∩ ⋂ r : Radius, cthickening (r : ℝ) F) = ∅ := by
    rw [iInter_cthickening hF]
    exact eq_empty_iff_forall_notMem.mpr fun x hx => hx.1.2 (h ⟨hx.1.1, hx.2⟩)
  obtain ⟨r, hr⟩ := (hQ.inter_right hU.isClosed_compl).elim_directed_family_closed _
    (fun _ => isClosed_cthickening) hE hD
  refine ⟨r, r.2, fun x hx => ?_⟩
  by_contra hxU
  exact eq_empty_iff_forall_notMem.mp hr x ⟨⟨hx.1, hxU⟩, hx.2⟩

/-- A strict upper bound on distances realized in connected pieces of a closed support in a
compact window is stable under small closed thickenings of the support. -/
theorem exists_cthickening_preconnected_dist_lt {X : Type*} [MetricSpace X] {Q F : Set X}
    (hQ : IsCompact Q) (hF : IsClosed F) {D d : ℝ} (hDd : D < d)
    (hD : ∀ K ⊆ Q ∩ F, IsPreconnected K → ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K ⊆ Q ∩ cthickening ε F, IsPreconnected K →
      ∀ x ∈ K, ∀ y ∈ K, dist x y < d := by
  by_contra! hnone
  let Qr (r : Radius) := Q ∩ cthickening (r : ℝ) F
  let A (r : Radius) := {p : X × X | p.2 ∈ connectedComponentIn (Qr r) p.1} ∩
    {p : X × X | d ≤ dist p.1 p.2}
  have hcomp (r : Radius) : IsCompact (A r) :=
    (isCompact_componentPairs (hQ.inter_right isClosed_cthickening)).inter_right
      (isClosed_le continuous_const continuous_dist)
  have hdir : Directed (· ⊇ ·) A := by
    intro r s
    let t : Radius := ⟨min r.val s.val, lt_min r.2 s.2⟩
    have hmono {a b : Radius} (hab : a.val ≤ b.val) : A a ⊆ A b := fun p hp =>
      ⟨connectedComponentIn_mono p.1 (inter_subset_inter_right _ (cthickening_mono hab _)) hp.1, hp.2⟩
    exact ⟨t, hmono (min_le_left _ _), hmono (min_le_right _ _)⟩
  have hne (r : Radius) : (A r).Nonempty := by
    obtain ⟨K, hK, hc, x, hx, y, hy, hxy⟩ := hnone _ r.2
    exact ⟨(x, y), hc.subset_connectedComponentIn hx hK hy, hxy⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hdir hne hcomp (fun r => (hcomp r).isClosed)
  have hr (r : Radius) : y ∈ connectedComponentIn (Qr r) x := (mem_iInter.mp hxy r).1
  have hx (r : Radius) : x ∈ Qr r := connectedComponentIn_nonempty_iff.mp ⟨y, hr r⟩
  have hy (r : Radius) : y ∈ Qr r := connectedComponentIn_subset _ _ (hr r)
  let one : Radius := ⟨1, zero_lt_one⟩
  have hfar : d ≤ dist x y := (mem_iInter.mp hxy one).2
  have hx₀ : x ∈ Q ∩ F := ⟨(hx one).1, iInter_cthickening hF ▸ mem_iInter.mpr (fun r => (hx r).2)⟩
  have hy₀ : y ∈ Q ∩ F := ⟨(hy one).1, iInter_cthickening hF ▸ mem_iInter.mpr (fun r => (hy r).2)⟩
  have hnot : y ∉ connectedComponentIn (Q ∩ F) x := fun h =>
    (hDd.trans_le hfar).not_ge (hD _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
      x (mem_connectedComponentIn hx₀) y h)
  -- The limit endpoints therefore lie in different components of the unthickened support.
  obtain ⟨L, R, hL, hR, hLR, hsep, hLy, hRx⟩ :=
    exists_compact_partition (hQ.inter_right hF) (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
      (fun z hz => by
        have hz' : z = x := hz.2
        subst z
        exact disjoint_singleton_right.mpr hnot)
  obtain ⟨U, V, hU, hV, hLU, hRV, hUV⟩ := normal_separation hL.isClosed hR.isClosed hsep
  have hxU : x ∈ U := hLU ((show x ∈ L ∪ R by rwa [hLR]).resolve_right
    (fun h => disjoint_left.mp hRx h (mem_singleton x)))
  have hyV : y ∈ V := hRV ((show y ∈ L ∪ R by rwa [hLR]).resolve_left
    (fun h => disjoint_left.mp hLy h (mem_singleton y)))
  obtain ⟨ε, hε, hεs⟩ := exists_cthickening_inter_subset_of_isOpen hQ hF (hU.union hV)
    (by rw [← hLR]; exact union_subset_union hLU hRV)
  let r : Radius := ⟨ε, hε⟩
  have hc := isPreconnected_connectedComponentIn (F := Qr r) (x := x)
  obtain ⟨w, _, hwU, hwV⟩ := hc U V hU hV ((connectedComponentIn_subset _ _).trans hεs)
    ⟨x, mem_connectedComponentIn (hx r), hxU⟩ ⟨y, hr r, hyV⟩
  exact disjoint_left.mp hUV hwU hwV

/-- Uniform diameter control on connected subsets of open thickened supports. The bound is
strict, even when the connected subset is not closed. -/
theorem exists_thickening_preconnected_diam_lt {X : Type*} [MetricSpace X] {Q F : Set X}
    (hQ : IsCompact Q) (hF : IsClosed F) {D d : ℝ} (hd : 0 < d) (hDd : D < d)
    (hD : ∀ K ⊆ Q ∩ F, IsPreconnected K → ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K ⊆ Q ∩ thickening ε F, IsPreconnected K → Metric.diam K < d := by
  obtain ⟨c, hc, hcd⟩ := exists_between (max_lt hd hDd)
  obtain ⟨ε, hε, hεd⟩ := exists_cthickening_preconnected_dist_lt hQ hF ((le_max_right 0 D).trans_lt hc) hD
  refine ⟨ε, hε, fun K hK hconn => ?_⟩
  have hcdist := hεd K (hK.trans (inter_subset_inter_right _ (thickening_subset_cthickening _ _))) hconn
  exact (diam_le_of_forall_dist_le ((le_max_left 0 D).trans hc.le)
    (fun x hx y hy => (hcdist x hx y hy).le)).trans_lt hcd

end HN.Planar
