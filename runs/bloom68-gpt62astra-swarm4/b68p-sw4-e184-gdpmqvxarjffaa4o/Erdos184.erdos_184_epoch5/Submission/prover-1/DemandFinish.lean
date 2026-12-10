import Submission.DemandPrepare
import Submission.DemandCycle

/-! The edge partition supplied by packing short data paths and closing the requests in a reserved
set. A paid family contains all data edges and may also use reserved edges. -/
open SimpleGraph Finset
namespace Erdos184.Highmin
open scoped Classical
variable {V ι : Type*} [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)} {c : V → ι}

structure PaidFamily (G : SimpleGraph V) (E : Finset (Sym2 V)) (U : Finset V) where
  parts : Finset (Finset (Sym2 V))
  good : ∀ t ∈ parts, (∃ e ∈ G.edgeFinset, t = {e}) ∨
    ∃ (v : V) (z : G.Walk v v), z.IsCycle ∧ t = z.edges.toFinset
  disj : ∀ s ∈ parts, ∀ t ∈ parts, s ≠ t → Disjoint s t
  cover : E ⊆ parts.biUnion id
  extra : ∀ e ∈ parts.biUnion id, e ∈ E ∨ ∃ z ∈ U, z ∈ e
  cost : parts.card ≤ 33 * Fintype.card V

namespace DataRequests
variable (D : DataRequests G E c)

theorem data_sub {r} (hr : r ∈ D.T) : Req.edges r ⊆ E := by
  rw [←D.cover]
  exact (subset_biUnion_of_mem _ hr).trans subset_union_right

theorem orphan_sub : D.O ⊆ E := fun z hz => D.cover ▸ mem_union_left _ hz

theorem avoid_verts {r} (hr : r ∈ D.T) {U : Finset V}
    (hu : ∀ z ∈ E, ∀ x ∈ U, x ∉ z) : Disjoint r.verts U := by
  refine Finset.disjoint_left.mpr (fun {x} hx hu' => ?_)
  obtain ⟨e,he,hxe⟩ := Req.exists_edge_of_mem_verts hx
  exact hu e (D.data_sub hr he) x hu' hxe

private lemma first_ne {r : Req G} (h : r.ok c) : r.a ≠ r.b := by
  cases r with
  | single p => exact p.ne
  | double p q => change p.s ≠ q.s; exact fun he => Finset.disjoint_left.mp h.2.2 p.s_mem_vert (he ▸ q.s_mem_vert)

private lemma two_steps {U : Finset V} {x y : V} (h : G.Walk x y)
    (hxy : x ≠ y) (hx : x ∉ U) (hy : y ∉ U)
    (htouch : ∀ e ∈ h.edges, ∃ z ∈ U, z ∈ e) : 1 < h.length := by
  by_contra! hs
  have ha := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p:=h) hxy)
  have hxy' : G.Adj x y := Walk.adj_of_length_eq_one (p:=h) (by omega)
  have eqp : h = hxy'.toWalk := Walk.eq_of_length_le_one hs (by simp)
  obtain ⟨z,hU,hm⟩ := htouch s(x,y) (by simp [eqp])
  rcases Sym2.mem_iff.mp hm with h|h
  · exact hx (h ▸ hU)
  · exact hy (h ▸ hU)

/-- Assemble the orphan singletons and all routed cycles. `P i` joins the first pair of endpoints;
`Q i` joins the second, which are equal for single requests. -/
theorem assemble {U : Finset V} (hEG : E ⊆ G.edgeFinset)
    (hU : ∀ z ∈ E, ∀ x ∈ U, x ∉ z)
    (P : ∀ i : D.T, G.Walk i.1.a i.1.b) (Q : ∀ i : D.T, G.Walk i.1.e i.1.f)
    (hP : ∀ i, (P i).IsPath) (hQ : ∀ i, (Q i).IsPath)
    (hPs : ∀ i x, x ∈ (P i).support → x = i.1.a ∨ x = i.1.b ∨ x ∈ U)
    (hQs : ∀ i x, x ∈ (Q i).support → x = i.1.e ∨ x = i.1.f ∨ x ∈ U)
    (hPQ : ∀ i, ∀ x ∈ U, x ∈ (P i).support → x ∈ (Q i).support → False)
    (hPt : ∀ i, ∀ e ∈ (P i).edges, ∃ z ∈ U, z ∈ e)
    (hQt : ∀ i, ∀ e ∈ (Q i).edges, ∃ z ∈ U, z ∈ e)
    (hd : ∀ i j, i ≠ j → Disjoint ((P i).edges.toFinset ∪ (Q i).edges.toFinset)
      ((P j).edges.toFinset ∪ (Q j).edges.toFinset)) : Nonempty (PaidFamily G E U) := by
  classical
  let route (i : D.T) := (P i).edges.toFinset ∪ (Q i).edges.toFinset
  let t (i : D.T) := i.1.edges ∪ route i
  have hr : ∀ i : D.T, ∀ z ∈ route i, ∃ x ∈ U, x ∈ z := by
    intro i z hz
    exact (mem_union.mp hz).elim (fun h => hPt i _ (List.mem_toFinset.mp h))
      (fun h => hQt i _ (List.mem_toFinset.mp h))
  have hER : ∀ i, Disjoint E (route i) := by
    refine fun i => Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,hxz⟩ := hr i z hz'
    exact hU z hz x hx hxz
  have hgood (i : D.T) : ∃ (v : V) (z : G.Walk v v), z.IsCycle ∧ t i = z.edges.toFinset := by
    have havoid := D.avoid_verts i.property hU
    have hev : ∀ x ∈ i.1.ends, x ∉ U := fun x hx => Finset.disjoint_left.mp havoid (i.1.ends_subset_verts hx)
    have hlen := two_steps (P i) (first_ne (D.ok _ i.property)) (hev _ (by simp [i.1.ends_eq]))
      (hev _ (by simp [i.1.ends_eq])) (hPt i)
    obtain ⟨v,z,hz,hze⟩ := Req.graft (D.ok _ i.property) havoid _ _ (hP i) (hQ i) (hPs i) (hQs i) (hPQ i) hlen
    exact ⟨v,z,hz,by rw [hze]; simp only [t,route,union_assoc]⟩
  have htd (i j : D.T) (hne : i ≠ j) : Disjoint (t i) (t j) := by
    apply Finset.disjoint_union_left.mpr
    refine ⟨Finset.disjoint_union_right.mpr ⟨D.disj _ i.property _ j.property (fun h => hne (Subtype.ext h)),
      (hER j).mono_left (D.data_sub i.property)⟩, Finset.disjoint_union_right.mpr ⟨?_,hd i j hne⟩⟩
    exact ((hER i).mono_left (D.data_sub j.property)).symm
  have hto (i : D.T) : Disjoint D.O (t i) := Finset.disjoint_union_right.mpr
    ⟨D.orphan_disj.mono_right (subset_biUnion_of_mem _ i.property), (hER i).mono_left D.orphan_sub⟩
  let T := univ.image t
  let O := D.O.image (fun e => ({e} : Finset (Sym2 V)))
  refine ⟨{ parts := O ∪ T
            good := ?_
            disj := ?_
            cover := ?_
            extra := ?_
            cost := ?_ }⟩
  · intro a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact Or.inl ⟨e,hEG (D.orphan_sub he),rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact Or.inr (hgood i)
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · obtain ⟨e,_,rfl⟩ := mem_image.mp ha; obtain ⟨f,_,rfl⟩ := mem_image.mp hb
      simpa using show e ≠ f from fun h => hab (congrArg (fun x => ({x} : Finset (Sym2 V))) h)
    · obtain ⟨e,he,rfl⟩ := mem_image.mp ha; obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact (hto j).mono_left (singleton_subset_iff.mpr he)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha; obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      exact ((hto i).mono_left (singleton_subset_iff.mpr he)).symm
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha; obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact htd i j (fun h => hab (congrArg t h))
  · intro z hz
    rw [←D.cover] at hz
    rcases mem_union.mp hz with h | h
    · exact mem_biUnion.mpr ⟨{z},mem_union_left _ (mem_image_of_mem _ h),mem_singleton_self _⟩
    · obtain ⟨r,hr0,hz⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨t ⟨r,hr0⟩,mem_union_right _ (mem_image_of_mem _ (mem_univ _)),mem_union_left _ hz⟩
  · intro z hz
    obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
    rcases mem_union.mp ha with h | h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact Or.inl (mem_singleton.mp hz ▸ D.orphan_sub he)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (mem_union.mp hz).elim (fun h => Or.inl (D.data_sub i.property h)) (fun h => Or.inr (hr i z h))
  · have ho : O.card ≤ Fintype.card V := card_image_le.trans D.orphan_le
    have ht : T.card ≤ 32 * Fintype.card V := card_image_le.trans (by simpa using D.card_le)
    exact (card_union_le ..).trans ((Nat.add_le_add ho ht).trans (by omega))

end DataRequests
end Erdos184.Highmin
