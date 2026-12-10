import Submission.DemandPaths
import Submission.DemandShort
import Submission.DemandPair

/-! Path demands for the two data graphs: the graph internal to hosts, and a graph of small degree. -/

open SimpleGraph Finset
namespace Erdos184.Highmin
open scoped Classical
variable {V ι : Type*} [Fintype V] {G I F : SimpleGraph V}

theorem PathFamily.card_le {b : ℕ} (P : PathFamily G b) : P.paths.card ≤ b * Fintype.card V := by
  classical
  apply card_le_mul_card_image_of_maps_to (f := Stroke.s) (t := (univ : Finset V))
    (fun _ _ => mem_univ _) b
  intro v _
  refine le_trans (card_le_card ?_) (P.endLoad v)
  intro p hp
  obtain ⟨hp, h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,h ▸ p.s_mem_ends⟩

private lemma constant_on_path (c : V → ι) (hc : ∀ {u v}, I.Adj u v → c u = c v)
    {u v} (p : I.Walk u v) : c u = c v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hc h).trans ih

/-- A vertex of a request always belongs to at least one of its edges. -/
theorem Req.exists_edge_of_mem_verts {r : Req G} {v : V} (hv : v ∈ r.verts) :
    ∃ e ∈ r.edges, v ∈ e := by
  have aux (p : Stroke G) (h : v ∈ p.vert) : ∃ e ∈ p.edges, v ∈ e := by
    simpa [Stroke.edges] using Walk.mem_support_iff_exists_mem_edges_of_not_nil
      (Walk.not_nil_of_ne p.ne) |>.1 (List.mem_toFinset.mp h)
  cases r with
  | single p => exact aux p hv
  | double p q =>
    rcases mem_union.mp hv with h|h
    · obtain ⟨e,he,hm⟩ := aux p h
      exact ⟨e,mem_union_left _ he,hm⟩
    · obtain ⟨e,he,hm⟩ := aux q h
      exact ⟨e,mem_union_right _ he,hm⟩

theorem Req.ends_subset_verts (r : Req G) : r.ends ⊆ r.verts := by
  cases r with
  | single p => exact p.ends_subset
  | double p q => exact union_subset_union p.ends_subset q.ends_subset

/-- The integral data pieces before routing. All the edges left outside the requests can be
paid for as singletons. A two-path request comes with *vertex-disjoint* data paths. -/
structure DataRequests (G : SimpleGraph V) (E : Finset (Sym2 V)) (c : V → ι) where
  T : Finset (Req G)
  O : Finset (Sym2 V)
  ok : ∀ r ∈ T, r.ok c
  disj : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → Disjoint r.edges s.edges
  orphan_disj : Disjoint O (T.biUnion Req.edges)
  cover : O ∪ T.biUnion Req.edges = E
  endLoad : ∀ v, (T.filter (fun r => v ∈ r.ends)).card ≤ 32
  card_le : T.card ≤ 32 * Fintype.card V
  orphan_le : O.card ≤ Fintype.card V

section Bounds
private theorem orphan_cost {k n r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k^3) (hn : k^1000 ≤ n) :
    r ^ 2 * (2 * k ^ 170 + 2 + 1) ^ 2 * k ^ 160 ≤ n := by
  have hk0 : 0 < k := by omega
  have b : 2 * k^170 + 2+1 ≤ 5 * k^170 := by
    have := Nat.pow_pos hk0 (n:=170); omega
  have c : 25 ≤ k^5 := (by decide : 25≤2^5).trans (Nat.pow_le_pow_left hk 5)
  calc
    _ ≤ (k^3)^2 * (5*k^170)^2 * k^160 := by gcongr
    _ = 25 * k^506 := by ring
    _ ≤ k^5 * k^506 := by gcongr
    _ = k^511 := by rw [← pow_add]
    _ ≤ k^1000 := Nat.pow_le_pow_right hk0 (by decide)
    _ ≤ n := hn
end Bounds

/-- Uniform request packing for the intra-host and minor graphs. No structural information about
`G` is used here besides their inclusion, the common label condition, and the rare degree bound. -/
theorem prepare_demands (hIG : I ≤ G) (hFG : F ≤ G) (hdis : Disjoint I F)
    (c : V → ι) (H : Finset ι) (hhost : ∀ v, c v ∈ H)
    (hI : ∀ {u v}, I.Adj u v → c u = c v)
    {k : ℕ} (hk : 2 ≤ k) (hn : k^1000 ≤ Fintype.card V) (hH : H.card ≤ k^3)
    (hF : ∀ v, F.degree v ≤ k^160) :
    Nonempty (DataRequests G (I.edgeFinset ∪ F.edgeFinset) c) := by
  classical
  have hn0 : 0 < k := by omega
  obtain ⟨iFam⟩ := path_family I
  obtain ⟨fFam⟩ := path_family F
  obtain ⟨q, hlen⟩ := short_family (L := k^170) (Nat.pow_pos hn0)
    (Nat.pow_le_pow_right hn0 (show 160≤170 by decide)) hF fFam
  let P := q.paths.image (fun p => p.lift hFG)
  have hPc : P.biUnion Stroke.edges = F.edgeFinset := by
    simp only [P, image_biUnion, Stroke.lift_edges, q.cover]
  obtain ⟨K⟩ := pair_requests (d:=k^160) (b:=8+2) P c H (by
    rintro _ hp
    obtain ⟨p, hmem, rfl⟩ := Finset.mem_image.mp (show _ ∈ q.paths.image (fun p => p.lift hFG) from hp)
    simpa [Stroke.lift] using hlen p hmem) (by
    intro p hp r hr hne
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp (show _ ∈ q.paths.image (fun p => p.lift hFG) from hp)
    obtain ⟨r, hr', rfl⟩ := Finset.mem_image.mp (show _ ∈ q.paths.image (fun p => p.lift hFG) from hr)
    simpa only [Stroke.lift_edges] using q.disj p hp' r hr' (fun he => hne (congrArg (fun p => p.lift hFG) he)))
    (fun p _ => ⟨hhost p.s,hhost p.t⟩) (by
      intro v
      simp only [P,filter_image,Stroke.lift_vert]
      exact card_image_le.trans ((card_paths_containing_le_degree q v).trans (hF v))) (by
      intro v
      simp only [P,filter_image,Stroke.lift_ends]
      exact card_image_le.trans (q.endLoad v))
  let si (p : Stroke I) := Req.single (p.lift hIG)
  let S := iFam.paths.image si
  have hsCover : S.biUnion Req.edges = I.edgeFinset := by
    simp only [S,si,image_biUnion,Req.edges,Stroke.lift_edges,iFam.cover]
  have hCover : K.O ∪ K.T.biUnion Req.edges = F.edgeFinset := K.cover.trans hPc
  have hFsub : K.T.biUnion Req.edges ⊆ F.edgeFinset := hCover ▸ subset_union_right
  have hOsub : K.O ⊆ F.edgeFinset := hCover ▸ subset_union_left
  have hFirst : ∀ {r}, r ∈ S → Req.edges r ⊆ I.edgeFinset := by
    intro r hr; rw [←hsCover]; exact subset_biUnion_of_mem _ hr
  have hSecond : ∀ {r}, r ∈ K.T → Req.edges r ⊆ F.edgeFinset :=
    fun {_} hr => (subset_biUnion_of_mem _ hr).trans hFsub
  have hij := disjoint_edgeFinset.mpr hdis
  refine ⟨{ T := S ∪ K.T
            O := K.O
            ok := ?_
            disj := ?_
            orphan_disj := ?_
            cover := ?_
            endLoad := ?_
            card_le := ?_
            orphan_le := K.orphan_le.trans (orphan_cost hk hH hn) }⟩
  · intro r hr
    rcases mem_union.mp hr with h | h
    · obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact constant_on_path c hI p.walk
    · exact K.ok _ h
  · intro r hr s hs hne
    rcases mem_union.mp hr with hr | hr <;> rcases mem_union.mp hs with hs | hs
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
      change Disjoint (p.lift hIG).edges (q.lift hIG).edges
      simpa only [Stroke.lift_edges] using iFam.disj _ hp _ hq (fun he => hne (he ▸ rfl))
    · exact hij.mono (hFirst hr) (hSecond hs)
    · exact hij.symm.mono (hSecond hr) (hFirst hs)
    · exact K.disj _ hr _ hs hne
  · rw [union_biUnion,hsCover,disjoint_union_right]
    exact ⟨hij.symm.mono_left hOsub,K.orphan_disj⟩
  · rw [union_biUnion,hsCover,←hCover]; ac_rfl
  · intro v
    rw [filter_union]
    have hi : (S.filter (fun r => v ∈ Req.ends r)).card ≤ 8 := by
      rw [show S = iFam.paths.image si from rfl, Finset.filter_image]
      exact card_image_le.trans (iFam.endLoad v)
    exact (card_union_le ..).trans ((Nat.add_le_add hi (K.endLoad v)).trans (by decide))
  · have hi := (card_image_le (f:=si) (s:=iFam.paths)).trans iFam.card_le
    have hf := K.card_le.trans ((card_image_le (f:=fun p => p.lift hFG) (s:=q.paths)).trans q.card_le)
    exact (card_union_le ..).trans ((Nat.add_le_add hi hf).trans (by omega))

end Erdos184.Highmin
