import Submission.PortalDemand
import Submission.PortalTrace

/-! # Lifting a compressed exact cycle decomposition through internal portal routes -/
namespace Erdos184.Portal
open SimpleGraph

variable {V R I : Type*} {G : SimpleGraph V} {H : SimpleGraph R}

namespace Realization
variable (f : Realization H G)

/-- Replace each vertex of the piece by its path inside the contracted fibre. -/
lemma liftPacket (p : Packet H)
    (w : ∀ i : Fin p.n, G.Walk (f.tip (p.left i)) (f.tip (p.right i)))
    (hp : ∀ i, (w i).IsPath) (hs : ∀ i x, x ∈ (w i).support → f.proj x = p.pt i) :
    ∃ T : Trace G, ∀ e, e ∈ T.edgeSet ↔
      (∃ d : H.Dart, d.edge ∈ p.edgeSet ∧ e = f.edge d) ∨ ∃ i, e ∈ (w i).edgeSet := by
  cases p with
  | single d =>
    refine ⟨.single ⟨(f.tip d, f.tip d.symm), f.adj d⟩,fun e ↦ ?_⟩
    constructor
    · intro he; exact Or.inl ⟨d,rfl,he⟩
    · rintro (⟨t,ht,rfl⟩ | ⟨i,_⟩)
      · exact f.edge_eq_of_original ht
      · exact i.elim0
  | loop r =>
    let seg (i : Fin r.n) : Segment G := ⟨_,_,w i⟩
    have hadj : ∀ i, (seg i).Follows (seg (finRotate r.n i)) := by
      intro i
      change G.Adj (f.tip (r.right i)) (f.tip (r.left (finRotate r.n i)))
      rw [r.left_rotate]; exact f.adj _
    have hd : Pairwise fun i j ↦ (seg i).supp.Disjoint (seg j).supp := by
      intro i j hij; rw [List.disjoint_left]; intro x h1 h2
      exact hij (r.inj ((hs i x h1).symm.trans (hs j x h2)))
    obtain ⟨c,hc⟩ := Segment.closeFin r.long seg hadj hp hd
    use .loop c
    intro e
    change e ∈ c.edges ↔ _
    have hlink (j) : (seg j).link (seg (finRotate _ j)) = f.edge (r.right j) := by
      change s(_, f.tip (r.left (finRotate _ j))) = _
      rw [r.left_rotate]; rfl
    rw [hc]; simp_rw [hlink]
    constructor
    · rintro (⟨i,hi⟩ | ⟨i,rfl⟩)
      · exact Or.inr ⟨i,hi⟩
      · exact Or.inl ⟨_,r.right_mem i,rfl⟩
    · rintro (⟨d,⟨i,hi⟩,rfl⟩ | ⟨i,hi⟩)
      · exact Or.inr ⟨i,f.edge_eq_of_original hi.symm⟩
      · exact Or.inl ⟨i,hi⟩

variable (P : I → Packet H)
abbrev Q := Packet.Demand P f.hub
abbrev src (q : f.Q P) := f.tip ((P q.val.1).left q.val.2)
abbrev dst (q : f.Q P) := f.tip ((P q.val.1).right q.val.2)

variable (w : ∀ q : f.Q P, G.Walk (f.src P q) (f.dst P q))

open scoped Classical in
/-- No routing demand away from the portal: there the two link attachments coincide. -/
noncomputable def routed (i : I) (j : Fin (P i).n) :
    G.Walk (f.tip ((P i).left j)) (f.tip ((P i).right j)) :=
  if h : (P i).pt j = f.hub then w ⟨⟨i,j⟩,h⟩
  else Walk.nil.copy rfl (f.rigid _ _ (by simp) (by simpa using h))

lemma routed_path (hp : ∀ q, (w q).IsPath) (i : I) (j : Fin (P i).n) :
    (f.routed P w i j).IsPath := by
  classical
  unfold routed
  split
  · exact hp _
  · simp

lemma routed_supp (hs : ∀ q x, x ∈ (w q).support → f.proj x = f.hub)
    (i : I) (j : Fin (P i).n) {x : V} (h : x ∈ (f.routed P w i j).support) :
    f.proj x = (P i).pt j := by
  classical
  unfold routed at h
  split at h
  next hh => exact (hs _ x h).trans hh.symm
  next hh =>
    simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at h
    subst x; simp [f.proj_tip]

lemma routed_edges (i : I) (e : Sym2 V) :
    (∃ j, e ∈ (f.routed P w i j).edgeSet) ↔ ∃ q : f.Q P, q.val.1 = i ∧ e ∈ (w q).edgeSet := by
  classical
  constructor
  · rintro ⟨j,hj⟩
    unfold routed at hj
    split at hj
    next h => exact ⟨⟨⟨i,j⟩,h⟩,rfl,hj⟩
    next h => simpa using hj
  · rintro ⟨⟨⟨k,j⟩,hk⟩,rfl,h⟩
    exact ⟨j,by simpa [routed, hk] using h⟩

/-- Internal edges project to loops, unlike the real links. -/
lemma not_internal (hs : ∀ q x, x ∈ (w q).support → f.proj x = f.hub) (q : f.Q P)
    (d : H.Dart) : f.edge d ∉ (w q).edgeSet := by
  intro h
  have hl := hs q _ <| (w q).fst_mem_support_of_mem_edges h
  have hr := hs q _ <| (w q).snd_mem_support_of_mem_edges h
  exact d.fst_ne_snd (by simpa only [f.proj_tip, Dart.symm_toProd, Prod.fst_swap] using hl.trans hr.symm)

/-- Every routed decomposition lifts to one with the same index family, meeting exactly the
links and the internal edges used by the paths. -/
lemma liftFamily (dis : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet)
    (cov : (⋃ i, (P i).edgeSet) = H.edgeSet) (hp : ∀ q, (w q).IsPath)
    (hs : ∀ q x, x ∈ (w q).support → f.proj x = f.hub)
    (hw : Pairwise fun q r ↦ Disjoint (w q).edgeSet (w r).edgeSet) :
    ∃ T : I → Trace G, (Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet) ∧
      (⋃ i, (T i).edgeSet) = f.linkSet ∪ ⋃ q, (w q).edgeSet := by
  choose T hT using fun i ↦ f.liftPacket (P i) (f.routed P w i)
    (f.routed_path P w hp i) (fun j _ hx ↦ f.routed_supp P w hs i j hx)
  simp_rw [routed_edges] at hT
  use T
  constructor
  · intro i j hij; rw [Set.disjoint_left]; intro e hei hej
    rcases (hT i e).1 hei with ⟨d,hd,rfl⟩ | ⟨q,hq,heq⟩
    · rcases (hT j _).1 hej with ⟨d',hd',h⟩ | ⟨q,_,hq⟩
      · have eq := congrArg (Sym2.map f.proj) h
        simp only [f.project_edge] at eq
        exact Set.disjoint_left.mp (dis hij) hd (eq ▸ hd')
      · exact f.not_internal P w hs q d hq
    · rcases (hT j _).1 hej with ⟨d,_,rfl⟩ | ⟨r,hr,her⟩
      · exact f.not_internal P w hs q d heq
      · exact Set.disjoint_left.mp (hw (fun hqr ↦ hij (hq ▸ hr ▸ congrArg (fun q : f.Q P ↦ q.val.1) hqr))) heq her
  · ext e; simp only [Set.mem_iUnion, Set.mem_union, linkSet, Set.mem_range, hT]
    constructor
    · rintro ⟨i,⟨d,_,rfl⟩ | ⟨q,_,hq⟩⟩
      · exact Or.inl ⟨d,rfl⟩
      · exact Or.inr ⟨q,hq⟩
    · rintro (⟨d,rfl⟩ | ⟨q,hq⟩)
      · have h := d.edge_mem
        rw [←cov,Set.mem_iUnion] at h
        obtain ⟨i,hi⟩ := h; exact ⟨i,Or.inl ⟨d,hi,rfl⟩⟩
      · exact ⟨_,Or.inr ⟨q,rfl,hq⟩⟩

end Realization
end Erdos184.Portal
