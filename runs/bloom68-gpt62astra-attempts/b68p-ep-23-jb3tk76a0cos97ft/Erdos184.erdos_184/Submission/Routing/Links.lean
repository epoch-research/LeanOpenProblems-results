import Submission.Routing.Pool

/-! Within-class links through a fresh common neighbor, and the edge/vertex
constraints used while concatenating them with transitions. -/

noncomputable section
open SimpleGraph Finset
namespace EG.Routing
variable {V : Type*} {G : SimpleGraph V}

/-- A walk using only the designated edges and vertices. Both conditions
survive concatenation and loop erasure. -/
structure Within (E : ES V) (B : Set V) {x y : V} (w : G.Walk x y) : Prop where
  edges : ∀ e ∈ w.edges, e ∈ E
  verts : ∀ z ∈ w.support, z ∈ B

variable {E : ES V} {B : Set V} {a b c : V}

lemma Within.append {p : G.Walk a b} {q : G.Walk b c} (hp : Within E B p) (hq : Within E B q) :
    Within E B (p.append q) := by
  constructor
  · intro e he; rw [Walk.edges_append, List.mem_append] at he
    exact he.elim (hp.edges e) (hq.edges e)
  · intro z hz
    exact ((Walk.mem_support_append_iff ..).mp hz).elim (hp.verts z) (hq.verts z)

open Classical in
lemma Within.bypass {p : G.Walk a b} (hp : Within E B p) : Within E B p.bypass :=
  ⟨fun e he => hp.edges e (p.edges_bypass_subset_edges he),
   fun z hz => hp.verts z (p.support_bypass_subset_support hz)⟩

variable [Fintype V] {A : Finset V} {m : ℕ} {T : Classes G A m}
namespace Pool
variable (P : Pool T)

open Classical in
private def blocked (F : ES V) (x : V) : Finset V := univ.filter fun z => s(x,z) ∈ F

private lemma blocked_card (F : ES V) (x : V) : (blocked F x).card ≤ load F x := by
  classical
  apply card_le_card_of_injOn (fun z => s(x,z))
  · intro z hz; exact mem_filter.mpr ⟨(mem_filter.mp hz).2, Sym2.mem_mk_left ..⟩
  · intro z _ z' _ h; exact Sym2.congr_right.mp h

private lemma palette_card : T.W.card ≤ T.r*513 := by
  classical
  calc T.W.card ≤ (range T.r).card*513 := card_biUnion_le_card_mul _ _ _
         fun i hi => (T.wit_card i (mem_range.mp hi)).le
       _ = _ := by rw [card_range]

private lemma midpoint (hm : 1024 ≤ m) {i : Fin T.r} {x y : V} (hx : Port T i x) (hy : Port T i y)
    (hne : x ≠ y) (F : ES V) (lx : load F x ≤ m^920000) (ly : load F y ≤ m^920000) :
    ∃ z ∈ P.S, z ∉ T.W ∧ G.Adj x z ∧ G.Adj y z ∧ s(x,z) ∉ F ∧ s(y,z) ∉ F := by
  classical
  have hmids := T.many x hx.1 y hy.1 hne (hx.2.trans hy.2.symm)
  have hbad : (T.W ∪ blocked F x ∪ blocked F y).card < m^950000 := calc
    _ ≤ (T.W.card + (blocked F x).card) + (blocked F y).card :=
      (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    _ ≤ (T.r*513 + m^920000) + m^920000 := Nat.add_le_add
      (Nat.add_le_add palette_card ((blocked_card F x).trans lx)) ((blocked_card F y).trans ly)
    _ < _ := link_budget hm T.rc
  obtain ⟨z,hz,hnot⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_le hmids)
  obtain ⟨hbin,hxz,hyz⟩ := (mem_filter.mp hz).2
  simp only [mem_union, blocked, mem_filter, mem_univ, true_and, not_or] at hnot
  exact ⟨z,P.incl_bin _ (T.lt_col x hx.1) _ hbin,hnot.1.1,hxz,hyz,hnot.1.2,hnot.2⟩

/-- If the bin vertex avoids the entire palette then the edge is unprotected,
even when the port is external. A palette port itself is internal. -/
private lemma link_zone {x z : V} (h : G.Adj x z) (hz : z ∈ P.S) (hW : z ∉ T.W) :
    s(x,z) ∈ Zone G P.S T.W := by
  classical
  refine mem_filter.mpr ⟨mem_edgeFinset.mpr h,⟨z,hz,Sym2.mem_mk_right ..⟩,?_⟩
  rintro ⟨v,hv,hve⟩ u hu
  have hxW : x ∈ T.W := by
    obtain rfl | rfl := Sym2.mem_iff.mp hve
    · exact hv
    · exact (hW hv).elim
  exact (Sym2.mem_iff.mp hu).elim (fun h => h ▸ P.wit_sub hxW) (fun h => h ▸ hz)

open Classical in
lemma link (hm : 1024 ≤ m) (F : ES V) (hB : (P.S : Set V) ⊆ B)
    {i : Fin T.r} {x y : V} (hx : Port T i x) (hy : Port T i y) (hxB : x ∈ B) (hyB : y ∈ B)
    (lx : load F x ≤ m^920000) (ly : load F y ≤ m^920000) :
    ∃ w : G.Walk x y, w.length ≤ 2 ∧ Within (Zone G P.S T.W \ F) B w := by
  by_cases hne : x = y
  · subst y; exact ⟨.nil, by simp, ⟨by simp, by simpa using hxB⟩⟩
  obtain ⟨z,hz,hW,hxz,hyz,hxF,hyF⟩ := P.midpoint hm hx hy hne F lx ly
  have hex := mem_sdiff.mpr ⟨P.link_zone hxz hz hW,hxF⟩
  have hey := mem_sdiff.mpr ⟨P.link_zone hyz hz hW,hyF⟩
  refine ⟨.cons hxz (.cons hyz.symm .nil), by simp, ⟨?_,?_⟩⟩
  · simpa [Sym2.eq_swap (a := z) (b := y)] using And.intro hex hey
  · simpa using And.intro hxB (And.intro (hB hz) hyB)

open Classical in
lemma within_hop (F : ES V) (hB : (P.S : Set V) ⊆ B) {t : Hop V} (h : t.Legal G T.D)
    (hs : t.verts ⊆ P.S) (hd : Disjoint t.edges F) : Within (Zone G P.S T.W \ F) B (t.walk h) := by
  have verts (z) (hz : z ∈ (t.walk h).support) : z ∈ P.S :=
    hs (t.walk_verts h ▸ List.mem_toFinset.mpr hz)
  refine ⟨?_, fun z hz => hB (verts z hz)⟩
  intro e he
  have inside (v) (hv : v ∈ e) := verts v (Walk.mem_support_of_mem_edges he hv)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_edgeFinset.mpr ((t.walk h).edges_subset_edgeSet he),
      ⟨_,inside _ e.out_fst_mem,e.out_fst_mem⟩,fun _ => inside⟩,?_⟩
  exact disjoint_left.mp hd (t.walk_edges h ▸ List.mem_toFinset.mpr he)

end Pool
end EG.Routing
