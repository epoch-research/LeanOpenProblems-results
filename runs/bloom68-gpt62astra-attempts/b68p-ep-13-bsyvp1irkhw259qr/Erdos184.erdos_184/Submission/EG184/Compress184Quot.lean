import Submission.EG184.Compress184Fork
import Submission.EG184.Compress184Ring

/-! Quotient edge inventory, simple rings from exact pieces, and the physical
incoming/outgoing ports for each visit. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Compress184
open CycleJobs184
variable {W V : Type*} [Fintype V] [Fintype W]

private theorem whole_cycle (K : SimpleGraph W) (hc : K.Connected) (hr : K.IsRegularOfDegree 2) :
    ∃ (v : W) (p : K.Walk v v), p.IsCycle ∧ p.toSubgraph = ⊤ := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  have hd (w : W) : (K.neighborSet w).ncard = 2 := by
    simpa only [←card_neighborSet_eq_degree,Set.fintypeCard_eq_ncard] using hr w
  have cy : K.IsCycles := fun {w} _ ↦ hd w
  obtain ⟨p,hp,hv⟩ := cy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (v:=v) (c:=K.connectedComponentMk v) rfl (Set.nonempty_of_ncard_ne_zero (by rw [hd];decide))
  have all (w : W) : w ∈ p.toSubgraph.verts := by
    rw [hv,ConnectedComponent.mem_supp_iff];exact ConnectedComponent.sound (hc w v)
  refine ⟨v,p,hp,Subgraph.ext (Set.eq_univ_of_forall all) ?_⟩
  funext a b;exact propext (hp.adj_toSubgraph_iff_of_isCycles cy (all a) b)

omit [Fintype W] in
private theorem walk_ports {Q : SimpleGraph W} {v : W} (p : Q.Walk v v) (hp : p.IsCycle) :
    ∃ A : Ports W, 3 ≤ A.k ∧ p.edgeSet = Set.range A.pair := by
  have h3 := hp.three_le_length
  let : NeZero p.length := ⟨by omega⟩
  let a (i : Fin p.length) := p.getVert i.val
  have step (i : Fin p.length) : a (i+1) = p.getVert (i.val+1) := by
    change p.getVert (i+1).val = _
    rw [show (i+1).val = (i.val+1)%p.length from congrArg Fin.val (Fin.add_ofNat i 1)]
    by_cases hi : i.val+1 < p.length
    · rw [Nat.mod_eq_of_lt hi]
    · rw [show i.val+1=p.length by omega,Nat.mod_self,Walk.getVert_zero,Walk.getVert_length]
  let A : Ports W := ⟨p.length,by omega,⟨a,fun i j eq ↦ Fin.ext (hp.getVert_injOn' (by change i.val ≤ _;omega) (by change j.val ≤ _;omega) eq)⟩⟩
  have edge (i : Fin p.length) : A.pair i = s(p.getVert i.val,p.getVert (i.val+1)) := congrArg (s(a i,·)) (step i)
  refine ⟨A,h3,?_⟩
  ext e; induction e using Sym2.ind with | h x y =>
  rw [Walk.mem_edgeSet,p.mk_mem_edges_iff_exists]
  exact ⟨fun ⟨i,hi,h⟩ ↦ ⟨⟨i,hi⟩,(edge ⟨i,hi⟩).trans h⟩,fun ⟨i,h⟩ ↦ ⟨i,i.isLt,(edge i).symm.trans h⟩⟩

private theorem piece_cases {Q : SimpleGraph W} {S : Q.Subgraph} (h : IsPiece S) :
    (∃ A : Ports W, 3 ≤ A.k ∧ S.edgeSet = Set.range A.pair) ∨ ∃ e, S.edgeSet = {e} := by
  rcases h with ⟨hc,hr⟩ | h
  · obtain ⟨v,p,hp,all⟩ := whole_cycle S.coe hc hr
    obtain ⟨A,h3,hedge⟩ := walk_ports (p.map S.hom) (hp.map (f:=S.hom) Subtype.val_injective)
    refine .inl ⟨A,h3,?_⟩
    rw [Walk.edgeSet_map,←Walk.edgeSet_toSubgraph,all,Subgraph.edgeSet_top] at hedge
    exact S.image_coe_edgeSet_coe.symm.trans hedge
  · exact .inr (Set.ncard_eq_one.mp ((card_piece_edges S).symm.trans h))

variable {G : SimpleGraph V} {H T : Finset V} {g : ℕ}

noncomputable def quotient (f : H → Fin g) (T : Finset V) (K : Finset (Sym2 V)) : SimpleGraph (WType H T g) :=
  fromEdgeSet (Sym2.map (label H T f) '' (K : Set (Sym2 V)))

/-- No ordinary edge projects to a loop: at least one of its ends is exterior. -/
theorem project_edges (f : H → Fin g) {K : Finset (Sym2 V)} (sub : K ⊆ (G \ block G H).edgeFinset) :
    (quotient f T K).edgeSet = Sym2.map (label H T f) '' (K : Set (Sym2 V)) := by
  rw [quotient,edgeSet_fromEdgeSet];apply sdiff_eq_left.mpr;apply Set.disjoint_left.mpr
  rintro e ⟨t,ht,rfl⟩ he
  obtain ⟨x,w,hw,rfl⟩ := orient_out (sub ht)
  have eq := Sym2.mk_isDiag_iff.mp he
  have h : x=w := (label_exterior ⟨w,Finset.mem_compl.mpr hw⟩).mp (eq.trans ((label_exterior _).mpr rfl))
  have a : (G \ block G H).Adj x w := mem_edgeFinset.mp (sub ht)
  exact G.loopless.irrefl w (h ▸ a.1)

private theorem rep_oriented (f : H → Fin g) {K : Finset (Sym2 V)} {x y : WType H T g}
    (h : (quotient f T K).Adj x y) : ∃ a b : V, s(a,b) ∈ K ∧ label H T f a=x ∧ label H T f b=y := by
  obtain ⟨e,he,eq⟩ := ((fromEdgeSet_adj _).mp h).1
  induction e using Sym2.ind with | h a b =>
  rcases Sym2.eq_iff.mp eq with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact ⟨a,b,he,hx,hy⟩
  · exact ⟨b,a,Sym2.eq_swap ▸ he,hy,hx⟩

/-- On the original exterior labels the representative graph is *exactly*
the induced exterior graph, since every removed fork edge meets the core. -/
theorem quotient_exterior (f : H → Fin g) (U : Finset (Fork V)) {K : Finset (Sym2 V)}
    (good : ∀ t ∈ U, t.Good H T f) (cov : U.biUnion Fork.edges ∪ K = (G \ block G H).edgeFinset) :
    (quotient f T K).comap Sum.inl = G.induce (↑(Hᶜ : Finset V) : Set V) := by
  classical
  have sub : K ⊆ (G \ block G H).edgeFinset := cov ▸ Finset.subset_union_right
  ext a b; constructor
  · intro he; obtain ⟨x,y,hk,hx,hy⟩ := rep_oriented f (he : (quotient f T K).Adj (.inl a) (.inl b))
    obtain rfl := (label_exterior a).mp hx;obtain rfl := (label_exterior b).mp hy
    exact (mem_edgeFinset.mp (sub hk) : (G \ block G H).Adj a b).1
  · intro he; have ha := Finset.mem_compl.mp a.prop; have hb := Finset.mem_compl.mp b.prop
    have h : s(a.val,b.val) ∈ (G \ block G H).edgeFinset := mem_edgeFinset.mpr (show (G \ block G H).Adj a b from ⟨he,fun adj ↦ ha (block_adj.mp adj).2.1⟩)
    have outside {x : V} (hx : x ∈ H) (hit : x ∈ s(a.val,b.val)) : False := (Sym2.mem_iff.mp hit).elim (fun eq ↦ ha (eq ▸ hx)) (fun eq ↦ hb (eq ▸ hx))
    have hk : s(a.val,b.val) ∈ K := by
      rcases Finset.mem_union.mp (cov.symm ▸ h) with h|h
      · obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp h
        obtain ⟨c,hx,hy⟩ := (good t ht).same
        rcases (show s(a.val,b.val) = s(t.x,t.w) ∨ s(a.val,b.val) = s(t.w,t.y) by simpa [Fork.edges,Fork.tile,Pure184.Tile.edges] using h) with e|e
        · exact (outside (mem_cell_core (label_virtual.mp hx).1) (e ▸ Sym2.mem_mk_left t.x t.w)).elim
        · exact (outside (mem_cell_core (label_virtual.mp hy).1) (e ▸ Sym2.mem_mk_right t.w t.y)).elim
      · exact h
    change s(Sum.inl a,Sum.inl b) ∈ (quotient f T K).edgeSet
    rw [project_edges f sub];exact ⟨_,hk,congrArg₂ (fun x y ↦ s(x,y)) ((label_exterior a).mpr rfl) ((label_exterior b).mpr rfl)⟩

theorem quotient_edges_le (f : H → Fin g) {K : Finset (Sym2 V)} (sub : K ⊆ (G \ block G H).edgeFinset) :
    (quotient f T K).edgeFinset.card ≤ (G.induce (↑(Hᶜ : Finset V) : Set V)).edgeFinset.card +
      (T.card+g)*(Hᶜ.card+(T.card+g)) := by
  classical
  let Q := quotient f T K
  let F := G.induce (↑(Hᶜ : Finset V) : Set V)
  let L : Finset (Sym2 (WType H T g)) := F.edgeFinset.image (Sym2.map Sum.inl)
  let A := (Finset.univ : Finset ((↥T ⊕ Fin g) × WType H T g)).image (fun z ↦ s(Sum.inr z.1,z.2))
  have extra (t : ↥T ⊕ Fin g) (w : WType H T g) : s(Sum.inr t,w) ∈ A := Finset.mem_image.mpr ⟨(t,w),Finset.mem_univ _,rfl⟩
  have incl : Q.edgeFinset ⊆ L ∪ A := by
    intro e he; induction e using Sym2.ind with | h x y =>
    cases x with
    | inr t => exact Finset.mem_union_right _ (extra t y)
    | inl a => cases y with
      | inr t => exact Finset.mem_union_right _ (Sym2.eq_swap ▸ extra t (.inl a))
      | inl b =>
        obtain ⟨x,y,hE,hx,hy⟩ := rep_oriented f (mem_edgeFinset.mp he : Q.Adj _ _)
        obtain rfl := (label_exterior a).mp hx
        obtain rfl := (label_exterior b).mp hy
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(a,b),mem_edgeFinset.mpr (show F.Adj a b from (mem_edgeFinset.mp (sub hE) : (G \ block G H).Adj _ _).1),rfl⟩)
  have ca : A.card ≤ (T.card+g)*(Hᶜ.card+(T.card+g)) := Finset.card_image_le.trans_eq (by simp only [WType,Fintype.card_coe,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Finset.card_univ])
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le ca))

private theorem singleton_task (f : H → Fin g) {e : Sym2 V} (h : e ∈ (G \ block G H).edgeFinset) :
    ∃ P : Task G, P.E = {e} ∧ P.Fits H T f (2*g) g := by
  classical
  induction e using Sym2.ind with | h x y =>
  have ha := (mem_edgeFinset.mp h : (G \ block G H).Adj x y).1
  let P : Task G := {
    E := {s(x,y)}, k := 0, gaps := ∅, x := fun i ↦ i.val.elim0, y := fun i ↦ i.val.elim0
    xi := fun i ↦ i.val.elim0, yi := fun i ↦ i.val.elim0, xy := fun i ↦ i.val.elim0, pins := ∅
    pinned := fun i ↦ i.val.elim0, incident := fun i ↦ i.val.elim0
    build := fun p _ _ _ ↦ ⟨G.subgraphOfAdj ha,.inr (by simp [card_piece_edges]),by simp⟩ }
  exact ⟨P,rfl,by exact ⟨Finset.singleton_subset_iff.mpr h,fun i ↦ i.val.elim0,by simp [P],by simp [P]⟩⟩

set_option maxHeartbeats 800000 in
theorem quotient_jobs (f : H → Fin g) (T : Finset V) {K : Finset (Sym2 V)}
    (sub : K ⊆ (G \ block G H).edgeFinset) (inj : Set.InjOn (Sym2.map (label H T f)) K) :
    let Q := quotient f T K
    ∃ P : Fin (cost Q) → Task G, (∀ j, (P j).Fits H T f (2*g) g) ∧
      (Pairwise fun i j ↦ Disjoint (P i).E (P j).E) ∧ Finset.univ.biUnion (fun j ↦ (P j).E) = K := by
  classical
  let Q := quotient f T K
  let π := label H T f
  let E (S : Q.Subgraph) := K.filter (fun e ↦ Sym2.map π e ∈ S.edgeSet)
  obtain ⟨D,hd,hcard⟩ := exists_exact_cost Q
  have work (S : D) : ∃ A : Task G, A.E = E S ∧ A.Fits H T f (2*g) g := by
    have sub' := (Finset.filter_subset _ K : E S ⊆ K).trans sub
    rcases piece_cases (hd.1 S S.prop) with ⟨A,h3,hA⟩|⟨e,he⟩
    · have per (i : Fin A.k) : ∃ a b : V, s(a,b) ∈ K ∧ π a = A.port i ∧ π b = A.port (i+1) :=
        rep_oriented f (S.val.edgeSet_subset (hA.symm ▸ (Set.mem_range_self i : A.pair i ∈ Set.range A.pair)))
      choose x y hedge hx hy using per
      let u (i : Fin A.k) := y (i-1)
      have arrive (i) : π (u i) = A.port i := by simpa only [u,sub_add_cancel] using hy (i-1)
      have phys (i) : Sym2.map π s(x i,y i) = A.pair i := congrArg₂ (fun a b ↦ s(a,b)) (hx i) (hy i)
      apply ring_task f A h3 u x arrive hx (E S) sub'
      intro e;constructor
      · intro h;obtain ⟨hK,hS⟩ := Finset.mem_filter.mp h
        obtain ⟨i,hi⟩ := hA ▸ hS
        refine ⟨i,?_⟩;simp only [u,add_sub_cancel_right];exact inj (hedge i) hK ((phys i).trans hi)
      · rintro ⟨i,rfl⟩; simp only [u,add_sub_cancel_right];exact Finset.mem_filter.mpr ⟨hedge i,hA.symm ▸ ⟨i,(phys i).symm⟩⟩
    · have heQ := S.val.edgeSet_subset (he.symm ▸ Set.mem_singleton e)
      obtain ⟨t,ht,eq⟩ : e ∈ Sym2.map π '' (K : Set (Sym2 V)) := project_edges f sub ▸ heQ
      have all : E S = {t} := by
        ext w; simp only [E,Finset.mem_filter,he,Set.mem_singleton_iff,Finset.mem_singleton]
        exact ⟨fun h ↦ inj h.1 ht (h.2.trans eq.symm),fun h ↦ h ▸ ⟨ht,eq⟩⟩
      obtain ⟨A,hE,hA⟩ := singleton_task (T:=T) f (sub ht);exact ⟨A,hE.trans all.symm,hA⟩
  choose A hA fit using work
  let i := (D.equivFin.trans (finCongr hcard)).symm
  refine ⟨fun j ↦ A (i j),fun j ↦ fit (i j),?_,?_⟩
  · intro a b ne;rw [hA,hA];apply Finset.disjoint_left.mpr;intro e ha hb
    exact Set.disjoint_left.mp (hd.2.1 (i a).prop (i b).prop (fun eq ↦ ne (i.injective (Subtype.ext eq))))
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · ext e;constructor
    · intro he;obtain ⟨j,_,he⟩ := Finset.mem_biUnion.mp he;rw [hA] at he; exact (Finset.mem_filter.mp he).1
    · intro he; have h : Sym2.map π e ∈ Q.edgeSet := (project_edges f sub).symm ▸ ⟨e,he,rfl⟩
      obtain ⟨S,hS,hm⟩ := Set.mem_iUnion₂.mp (hd.2.2.symm ▸ h)
      let j := i.symm ⟨S,hS⟩;have eq : (i j).val = S := by simp [j]
      apply Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩;rw [hA];exact Finset.mem_filter.mpr ⟨he,eq ▸ hm⟩

end EG184Work.Compress184
