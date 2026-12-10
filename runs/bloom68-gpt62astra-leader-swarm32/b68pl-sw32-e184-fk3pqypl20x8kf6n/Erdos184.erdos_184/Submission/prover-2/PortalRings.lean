import Submission.PortalSegments

/-! # Compressed cycle pieces and portal attachments -/

namespace Erdos184.Portal
open SimpleGraph

variable {V R : Type*} {G : SimpleGraph V} {H : SimpleGraph R}

/-- An enumeration of a simple cycle in its oriented cyclic order. -/
structure Ring (H : SimpleGraph R) where
  n : ℕ
  long : 3 ≤ n
  pt : Fin n → R
  inj : Function.Injective pt
  adj : ∀ i, H.Adj (pt i) (pt (finRotate n i))

namespace Ring

variable (r : Ring H)

/-- The link after (respectively before) a vertex, oriented away from it. -/
def right (i : Fin r.n) : H.Dart := ⟨(r.pt i, _),r.adj i⟩
def left (i : Fin r.n) : H.Dart := (r.right ((finRotate r.n).symm i)).symm

@[simp] lemma right_fst (i : Fin r.n) : (r.right i).fst = r.pt i := rfl
@[simp] lemma left_fst (i : Fin r.n) : (r.left i).fst = r.pt i := by
  change r.pt (finRotate _ ((finRotate _).symm i)) = _
  rw [Equiv.apply_symm_apply]
@[simp] lemma right_snd (i : Fin r.n) : (r.right i).snd = r.pt (finRotate r.n i) := rfl
@[simp] lemma left_snd (i : Fin r.n) : (r.left i).snd = r.pt ((finRotate r.n).symm i) := rfl
@[simp] lemma left_rotate (i : Fin r.n) : r.left (finRotate r.n i) = (r.right i).symm := by
  unfold left
  rw [Equiv.symm_apply_apply]
@[simp] lemma left_edge (i : Fin r.n) : (r.left i).edge = (r.right ((finRotate r.n).symm i)).edge :=
  Dart.edge_symm _

def edgeSet : Set (Sym2 R) := Set.range fun i ↦ (r.right i).edge

lemma right_mem (i : Fin r.n) : (r.right i).edge ∈ r.edgeSet := ⟨i,rfl⟩
lemma left_mem (i : Fin r.n) : (r.left i).edge ∈ r.edgeSet := ⟨_,(r.left_edge i).symm⟩

lemma rotate_twice_ne {n : ℕ} (h : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  cases n with
  | zero => omega
  | succ n =>
    intro he
    simp only [finRotate_apply, add_assoc] at he
    have hz : (1+1:Fin (n+1)) = 0 := add_left_cancel (he.trans (add_zero i).symm)
    apply_fun Fin.val at hz
    have : n+1 ≠ 1 := by omega
    simpa [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (show 2 < n+1 by omega), this] using hz

lemma left_ne_right (i : Fin r.n) : r.left i ≠ r.right i := by
  intro he
  have h := r.inj (congrArg (fun d : H.Dart ↦ d.snd) he :
    r.pt ((finRotate _).symm i) = r.pt ((finRotate _) i))
  have h' := congrArg (finRotate r.n) h
  exact rotate_twice_ne r.long i (by simpa only [Equiv.apply_symm_apply] using h'.symm)

/-- For a closed walk indexed modulo its length, rotation is the ordinary successor on vertices. -/
lemma getVert_rotate {u : R} (p : H.Walk u u) (i : Fin p.length) :
    p.getVert (finRotate p.length i) = p.getVert (i.val+1) := by
  suffices ∀ (n : ℕ) (hn : n = p.length) (j : Fin n),
      p.getVert (finRotate n j) = p.getVert (j.val+1) from this _ rfl i
  rintro (_|n) hn j
  · exact j.elim0
  obtain ⟨k, hk⟩ := j
  by_cases h : k < n
  · rw [finRotate_of_lt h]
  · have hk' : k = n := by omega
    subst k
    rw [finRotate_last']
    simp [hn]

def ofWalk {u : R} (p : H.Walk u u) (hp : p.IsCycle) : Ring H where
  n := p.length
  long := hp.three_le_length
  pt i := p.getVert i
  inj := by
    intro i j h
    exact Fin.ext (hp.getVert_injOn' (by change i.val ≤ _; omega) (by change j.val ≤ _; omega) h)
  adj i := by rw [getVert_rotate]; exact p.adj_getVert_succ i.isLt

lemma ofWalk_edgeSet {u : R} (p : H.Walk u u) (hp : p.IsCycle) :
    (ofWalk p hp).edgeSet = p.edgeSet := by
  ext e
  refine Sym2.inductionOn e ?_
  intro a b
  change (∃ i : Fin p.length, s(p.getVert i,p.getVert (finRotate _ i)) = s(a,b)) ↔ s(a,b) ∈ p.edges
  simp only [getVert_rotate, Walk.mk_mem_edges_iff_exists]
  exact ⟨fun ⟨i,hi⟩ ↦ ⟨i,i.isLt,hi⟩, fun ⟨i,hi,hit⟩ ↦ ⟨⟨i,hi⟩,hit⟩⟩

end Ring

/-- A reduced piece, represented either by an oriented single edge or by a cyclic enumeration. -/
inductive Packet (H : SimpleGraph R)
  | single (d : H.Dart) | loop (r : Ring H)

namespace Packet

def edgeSet : Packet H → Set (Sym2 R)
  | .single d => {d.edge}
  | .loop r => r.edgeSet

open scoped Classical in
lemma ofSubgraph_exists [Fintype R] (S : H.Subgraph)
    (hs : (S.coe.Connected ∧ S.coe.IsRegularOfDegree 2) ∨ S.coe.edgeFinset.card = 1) :
    ∃ p : Packet H, p.edgeSet = S.edgeSet := by
  classical
  rcases hs with ⟨hc,hr⟩ | he
  · obtain ⟨v⟩ := hc.nonempty
    have degree : ∀ z, (S.coe.neighborSet z).ncard = 2 := by
      intro z
      change Nat.card _ = 2
      rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
      exact hr z
    have cyc : S.coe.IsCycles := fun z _ ↦ degree z
    obtain ⟨p,hp,ha⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (v := v)
      (c := S.coe.connectedComponentMk v) rfl (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
    have hfull : p.edgeSet = S.coe.edgeSet := by
      ext e
      induction e using Sym2.ind with | h a b =>
      change s(a,b) ∈ p.edges ↔ S.coe.Adj a b
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      apply hp.adj_toSubgraph_iff_of_isCycles cyc
      rw [ha,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
      exact hc.preconnected _ _
    let w := p.map S.hom
    exact ⟨.loop (Ring.ofWalk w (hp.map (f := S.hom) Subtype.val_injective)), by
      change (Ring.ofWalk w _).edgeSet = _
      rw [Ring.ofWalk_edgeSet, Walk.edgeSet_map, hfull]
      exact S.image_coe_edgeSet_coe⟩
  · obtain ⟨e,he⟩ := Finset.card_eq_one.mp he
    have hs : S.coe.edgeSet = {e} := by
      simpa only [coe_edgeFinset, Finset.coe_singleton] using congrArg (fun t : Finset (Sym2 S.verts) ↦ (t : Set (Sym2 S.verts))) he
    induction e using Sym2.ind with | h a b =>
    have hab : S.coe.Adj a b := by
      change s(a,b) ∈ S.coe.edgeSet
      rw [hs]; simp
    refine ⟨.single ⟨(a.val,b.val), S.adj_sub hab⟩, ?_⟩
    rw [← S.image_coe_edgeSet_coe, hs]
    simp [edgeSet]

open scoped Classical in
/-- One packet for each member of a decomposition. -/
lemma family_of_decomposition [Fintype R] {D : Finset H.Subgraph}
    (hD : ∀ S ∈ D, (S.coe.Connected ∧ S.coe.IsRegularOfDegree 2) ∨ S.coe.edgeFinset.card = 1)
    (hd : IsDecomposition H D) :
    ∃ p : D → Packet H, (Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (⋃ i, (p i).edgeSet) = H.edgeSet := by
  classical
  choose p hp using fun i : D ↦ ofSubgraph_exists i.val (hD i.val i.property)
  use p
  constructor
  · intro i j hij
    rw [hp, hp]
    exact hd.1 i.property j.property (Subtype.val_injective.ne hij)
  · simpa only [hp, Set.iUnion_subtype] using hd.2

end Packet
end Erdos184.Portal
