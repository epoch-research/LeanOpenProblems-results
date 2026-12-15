import Submission.Erdos548ClosedNeighborhood
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
Further work on the closed-neighborhood criterion.  This file is independent
of the supplied specification and does not prove unrestricted Erdős--Sós.
-/

open SimpleGraph SimpleGraph.Walk Erdos548ClosedNeighborhood
open scoped Classical

namespace Erdos548ClosedAllTrees

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- In a graph with an edge, if every pair of closed neighborhoods has union
of size at least `t`, there is a path on at least `t` vertices. -/
theorem long_path_of_closed_unions
    (G : SimpleGraph W) [DecidableRel G.Adj] (t : ℕ)
    (high : W) (hhigh : 0 < G.degree high)
    (hunion : ∀ a b, a ≠ b → t ≤ (closedNeighbors G a ∪ closedNeighbors G b).card) :
    ∃ (a b : W) (p : G.Walk a b), p.IsPath ∧ t ≤ p.length + 1 := by
  classical
  haveI : Nonempty W := ⟨high⟩
  obtain ⟨a,b,p,hp,hmax⟩ := exists_isPath_forall_isPath_length_le_length G
  obtain ⟨z,hz⟩ := (G.degree_pos_iff_exists_adj high).mp hhigh
  have hlen : 0 < p.length := by
    have hh := hmax high z hz.toWalk hz.isPath_toWalk
    have hh' : 1 ≤ p.length := by simpa using hh
    omega
  have hab : a ≠ b := hp.nil_iff_eq.not.mp (not_nil_iff_lt_length.mpr hlen)
  have hclosed_a : ∀ x, G.Adj a x → x ∈ p.support := by
    intro x hx
    by_contra hnot
    have hh := hmax x b (p.cons hx.symm) (hp.cons hnot)
    simp only [length_cons] at hh
    omega
  have hclosed_b : ∀ x, G.Adj b x → x ∈ p.support := by
    intro x hx
    by_contra hnot
    have hh := hmax a x (p.concat hx) (hp.concat hnot hx)
    simp only [length_concat] at hh
    omega
  have hsub : closedNeighbors G a ∪ closedNeighbors G b ⊆ p.support.toFinset := by
    intro x hx
    have hx' : x = a ∨ G.Adj a x ∨ x = b ∨ G.Adj b x := by
      simp only [Finset.mem_union, closedNeighbors, Finset.mem_insert,
        G.mem_neighborFinset] at hx
      tauto
    have hxmem : x ∈ p.support := by
      rcases hx' with rfl | ha | rfl | hb
      · exact p.start_mem_support
      · exact hclosed_a x ha
      · exact p.end_mem_support
      · exact hclosed_b x hb
    simpa using hxmem
  have hh := (hunion a b hab).trans (Finset.card_le_card hsub)
  rw [List.toFinset_card_of_nodup hp.support_nodup, length_support] at hh
  exact ⟨a,b,p,hp,hh⟩

/-- A long path supplies the path graph of any smaller positive order. -/
theorem pathGraph_contained_of_long_path
    (G : SimpleGraph W) [DecidableRel G.Adj] (t : ℕ) (ht : 1 ≤ t)
    (a b : W) (p : G.Walk a b) (hp : p.IsPath) (hsize : t ≤ p.length + 1) :
    (pathGraph t).IsContained G := by
  classical
  have hle : t-1 ≤ p.length := by omega
  have hlength : (p.take (t-1)).length + 1 = t := by
    rw [take_length, Nat.min_eq_left hle]
    omega
  have hcopy := (hp.take (t-1)).isContained_pathGraph
  rw [hlength] at hcopy
  exact hcopy

/-- A finite nontrivial tree with no leaves other than two specified ones
has maximum degree at most two.  The proof uses the handshaking identity. -/
theorem tree_two_leaves_max_degree_two
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (a b : V) (hab : a ≠ b) (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hleaves : ∀ v, T.degree v = 1 → v = a ∨ v = b) :
    ∀ v, T.degree v ≤ 2 := by
  classical
  haveI : Nontrivial V := ⟨⟨a,b,hab⟩⟩
  let f : V → ℕ := fun x => T.degree x + (if x = a then 1 else 0) + (if x = b then 1 else 0)
  have hpoint : ∀ x ∈ (Finset.univ : Finset V), 2 ≤ f x := by
    intro x hx
    by_cases hxa : x = a
    · subst x
      simp [f,ha,hab]
    · by_cases hxb : x = b
      · subst x
        simp [f,hb,hab,hxa]
      · have hpos := hT.connected.preconnected.degree_pos_of_nontrivial x
        have hnot : T.degree x ≠ 1 := by
          intro he
          rcases hleaves x he with hh | hh
          · exact hxa hh
          · exact hxb hh
        simp only [f, hxa, hxb, if_false, add_zero]
        omega
  have hsum : (∑ x : V, f x) = 2 * Fintype.card V := by
    have hE := hT.card_edgeFinset
    simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, T.sum_degrees_eq_twice_card_edges]
    omega
  have hsum2 : (∑ _x : V, (2 : ℕ)) = ∑ x : V, f x := by
    simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum]
    simp [Nat.mul_comm]
  have heach := (Finset.sum_eq_sum_iff_of_le hpoint).mp hsum2
  intro x
  have hh := heach x (Finset.mem_univ x)
  dsimp [f] at hh
  omega

/-- A connected finite graph of maximum degree two has a spanning path.
The conclusion gives an actual Mathlib walk, not just a cardinal bound. -/
theorem connected_max_degree_two_has_spanning_path
    (T : SimpleGraph V) [DecidableRel T.Adj] (hconn : T.Connected)
    (hdeg : ∀ v, T.degree v ≤ 2) :
    ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧ ∀ x, x ∈ p.support := by
  classical
  haveI : Nonempty V := hconn.nonempty
  obtain ⟨a,b,p,hp,hmax⟩ := exists_isPath_forall_isPath_length_le_length T
  have hclosed_a : ∀ x, T.Adj a x → x ∈ p.support := by
    intro x hx
    by_contra hnot
    have hh := hmax x b (p.cons hx.symm) (hp.cons hnot)
    simp only [length_cons] at hh
    omega
  have hclosed_b : ∀ x, T.Adj b x → x ∈ p.support := by
    intro x hx
    by_contra hnot
    have hh := hmax a x (p.concat hx) (hp.concat hnot hx)
    simp only [length_concat] at hh
    omega
  have hclosed : ∀ v, v ∈ p.support → ∀ x, T.Adj v x → x ∈ p.support := by
    intro v hv x hvx
    obtain ⟨i,hi,hile⟩ := mem_support_iff_exists_getVert.mp hv
    by_cases h0 : i = 0
    · have hva : v = a := by simpa [h0] using hi.symm
      rw [hva] at hvx
      exact hclosed_a x hvx
    by_cases hend : i = p.length
    · have hvb : v = b := by simpa [hend] using hi.symm
      rw [hvb] at hvx
      exact hclosed_b x hvx
    have hipos : 0 < i := by omega
    have hilt : i < p.length := by omega
    have hprev : T.Adj v (p.getVert (i-1)) := by
      have hh := (p.adj_getVert_succ (i := i-1) (by omega)).symm
      have heq : i-1+1 = i := by omega
      rw [heq,hi] at hh
      exact hh
    have hnext : T.Adj v (p.getVert (i+1)) := by
      have hh := p.adj_getVert_succ (i := i) hilt
      rw [hi] at hh
      exact hh
    have hpn : p.getVert (i-1) ≠ p.getVert (i+1) := by
      intro he
      have hh := hp.getVert_injOn (show i-1 ∈ {j | j ≤ p.length} by simp; omega)
        (show i+1 ∈ {j | j ≤ p.length} by simp; omega) he
      omega
    by_contra hnot
    have hxp : x ≠ p.getVert (i-1) := by
      intro hh
      exact hnot (hh.symm ▸ p.getVert_mem_support (i-1))
    have hxn : x ≠ p.getVert (i+1) := by
      intro hh
      exact hnot (hh.symm ▸ p.getVert_mem_support (i+1))
    let S : Finset V := {x,p.getVert (i-1),p.getVert (i+1)}
    have hS : S.card = 3 := by simp [S,hxp,hxn,hpn]
    have hsub : S ⊆ T.neighborFinset v := by
      intro y hy
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact (T.mem_neighborFinset _ _).mpr hvx
      · exact (T.mem_neighborFinset _ _).mpr hprev
      · exact (T.mem_neighborFinset _ _).mpr hnext
    have hh := Finset.card_le_card hsub
    rw [hS,T.card_neighborFinset_eq_degree] at hh
    have hd := hdeg v
    omega
  have hwalk : ∀ (x y : V) (q : T.Walk x y), x ∈ p.support → y ∈ p.support := by
    intro x y q
    induction q with
    | nil => exact fun hx => hx
    | @cons x y z h q ih =>
      intro hx
      exact ih (hclosed x hx y h)
  have hspan : ∀ x, x ∈ p.support := by
    intro x
    obtain ⟨q⟩ := hconn.preconnected a x
    exact hwalk a x q p.start_mem_support
  exact ⟨a,b,p,hp,hspan⟩

/-- A finite tree of maximum degree at most two is contained in the
standard path graph of the same order. -/
theorem tree_max_degree_two_contained_pathGraph
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ v, T.degree v ≤ 2) : T.IsContained (pathGraph (Fintype.card V)) := by
  classical
  obtain ⟨a,b,p,hp,hspan⟩ := connected_max_degree_two_has_spanning_path T hT.connected hdeg
  have hs : p.toSubgraph.IsSpanning := by
    intro x
    exact p.mem_verts_toSubgraph.mpr (hspan x)
  have hpconn : p.toSubgraph.spanningCoe.Connected :=
    (p.toSubgraph.spanningCoeEquivCoeOfSpanning hs).connected_iff.mpr p.toSubgraph_connected.coe
  have hle : p.toSubgraph.spanningCoe ≤ T := p.toSubgraph.spanningCoe_le
  have heq : p.toSubgraph.spanningCoe = T :=
    le_antisymm hle ((isTree_iff_minimal_connected.mp hT).le_of_le hpconn hle)
  have hsupport : p.support.toFinset = (Finset.univ : Finset V) := by
    apply Finset.eq_univ_of_forall
    intro x
    simpa using hspan x
  have hlen : p.length + 1 = Fintype.card V := by
    calc
      p.length + 1 = p.support.toFinset.card := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, length_support]
      _ = Fintype.card V := by rw [hsupport, Finset.card_univ]
  let e := (p.toSubgraph.spanningCoeEquivCoeOfSpanning hs).trans hp.pathGraphIsoToSubgraph.symm
  have e' : T ≃g pathGraph (p.length+1) := by simpa only [heq] using e
  have hc : T.IsContained (pathGraph (p.length+1)) := ⟨e'.toCopy⟩
  rwa [hlen] at hc

/-- Adjacent vertices of degree one form an entire connected component;
hence they cannot occur in a connected graph on at least three vertices. -/
theorem adjacent_leaves_impossible
    (T : SimpleGraph V) [DecidableRel T.Adj] (hconn : T.Connected)
    (hcard : 3 ≤ Fintype.card V) (a b : V) (hab : T.Adj a b)
    (ha : T.degree a = 1) (hb : T.degree b = 1) : False := by
  classical
  have hauniq : ∀ y, T.Adj a y → y = b := by
    obtain ⟨q,hq,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
    intro y hy
    exact (hu y hy).trans (hu b hab).symm
  have hbuniq : ∀ y, T.Adj b y → y = a := by
    obtain ⟨q,hq,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hb
    intro y hy
    exact (hu y hy).trans (hu a hab.symm).symm
  have hstep : ∀ x, (x = a ∨ x = b) → ∀ y, T.Adj x y → y = a ∨ y = b := by
    intro x hx y hxy
    rcases hx with rfl | rfl
    · exact Or.inr (hauniq y hxy)
    · exact Or.inl (hbuniq y hxy)
  have hwalk : ∀ (x y : V) (q : T.Walk x y), (x = a ∨ x = b) → y = a ∨ y = b := by
    intro x y q
    induction q with
    | nil => exact fun hx => hx
    | @cons x y z h q ih =>
      intro hx
      exact ih (hstep x hx y h)
  have hall : ∀ y, y = a ∨ y = b := by
    intro y
    obtain ⟨q⟩ := hconn.preconnected a y
    exact hwalk a y q (Or.inl rfl)
  have hsub : (Finset.univ : Finset V) ⊆ {a,b} := by
    intro y hy
    simpa using hall y
  have hh := Finset.card_le_card hsub
  rw [Finset.card_univ,Finset.card_pair hab.ne] at hh
  omega

/-- Every tree of order at least three embeds when the host has minimum
degree `t−3`, a vertex of degree at least `t−1`, and every pair of distinct
closed neighborhoods has union of size at least `t`. -/
theorem all_trees_of_min_high_closed_unions
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (hT : T.IsTree)
    (ht : 3 ≤ Fintype.card V)
    (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card V - 1 ≤ G.degree high)
    (hunion : ∀ a b, a ≠ b → Fintype.card V ≤
      (closedNeighbors G a ∪ closedNeighbors G b).card) :
    T.IsContained G := by
  classical
  have horder : Fintype.card V ≤ Fintype.card W := by
    have hh := G.degree_lt_card_verts high
    omega
  by_cases hch : ∃ a b p, a ≠ b ∧ T.Adj a p ∧ T.Adj b p ∧
      T.degree a = 1 ∧ T.degree b = 1
  · obtain ⟨a,b,p,hab,hap,hbp,ha,hb⟩ := hch
    exact cherry_of_min_high T G hT a b p hab hap hbp ha hb hmin high hhigh
  let L : Finset V := Finset.univ.filter fun x => T.degree x = 1
  have hLdeg (x : ↥L) : T.degree x.val = 1 :=
    (Finset.mem_filter.mp x.property).2
  have hex (x : ↥L) : ∃ p, T.Adj x.val p ∧ ∀ y, T.Adj x.val y → y = p := by
    exact degree_eq_one_iff_existsUnique_adj.mp (hLdeg x)
  let parentBase : ↥L → V := fun x => Classical.choose (hex x)
  have hparent (x : ↥L) : T.Adj x.val (parentBase x) ∧
      ∀ y, T.Adj x.val y → y = parentBase x := Classical.choose_spec (hex x)
  have hout (x : ↥L) : parentBase x ∉ L := by
    intro hh
    have hd : T.degree (parentBase x) = 1 := by simpa [L] using hh
    exact adjacent_leaves_impossible T hT.connected ht x.val (parentBase x) (hparent x).1
      (hLdeg x) hd
  let parent : ↥L → {v : V // v ∉ L} := fun x => ⟨parentBase x,hout x⟩
  have hinj : Function.Injective parent := by
    intro x y he
    apply Subtype.ext
    by_contra hxy
    apply hch
    have he' : parentBase x = parentBase y := congrArg Subtype.val he
    refine ⟨x.val,y.val,parentBase x,hxy,(hparent x).1,?_,hLdeg x,hLdeg y⟩
    rw [he']
    exact (hparent y).1
  have hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val := by
    intro x
    exact hparent x
  by_cases hmany : 3 ≤ L.card
  · exact three_pendant_leaves_of_closed_union T G hT L hmany parent hinj hleaf
      horder hmin hunion
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab,ha,hb⟩ := hT.exists_ne_and_degree_eq_one
  have haL : a ∈ L := by simp [L,ha]
  have hbL : b ∈ L := by simp [L,hb]
  have hsub : ({a,b} : Finset V) ⊆ L := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact haL
    · exact hbL
  have hLlarge : 2 ≤ L.card := by
    have hh := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at hh
    exact hh
  have hcardL : L.card = 2 := by omega
  have heq : L = {a,b} := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcardL, Finset.card_pair hab]) |>.symm
  have hleaves : ∀ v, T.degree v = 1 → v = a ∨ v = b := by
    intro v hv
    have hvL : v ∈ L := by simp [L,hv]
    rw [heq] at hvL
    simpa using hvL
  have hdeg := tree_two_leaves_max_degree_two T hT a b hab ha hb hleaves
  have htpath := tree_max_degree_two_contained_pathGraph T hT hdeg
  have hpos : 0 < G.degree high := by omega
  obtain ⟨x,y,p,hp,hsize⟩ := long_path_of_closed_unions G (Fintype.card V) high hpos hunion
  have hgpath := pathGraph_contained_of_long_path G (Fintype.card V) (by omega) x y p hp hsize
  exact htpath.trans hgpath

/-- A near-spanning corollary of the all-tree theorem.  The complement may
contain triangles and longer cycles: it is enough to have maximum degree at
most three, common-neighbor codegree at most one, and one vertex of degree at
most one.  The target has exactly one fewer vertex than the host. -/
theorem nearspanning_all_trees_of_sparse_complement
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (hT : T.IsTree)
    (ht : 3 ≤ Fintype.card V)
    (horder : Fintype.card V + 1 = Fintype.card W)
    (hdeg : ∀ w, Gᶜ.degree w ≤ 3)
    (hcodeg : ∀ a b, a ≠ b →
      ((Gᶜ.neighborFinset a) ∩ (Gᶜ.neighborFinset b)).card ≤ 1)
    (high : W) (hhigh : Gᶜ.degree high ≤ 1) : T.IsContained G := by
  classical
  apply all_trees_of_min_high_closed_unions T G hT ht _ high _ _
  · intro w
    have hd := G.degree_compl w
    have hlt := G.degree_lt_card_verts w
    have hc := hdeg w
    omega
  · have hd := G.degree_compl high
    have hlt := G.degree_lt_card_verts high
    omega
  · intro a b hab
    have hs := closed_union_add_codegree G a b
    have hc := hcodeg a b hab
    omega

/-- In particular an acyclic complement of maximum degree three, with a
vertex of complement degree at most one, contains every near-spanning tree. -/
theorem nearspanning_all_trees_of_acyclic_complement
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (hT : T.IsTree)
    (ht : 3 ≤ Fintype.card V)
    (horder : Fintype.card V + 1 = Fintype.card W)
    (hdeg : ∀ w, Gᶜ.degree w ≤ 3) (hacyc : Gᶜ.IsAcyclic)
    (high : W) (hhigh : Gᶜ.degree high ≤ 1) : T.IsContained G := by
  exact nearspanning_all_trees_of_sparse_complement T G hT ht horder hdeg
    (Erdos548SimultaneousLeaves.acyclic_codegree_at_most_one Gᶜ hacyc) high hhigh

#print axioms long_path_of_closed_unions
#print axioms pathGraph_contained_of_long_path
#print axioms tree_two_leaves_max_degree_two
#print axioms connected_max_degree_two_has_spanning_path
#print axioms tree_max_degree_two_contained_pathGraph
#print axioms adjacent_leaves_impossible
#print axioms all_trees_of_min_high_closed_unions
#print axioms nearspanning_all_trees_of_sparse_complement
#print axioms nearspanning_all_trees_of_acyclic_complement

end Erdos548ClosedAllTrees
