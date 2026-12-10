import Submission.Dyadic
import Submission.SplitOrbit

/-!
# Splitting an ordered bipartite tour system

Edges of a simple graph are oriented and a permutation specifies the next edge after
each edge. A descent compares the source of the incoming edge with the destination
of the outgoing edge. Splitting at a repeated vertex costs at most one descent, but
each terminal orbit accounts for at least two descents, one on each side.
-/

open SimpleGraph

namespace Erdos184.Ordered
namespace Tour

variable {V : Type*} {G : SimpleGraph V} {tail head : G.edgeSet → V}

private theorem adj_endpoints (edge : ∀ a, s(tail a, head a) = a.val) (a : G.edgeSet) :
    G.Adj (tail a) (head a) := G.mem_edgeSet.mp ((edge a) ▸ a.property)

private theorem moved (edge : ∀ a, s(tail a, head a) = a.val) (p : Equiv.Perm G.edgeSet)
    (comp : ∀ a, tail (p a) = head a) (a : G.edgeSet) : p a ≠ a := by
  intro h
  exact (adj_endpoints edge a).ne (by simpa only [h] using comp a)

/-- Traversing an edge and immediately coming back would use the *same* undirected edge. -/
private theorem no_return (edge : ∀ a, s(tail a, head a) = a.val) (p : Equiv.Perm G.edgeSet)
    (comp : ∀ a, tail (p a) = head a) (a : G.edgeSet) : head (p a) ≠ tail a := by
  intro h
  apply moved edge p comp a
  apply Subtype.ext
  calc
    (p a).val = s(tail (p a), head (p a)) := (edge _).symm
    _ = s(tail a, head a) := by rw [comp, h]; exact Sym2.eq_swap
    _ = a.val := edge _

private theorem bool_two_steps {x y z : Bool} (h : x ≠ y) (h' : y ≠ z) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

variable [Fintype V]

open scoped Classical in
/-- In each orbit and on each side, a maximal source is the source of a descent.
The two-step successor has the same side, and cannot have the same source. This
estimate does not require the orbits to be simple yet. -/
theorem two_descents [LinearOrder V] (χ : V → Bool)
    (bip : ∀ ⦃u v⦄, G.Adj u v → χ u ≠ χ v) (p : Equiv.Perm G.edgeSet)
    (edge : ∀ a, s(tail a, head a) = a.val) (comp : ∀ a, tail (p a) = head a) :
    2 * Fintype.card (Orb p) ≤ score tail head p := by
  let key (a : G.edgeSet) : Orb p × Bool := (cl p a, χ (tail a))
  have alt (a) : χ (tail (p a)) ≠ χ (tail a) := by
    rw [comp]
    exact (bip (adj_endpoints edge a)).symm
  have step2 (a) : key (p (p a)) = key a :=
    Prod.ext ((cl_apply p (p a)).trans (cl_apply p a)) (bool_two_steps (alt (p a)) (alt a))
  have onto : Function.Surjective key := by
    rintro ⟨c, b⟩
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective c
    by_cases h : χ (tail a) = b
    · exact ⟨a, Prod.ext rfl h⟩
    · exact ⟨p a, Prod.ext (cl_apply _ _) (bool_two_steps (alt a) h)⟩
  let D := Finset.univ.filter (fun a : G.edgeSet ↦ head (p a) < tail a)
  have surj : Function.Surjective (fun a : D ↦ key a.val) := by
    intro k
    let S := Finset.univ.filter (fun x ↦ key x = k)
    have hm (x) : x ∈ S ↔ key x = k := by simp [S]
    obtain ⟨a, ha⟩ := onto k
    obtain ⟨x, hx, hmax⟩ := S.exists_max_image tail ⟨a, (hm _).mpr ha⟩
    have hxx : p (p x) ∈ S := (hm _).mpr ((step2 x).trans ((hm _).mp hx))
    have hd : head (p x) < tail x := lt_of_le_of_ne
      (by simpa only [comp] using hmax _ hxx) (no_return edge p comp x)
    exact ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, (hm _).mp hx⟩
  simpa only [D, score, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Nat.mul_comm 2] using
    Fintype.card_le_of_surjective _ surj

open scoped Classical in
private noncomputable def piece (p : Equiv.Perm G.edgeSet) (c : Orb p) : Finset (Sym2 V) :=
  (Finset.univ.filter (fun a ↦ cl p a = c)).image Subtype.val

open scoped Classical in
private theorem mem_piece (p : Equiv.Perm G.edgeSet) (c : Orb p) (e : Sym2 V) :
    e ∈ piece p c ↔ ∃ a : G.edgeSet, cl p a = c ∧ a.val = e := by
  simp [piece]

open scoped Classical in
/-- Read one terminal orbit as a list of darts. Its undirected edges are distinct
because the orbit visits each edge once; its heads are distinct by terminality. -/
private theorem piece_good (p : Equiv.Perm G.edgeSet)
    (edge : ∀ a, s(tail a, head a) = a.val) (comp : ∀ a, tail (p a) = head a)
    (simple : ∀ a b, p.SameCycle a b → head a = head b → a = b) (c : Orb p) :
    Core.Good G (piece p c) := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective c
  let l := p.toList a
  have ha : a ∈ p.support := Equiv.Perm.mem_support.mpr (moved edge p comp a)
  have hl : l ≠ [] := List.ne_nil_of_length_pos (p.length_toList_pos_of_mem_support a ha)
  have hnd : l.Nodup := p.nodup_toList a
  let d (x : G.edgeSet) : G.Dart := ⟨⟨tail x, head x⟩, adj_endpoints edge x⟩
  have hm : l.map d ≠ [] := by simpa using hl
  have chain : (l.map d).IsChain G.DartAdj := by
    apply (List.isChain_map d).mpr
    apply List.isChain_iff_getElem.mpr
    intro i hi
    change head (p.toList a)[i] = tail (p.toList a)[i+1]
    rw [Equiv.Perm.getElem_toList, Equiv.Perm.getElem_toList, pow_succ', Equiv.Perm.mul_apply, comp]
  have close : ((l.map d).getLast hm).snd = ((l.map d).head hm).fst := by
    rw [List.getLast_map, List.head_map]
    change head (l.getLast hl) = tail (l.head hl)
    rw [← comp]
    apply congrArg tail
    exact (p.next_toList_eq_apply a _ (List.getLast_mem hl)).symm.trans
      (List.next_getLast_eq_head l hl hnd)
  let w := (Walk.ofDarts (l.map d) hm chain).copy rfl close
  have wd : w.darts = l.map d := by simp [w]
  have we : w.edges = l.map Subtype.val := by
    rw [Walk.edges_eq_map_darts, wd, List.map_map]
    exact List.map_congr_left (fun x _ ↦ edge x)
  have ws : w.support.tail = l.map head := by rw [← Walk.map_snd_darts, wd, List.map_map]; rfl
  have cyc : w.IsCycle := by
    refine ⟨⟨⟨we ▸ hnd.map Subtype.val_injective⟩, ?_⟩, ?_⟩
    · intro h
      exact hm (by simpa only [h, Walk.darts_nil] using wd.symm)
    · rw [ws]
      apply List.Nodup.map_on _ hnd
      intro x hx y hy he
      exact simple x y ((Equiv.Perm.mem_toList_iff.mp hx).1.symm.trans
        (Equiv.Perm.mem_toList_iff.mp hy).1) he
  refine Or.inr ⟨_, w, cyc, ?_⟩
  ext e
  rw [we, mem_piece]
  simp only [List.mem_toFinset, List.mem_map, l, Equiv.Perm.mem_toList_iff, ha, and_true]
  exact exists_congr fun x ↦ and_congr_left' ((cl_eq_iff p).trans Equiv.Perm.sameCycle_comm)

open scoped Classical in
/-- The fibers of the orbit map partition all edges into Good pieces once the heads
are injective within orbits. -/
theorem terminal_bound (p : Equiv.Perm G.edgeSet)
    (edge : ∀ a, s(tail a, head a) = a.val) (comp : ∀ a, tail (p a) = head a)
    (simple : ∀ a b, p.SameCycle a b → head a = head b → a = b) :
    Core.Bound G (Fintype.card (Orb p)) := by
  let T := Finset.univ.image (piece p)
  refine ⟨T, ?_, ?_, ?_, Finset.card_image_le.trans (by simp)⟩
  · intro t ht
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
    exact piece_good p edge comp simple c
  · intro s hs t ht hne
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    apply Finset.disjoint_left.mpr
    intro e hc hk
    obtain ⟨x, hx, hxe⟩ := (mem_piece _ _ _).mp hc
    obtain ⟨y, hy, hye⟩ := (mem_piece _ _ _).mp hk
    have hxy : x = y := Subtype.ext (hxe.trans hye.symm)
    exact hne (congrArg (piece p) (hx.symm.trans ((congrArg (cl p) hxy).trans hy)))
  · ext e
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨x, _, rfl⟩ := (mem_piece _ _ _).mp he
      exact SimpleGraph.mem_edgeFinset.mpr x.property
    · intro he
      let x : G.edgeSet := ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
      refine Finset.mem_biUnion.mpr ⟨piece p (cl p x), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      exact (mem_piece _ _ _).mpr ⟨x, rfl, rfl⟩

end Tour

variable {V : Type*} [Fintype V] [LinearOrder V]

open scoped Classical in
/-- The strengthened invariant pays for each split: score minus orbit count does not
increase. At a terminal system this difference bounds the number of simple cycles. -/
theorem split_tour_sub_orbits (G : SimpleGraph V) (χ : V → Bool)
    (bip : ∀ ⦃u v⦄, G.Adj u v → χ u ≠ χ v) (tail head : G.edgeSet → V)
    (p : Equiv.Perm G.edgeSet) (edge : ∀ a, s(tail a, head a) = a.val)
    (comp : ∀ a, tail (p a) = head a) :
    Core.Bound G (score tail head p - Fintype.card (Tour.Orb p)) := by
  let n := Fintype.card G.edgeSet
  induction hm : n - Fintype.card (Tour.Orb p) using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases hs : ∀ a b, p.SameCycle a b → head a = head b → a = b
    · have hcount := Tour.two_descents χ bip p edge comp
      exact (Tour.terminal_bound p edge comp hs).mono (by omega)
    · push Not at hs
      obtain ⟨a, b, hc, he, hab⟩ := hs
      let q := p * Equiv.swap a b
      have hg : Fintype.card (Tour.Orb p) < Fintype.card (Tour.Orb q) :=
        Tour.card_orb_lt_swap p hab hc
      have hle : Fintype.card (Tour.Orb q) ≤ n :=
        Fintype.card_le_of_surjective (Tour.cl q) Quotient.mk_surjective
      have hlt : n - Fintype.card (Tour.Orb q) < m := by omega
      have hq := ih _ hlt q (Tour.composable_swap p tail head comp he) rfl
      have hd : score tail head q ≤ score tail head p + 1 := Tour.score_swap_le p tail head a b
      exact hq.mono (by omega)

open scoped Classical in
/-- Split a composable permutation of the oriented edges of an ordered bipartite graph
into a partition by simple cycles, with at most the original skip-two descent score
many pieces. No separate even-degree hypothesis is needed: the tour is the input. -/
theorem split_tour (G : SimpleGraph V) (χ : V → Bool)
    (bip : ∀ ⦃u v⦄, G.Adj u v → χ u ≠ χ v) (tail head : G.edgeSet → V)
    (p : Equiv.Perm G.edgeSet) (edge : ∀ a, s(tail a, head a) = a.val)
    (comp : ∀ a, tail (p a) = head a) : Core.Bound G (score tail head p) :=
  (split_tour_sub_orbits G χ bip tail head p edge comp).mono (Nat.sub_le _ _)

end Erdos184.Ordered
