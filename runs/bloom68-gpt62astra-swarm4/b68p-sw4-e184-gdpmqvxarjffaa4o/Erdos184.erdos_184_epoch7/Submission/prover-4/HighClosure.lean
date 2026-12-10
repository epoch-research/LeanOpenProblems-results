import Submission.HighBase

/-! # Closing primary paths into edge-disjoint packets -/

namespace EG.High

open SimpleGraph

universe u v
variable {V : Type u} {I : Type v}

@[simp] theorem mem_pe {e : Sym2 V} {p : OpPath V} : e ∈ pe p ↔ e ∈ p.walk.edges := by
  classical exact List.mem_toFinset

@[simp] theorem mem_interior {x : V} {p : OpPath V} :
    x ∈ interior p ↔ x ∈ p.walk.support ∧ x ≠ p.start ∧ x ≠ p.stop := by
  simp [interior, not_or]

@[simp] theorem mem_feet_iff {x : V} {A : Finset (Sym2 V)} :
    x ∈ feet A ↔ ∃ e ∈ A, x ∈ e := by
  simp [feet]

theorem mem_feet_of_mem {A : Finset (Sym2 V)} {e : Sym2 V} {x : V}
    (he : e ∈ A) (hx : x ∈ e) : x ∈ feet A :=
  mem_feet_iff.mpr ⟨e, he, hx⟩

theorem left_mem_feet {A : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ A) : x ∈ feet A :=
  mem_feet_of_mem h (Sym2.mem_mk_left x y)

theorem right_mem_feet {A : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ A) : y ∈ feet A :=
  mem_feet_of_mem h (Sym2.mem_mk_right x y)

theorem feet_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) : feet A ⊆ feet B := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_feet_iff.mp hx
  exact mem_feet_of_mem (h he) hxe

@[simp] theorem feet_union [DecidableEq V] (A B : Finset (Sym2 V)) :
    feet (A ∪ B) = feet A ∪ feet B := by
  ext x
  simp only [mem_feet_iff, Finset.mem_union]
  grind

/-- A nonempty walk has no isolated vertices in its support. -/
theorem feet_edges_eq_support [DecidableEq V] {G : SimpleGraph V} {a b : V} (w : G.Walk a b) (hn : ¬w.Nil) :
    feet w.edges.toFinset = w.support.toFinset := by
  ext x
  simp only [mem_feet_iff, List.mem_toFinset, Walk.mem_support_iff_exists_mem_edges_of_not_nil hn]

private theorem ne_start_of_mem_tail {G : SimpleGraph V} {a b x : V} {w : G.Walk a b}
    (hw : w.IsPath) (hx : x ∈ w.support.tail) : x ≠ a := by
  have h := hw.support_nodup
  rw [← w.cons_tail_support, List.nodup_cons] at h
  exact fun heq => h.1 (heq ▸ hx)

open scoped Classical in
/-- Close a primary path using only its own edges and the allowed auxiliary edges.
The return path uses no primary edge and meets the primary path only at its ends. -/
theorem exists_goodPacket_of_reachable (p : OpPath V) (hne : p.start ≠ p.stop)
    (A : Finset (Sym2 V)) (hcon : (fromEdgeSet (↑A : Set (Sym2 V))).Reachable p.start p.stop)
    (hdis : Disjoint (pe p) A) (hsep : Disjoint (interior p) (feet A)) :
    ∃ E, GoodPacket E ∧ pe p ⊆ E ∧ E ⊆ pe p ∪ A := by
  obtain ⟨q, hq⟩ := hcon.symm.exists_isPath
  let r : (⊤ : SimpleGraph V).Walk p.stop p.start := q.mapLe le_top
  have hr : r.IsPath := hq.mapLe le_top
  have hedge : r.edges.toFinset ⊆ A := by
    intro e he
    have he' : e ∈ q.edges := by
      simpa only [r, Walk.edges_mapLe_eq_edges, List.mem_toFinset] using he
    have h := q.edges_subset_edgeSet he'
    rw [edgeSet_fromEdgeSet] at h
    exact h.1
  have hrfeet : r.support.toFinset ⊆ feet A := by
    rw [← feet_edges_eq_support r (Walk.not_nil_of_ne hne.symm)]
    exact feet_mono hedge
  have htail : p.walk.support.tail.Disjoint r.support.tail := by
    intro x hxp hxr
    refine Finset.disjoint_left.mp hsep (mem_interior.mpr ⟨List.mem_of_mem_tail hxp,
      ne_start_of_mem_tail p.isPath hxp, ne_start_of_mem_tail hr hxr⟩) ?_
    exact hrfeet (List.mem_toFinset.mpr (List.mem_of_mem_tail hxr))
  have hlen : 1 < p.walk.length ∨ 1 < r.length := by
    -- Otherwise these walks, oriented the same way, are equal and share an edge.
    by_contra! hshort
    have heq : p.walk = r.reverse := Walk.eq_of_length_le_one hshort.1 (by simpa using hshort.2)
    have hn : p.walk.edges ≠ [] := fun h => hne (Walk.edges_eq_nil.mp h).eq
    obtain ⟨e, he⟩ := p.walk.edges.exists_mem_of_ne_nil hn
    have he' : e ∈ r.reverse.edges := heq ▸ he
    exact Finset.disjoint_left.mp hdis (mem_pe.mpr he) (hedge (by simpa using he'))
  refine ⟨pe p ∪ r.edges.toFinset, Or.inr ⟨p.start, p.walk.append r,
    p.isPath.isCycle_append hr htail hlen, ?_⟩, Finset.subset_union_left,
    Finset.union_subset_union_right hedge⟩
  simp only [pe, Walk.edges_append, List.toFinset_append]

open scoped Classical in
/-- Close a finite family of primary paths. Each packet stays in its own edge pool,
so different packets remain disjoint, and every primary edge is packed. -/
theorem exists_packing_of_reachable [Fintype I] (G : SimpleGraph V) (p : I → OpPath V)
    (A : I → Finset (Sym2 V)) (hne : ∀ i, (p i).start ≠ (p i).stop)
    (hcon : ∀ i, (fromEdgeSet (↑(A i) : Set (Sym2 V))).Reachable (p i).start (p i).stop)
    (hdis : ∀ i, Disjoint (pe (p i)) (A i)) (hsep : ∀ i, Disjoint (interior (p i)) (feet (A i)))
    (hG : ∀ i, (↑(pe (p i) ∪ A i) : Set (Sym2 V)) ⊆ G.edgeSet)
    (hpair : ∀ i j, i ≠ j → Disjoint (pe (p i) ∪ A i) (pe (p j) ∪ A j)) :
    ∃ Pk, IsPacking G Pk ∧ Pk.card ≤ Fintype.card I ∧ (∀ i, pe (p i) ⊆ packed Pk) ∧
      packed Pk ⊆ Finset.univ.biUnion (fun i => pe (p i) ∪ A i) := by
  choose E hgood hlow hhigh using fun i =>
    exists_goodPacket_of_reachable (p i) (hne i) (A i) (hcon i) (hdis i) (hsep i)
  let Pk := Finset.univ.image E
  have hmem (i : I) : E i ∈ Pk := Finset.mem_image_of_mem E (Finset.mem_univ i)
  have hpre {S} (hS : S ∈ Pk) : ∃ i, E i = S := by simpa [Pk] using hS
  refine ⟨Pk, ⟨?_, ?_⟩, Finset.card_image_le, ?_, ?_⟩
  · intro S hS
    obtain ⟨i, rfl⟩ := hpre hS
    exact ⟨hgood i, fun _ he => hG i (hhigh i he)⟩
  · intro S hS T hT hST
    obtain ⟨i, rfl⟩ := hpre hS
    obtain ⟨j, rfl⟩ := hpre hT
    exact (hpair i j (mt (congrArg E) hST)).mono (hhigh i) (hhigh j)
  · intro i
    exact (hlow i).trans (Finset.subset_biUnion_of_mem id (hmem i))
  · intro e he
    obtain ⟨S, hS, heS⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i, rfl⟩ := hpre hS
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hhigh i heS⟩

/-- A version of the single-path lemma using the caller's decision procedure for unions. -/
theorem exists_goodPacket_of_reachable_of_decidableEq [d : DecidableEq V]
    (p : OpPath V) (hne : p.start ≠ p.stop)
    (A : Finset (Sym2 V)) (hcon : (fromEdgeSet (↑A : Set (Sym2 V))).Reachable p.start p.stop)
    (hdis : Disjoint (pe p) A) (hsep : Disjoint (interior p) (feet A)) :
    ∃ E, GoodPacket E ∧ pe p ⊆ E ∧ E ⊆ pe p ∪ A := by
  cases Subsingleton.elim (Classical.decEq V) d
  exact exists_goodPacket_of_reachable p hne A hcon hdis hsep

/-- A version of the packing lemma using the caller's decision procedure for unions. -/
theorem exists_packing_of_reachable_of_decidableEq [d : DecidableEq V] [Fintype I]
    (G : SimpleGraph V) (p : I → OpPath V)
    (A : I → Finset (Sym2 V)) (hne : ∀ i, (p i).start ≠ (p i).stop)
    (hcon : ∀ i, (fromEdgeSet (↑(A i) : Set (Sym2 V))).Reachable (p i).start (p i).stop)
    (hdis : ∀ i, Disjoint (pe (p i)) (A i)) (hsep : ∀ i, Disjoint (interior (p i)) (feet (A i)))
    (hG : ∀ i, (↑(pe (p i) ∪ A i) : Set (Sym2 V)) ⊆ G.edgeSet)
    (hpair : ∀ i j, i ≠ j → Disjoint (pe (p i) ∪ A i) (pe (p j) ∪ A j)) :
    ∃ Pk, IsPacking G Pk ∧ Pk.card ≤ Fintype.card I ∧ (∀ i, pe (p i) ⊆ packed Pk) ∧
      packed Pk ⊆ Finset.univ.biUnion (fun i => pe (p i) ∪ A i) := by
  cases Subsingleton.elim (Classical.decEq V) d
  exact exists_packing_of_reachable G p A hne hcon hdis hsep hG hpair

end EG.High

/-- info: 'EG.High.exists_goodPacket_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.exists_goodPacket_of_reachable

/-- info: 'EG.High.exists_packing_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.exists_packing_of_reachable
