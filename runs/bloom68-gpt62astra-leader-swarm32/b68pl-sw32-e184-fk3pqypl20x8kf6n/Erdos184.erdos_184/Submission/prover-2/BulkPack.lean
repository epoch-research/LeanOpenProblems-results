import Submission.Stitch
import Submission.CycleSetDecomp
import Submission.Assembly

/-! # Realizing batches of edge-disjoint sticks and their core routes

`pack` produces a cost-bounded *ambient graph* with edge set precisely the stick-and-route
edges. The bin successor is given with an explicit cyclic enumeration within each used bin.
-/
namespace Erdos184.BulkPack
open SimpleGraph
open Erdos184.Partition
variable {V I B : Type*} {G : SimpleGraph V}

/-- Successor cycles over each used bin, in a form compatible with `Stitch.stitch`. -/
def CyclicOver (bin : I → B) (nxt : I → I) : Prop :=
  ∀ b : Set.range bin, ∃ (n : ℕ) (f : Fin (n+1) ≃ {i // bin i = b.val}),
      ∀ j, nxt (f j).val = (f (finRotate _ j)).val

/-- A degree-two stick through its middle vertex. -/
def stick {a b c : V} (h : G.Adj a b) (h' : G.Adj b c) : G.Walk a c :=
  .cons h (.cons h' .nil)
@[simp] theorem stick_support {a b c : V} (h : G.Adj a b) (h' : G.Adj b c) :
    (stick h h').support = [a,b,c] := rfl
@[simp] theorem stick_edges {a b c : V} (h : G.Adj a b) (h' : G.Adj b c) :
    (stick h h').edges = [s(a,b), s(b,c)] := rfl
@[simp] theorem stick_length {a b c : V} (h : G.Adj a b) (h' : G.Adj b c) :
    (stick h h').length = 2 := rfl
lemma stick_isPath {a b c : V} (h : G.Adj a b) (h' : G.Adj b c) (hac : a ≠ c) :
    (stick h h').IsPath :=
  Walk.IsPath.mk' (by simp [h.ne, hac, h'.ne])

/-- Derive global pairwise edge disjointness of joined items from the usual three conditions:
item/item, route/route and arbitrary item/route disjointness. -/
theorem edge_union_pairwise {X : Type*} {P R : I → Set X} (hp : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hr : Pairwise fun i j ↦ Disjoint (R i) (R j)) (hpr : ∀ i j, Disjoint (P i) (R j)) :
    Pairwise fun i j ↦ Disjoint (P i ∪ R i) (P j ∪ R j) := by
  intro i j hij
  simp only [Set.disjoint_union_left, Set.disjoint_union_right]
  exact ⟨⟨hp hij, (hpr _ _).symm⟩, hpr _ _, hr hij⟩

/-- Simultaneous exact cycle realization, one cycle per nonempty bin. The route endpoints
are allowed to vary from item to item. Cycles in different bins can share vertices. -/
theorem cycles_by_bin (bin : I → B) (nxt : I → I) (hcyc : CyclicOver bin nxt)
    (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)) (r : ∀ i, G.Walk (b i) (a (nxt i)))
    (hp : ∀ i, (p i).IsPath) (hr : ∀ i, (r i).IsPath)
    (hpd : ∀ i j, i ≠ j → bin i = bin j → (p i).support.Disjoint (p j).support)
    (har : ∀ i j, bin i = bin j → ∀ v ∈ Stitch.inside (r i), v ∉ (p j).support)
    (hrd : ∀ i j, i ≠ j → bin i = bin j → Disjoint (Stitch.inside (r i)) (Stitch.inside (r j)))
    (hlen : ∀ i, 3 ≤ (p i).length + (r i).length)
    (hE : Pairwise fun i j ↦ Disjoint ((p i).edgeSet ∪ (r i).edgeSet) ((p j).edgeSet ∪ (r j).edgeSet)) :
    ∃ c : Set.range bin → Cycle G,
      Pairwise (fun i j ↦ Disjoint (c i).walk.edgeSet (c j).walk.edgeSet) ∧
      ∀ d e, e ∈ (c d).walk.edgeSet ↔ ∃ i, bin i = d.val ∧ (e ∈ (p i).edgeSet ∨ e ∈ (r i).edgeSet) := by
  classical
  have hc : ∀ d : Set.range bin, ∃ c : Cycle G, ∀ e, e ∈ c.walk.edgeSet ↔
        ∃ i, bin i = d.val ∧ (e ∈ (p i).edgeSet ∨ e ∈ (r i).edgeSet) := by
    intro d
    obtain ⟨n, f, hf⟩ := hcyc d
    let g (j : Fin (n+1)) : I := (f j).val
    have hg : Function.Injective g := Subtype.val_injective.comp f.injective
    have hgd (j) : bin (g j) = d.val := (f j).property
    have hnxt (j) : nxt (g j) = g (finRotate _ j) := hf j
    let rr (j) := (r (g j)).copy rfl (congrArg a (hnxt j))
    have hins (j) : Stitch.inside (rr j) = Stitch.inside (r (g j)) := by
      ext x
      simp only [Stitch.inside, Set.mem_ofPred_eq, rr, Walk.support_copy, hnxt]
    obtain ⟨w, hw, he, _⟩ := Stitch.stitch (a ∘ g) (b ∘ g) (fun j ↦ p (g j)) rr
       (fun j ↦ hp _) (by intro j; simpa [rr] using hr (g j))
       (fun j k hjk ↦ hpd _ _ (hg.ne hjk) ((hgd j).trans (hgd k).symm))
       (by intro j k x hx; rw [hins] at hx; exact har _ _ ((hgd j).trans (hgd k).symm) x hx)
       (by intro j k hjk; rw [hins, hins]; exact hrd _ _ (hg.ne hjk) ((hgd j).trans (hgd k).symm))
       (by
         simp only [rr, Walk.length_copy]
         exact (hlen (g 0)).trans (Finset.single_le_sum (fun i _ ↦ Nat.zero_le
           ((p (g i)).length + (r (g i)).length)) (Finset.mem_univ (0:Fin (n+1)))))
    refine ⟨⟨_, w, hw⟩, fun e ↦ ?_⟩
    change e ∈ w.edges ↔ _
    rw [he]
    simp only [rr, Walk.edges_copy]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨g j, hgd j, hj⟩
    · rintro ⟨i, hi, he'⟩
      obtain ⟨j, hj⟩ := f.surjective ⟨i, hi⟩
      have hgji : g j = i := congrArg Subtype.val hj
      refine ⟨j, ?_⟩
      subst i
      simpa only [Walk.mem_edgeSet] using he'
  choose c hc using hc
  refine ⟨c, ?_, hc⟩
  intro d d' hd
  apply Set.disjoint_left.mpr
  intro e h h'
  obtain ⟨i, hi, hei⟩ := (hc d e).1 h
  obtain ⟨j, hj, hej⟩ := (hc d' e).1 h'
  have hij : i ≠ j := by rintro rfl; exact hd (Subtype.ext (hi.symm.trans hj))
  exact Set.disjoint_left.1 (hE hij) hei hej

/-- Graph consisting precisely of a disjoint ambient family of cycles; exact edge set and cost. -/
theorem graph_of_cycles [Fintype V] [Fintype I] (c : I → Cycle G)
    (hdis : Pairwise fun i j ↦ Disjoint (c i).walk.edgeSet (c j).walk.edgeSet) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet = ⋃ i, (c i).walk.edgeSet ∧ CostLE H (Fintype.card I) := by
  classical
  let H : SimpleGraph V := ⨆ i, (c i).walk.toSubgraph.spanningCoe
  have hcov : H.edgeSet = ⋃ i, (c i).walk.edgeSet := by
    simp [H, SimpleGraph.edgeSet_iSup, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
  have hle : H ≤ G := by
    apply iSup_le
    intro i x y
    exact ((c i).walk.toSubgraph.adj_sub ·)
  have he (i) : ∀ e ∈ (c i).walk.edges, e ∈ H.edgeSet := fun e he ↦
    hcov ▸ Set.mem_iUnion.2 ⟨i, he⟩
  let c' (i) : Cycle H := ⟨(c i).base, (c i).walk.transfer H (he i), (c i).isCycle.transfer _⟩
  have hE' (i) : (c' i).walk.edgeSet = (c i).walk.edgeSet := Walk.edgeSet_transfer ..
  obtain ⟨D, hG, hD, hcD⟩ := Tools.decomposition_of_cycleFamily c'
      (by simpa only [hE'] using hdis) (by simp [hE', hcov])
  refine ⟨H, hle, hcov, D, fun S hS ↦ Or.inl ⟨(hG S hS).1, ?_⟩, hD, hcD⟩
  convert! (hG S hS).2 using 1

/-- The realized union of all sticks/items and routes is a cost-bounded subgraph, with no
extra edges. `B` may include unused bin labels. -/
theorem pack [Fintype V] [Fintype B] (bin : I → B) (nxt : I → I) (hcyc : CyclicOver bin nxt)
    (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)) (r : ∀ i, G.Walk (b i) (a (nxt i)))
    (hp : ∀ i, (p i).IsPath) (hr : ∀ i, (r i).IsPath)
    (hpd : ∀ i j, i ≠ j → bin i = bin j → (p i).support.Disjoint (p j).support)
    (har : ∀ i j, bin i = bin j → ∀ v ∈ Stitch.inside (r i), v ∉ (p j).support)
    (hrd : ∀ i j, i ≠ j → bin i = bin j → Disjoint (Stitch.inside (r i)) (Stitch.inside (r j)))
    (hlen : ∀ i, 3 ≤ (p i).length + (r i).length)
    (hE : Pairwise fun i j ↦ Disjoint ((p i).edgeSet ∪ (r i).edgeSet) ((p j).edgeSet ∪ (r j).edgeSet)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet = (⋃ i, (p i).edgeSet ∪ (r i).edgeSet) ∧
      CostLE H (Fintype.card B) := by
  classical
  obtain ⟨c, hd, hc⟩ := cycles_by_bin bin nxt hcyc a b p r hp hr hpd har hrd hlen hE
  obtain ⟨H, hle, hE', D, hg, hs, hcard⟩ := graph_of_cycles c hd
  refine ⟨H, hle, ?_, D, hg, hs, hcard.trans (Fintype.card_le_of_injective _ Subtype.val_injective)⟩
  rw [hE']
  ext e
  simp only [Set.mem_iUnion, hc, Set.mem_union]
  constructor
  · rintro ⟨_, i, _, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨bin i, ⟨i, rfl⟩⟩, i, rfl, hi⟩

end Erdos184.BulkPack
