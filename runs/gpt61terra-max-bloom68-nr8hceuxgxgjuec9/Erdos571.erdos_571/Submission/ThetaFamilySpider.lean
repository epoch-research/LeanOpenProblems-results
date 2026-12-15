import Submission.ThetaFamilyEdge
import Submission.ThetaFamilyDegrees
import Submission.ThetaFamilyRootedTreeEmbed

/-!
# A theta graph with one terminal removed is a rooted spider

The `p` disjoint branches have length `k-1`.  We prove that the induced
subgraph is a tree and use the general rooted-tree embedding lemma to find
it at any prescribed host vertex of sufficient minimum degree.  This is a
standard reusable ingredient in the Faudree–Simonovits blow-up method.
-/

open Finset SimpleGraph Classical
open scoped Classical

namespace E571ThetaFamily

/-- Vertices remaining after the second theta terminal is removed. -/
abbrev SpiderVertex (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :=
  {v : ThetaVertex k p // v ∈ ({lastTerminal k hk p hp}ᶜ : Set (ThetaVertex k p))}

noncomputable instance spiderVertexFintype (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    Fintype (SpiderVertex k hk p hp) := Fintype.ofFinite _

/-- The rooted spider is the theta graph induced off its second terminal. -/
noncomputable def spider (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    SimpleGraph (SpiderVertex k hk p hp) :=
  (theta k hk p).induce ({lastTerminal k hk p hp}ᶜ : Set (ThetaVertex k p))

/-- The first `k` positions on a theta thread avoid the deleted terminal. -/
noncomputable def spiderThread (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (i : Fin p) : Fin k ↪ SpiderVertex k hk p hp := by
  let up : Fin k → Fin (k+1) := fun u => ⟨u.val, by have := u.isLt; omega⟩
  have hnotlast (u : Fin k) : thread k hk p i (up u) ≠ lastTerminal k hk p hp := by
    intro h
    change thread k hk p i (up u) = thread k hk p ⟨0,hp⟩ ⟨k, by omega⟩ at h
    have h' := (thread_eq_iff k hk p i ⟨0,hp⟩ _ _).mp h
    have hv := congrArg Fin.val h'.1
    have := u.isLt
    dsimp [up] at hv
    omega
  refine ⟨fun u => ⟨thread k hk p i (up u), ?_⟩, ?_⟩
  · simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hnotlast u
  · intro u v huv
    apply Fin.ext
    have h := (thread k hk p i).injective (congrArg Subtype.val huv)
    have hv : (up u).val = (up v).val := congrArg Fin.val h
    exact hv

/-- The common root of the spider. -/
noncomputable def spiderRoot (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    SpiderVertex k hk p hp := spiderThread k hk p hp ⟨0,hp⟩ ⟨0, by omega⟩

/-- All branches share exactly their initial vertex. -/
theorem spiderThread_eq_iff (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (i j : Fin p) (u v : Fin k) :
    spiderThread k hk p hp i u = spiderThread k hk p hp j v ↔
      u = v ∧ (u.val = 0 ∨ i = j) := by
  constructor
  · intro h
    have h' := (thread_eq_iff k hk p i j _ _).mp (congrArg Subtype.val h)
    have hval : (⟨u.val, by have := u.isLt; omega⟩ : Fin (k+1)).val =
        (⟨v.val, by have := v.isLt; omega⟩ : Fin (k+1)).val := congrArg Fin.val h'.1
    have huv : u = v := Fin.ext hval
    refine ⟨huv, ?_⟩
    rcases h'.2 with hends | hij
    · have hlt := u.isLt
      change u.val = 0 ∨ u.val = k at hends
      omega
    · exact Or.inr hij
  · rintro ⟨rfl, h⟩
    apply Subtype.ext
    apply (thread_eq_iff k hk p i j _ _).mpr
    refine ⟨rfl, ?_⟩
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

@[simp] theorem spiderThread_first (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (i : Fin p) : spiderThread k hk p hp i ⟨0, by omega⟩ = spiderRoot k hk p hp := by
  apply (spiderThread_eq_iff k hk p hp i ⟨0,hp⟩ _ _).mpr
  exact ⟨rfl, Or.inl rfl⟩

/-- Every branch has exactly the path edges of `pathGraph k`. -/
theorem spiderThread_adj (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (i : Fin p) {u v : Fin k} (h : (SimpleGraph.pathGraph k).Adj u v) :
    (spider k hk p hp).Adj (spiderThread k hk p hp i u) (spiderThread k hk p hp i v) := by
  change (theta k hk p).Adj _ _
  apply (theta_adj_iff k hk p _ _).mpr
  refine ⟨i, ⟨u.val, by have := u.isLt; omega⟩, ⟨v.val, by have := v.isLt; omega⟩,
    ?_, rfl, rfl⟩
  simpa only [SimpleGraph.pathGraph_adj] using h

/-- Every spider vertex lies on one of these branches. -/
theorem spider_vertices_covered (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (x : SpiderVertex k hk p hp) : ∃ i u, spiderThread k hk p hp i u = x := by
  obtain ⟨i, u, hu⟩ := theta_vertices_covered k hk p hp x.val
  have hu_lt : u.val < k := by
    by_contra hn
    have hu_eq : u = ⟨k, by omega⟩ := by
      apply Fin.ext
      change u.val = k
      have := u.isLt
      omega
    have hxne : x.val ≠ lastTerminal k hk p hp := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using x.property
    apply hxne
    rw [← hu, hu_eq, lastTerminal]
    exact thread_last_eq k hk p i ⟨0,hp⟩
  let v : Fin k := ⟨u.val, hu_lt⟩
  refine ⟨i, v, Subtype.ext ?_⟩
  change thread k hk p i ⟨v.val, by have := v.isLt; omega⟩ = x.val
  have heq : (⟨v.val, by have := v.isLt; omega⟩ : Fin (k+1)) = u := Fin.ext rfl
  simpa only [heq] using hu

/-- The spider is connected via its common root. -/
theorem spider_connected (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    (spider k hk p hp).Connected := by
  let root := spiderRoot k hk p hp
  have hreach : ∀ t : ℕ, ∀ (u : Fin k), u.val = t → ∀ i : Fin p,
      (spider k hk p hp).Reachable root (spiderThread k hk p hp i u) := by
    intro t
    induction t with
    | zero =>
      intro u hu i
      have heq : u = ⟨0, by omega⟩ := Fin.ext (by simpa using hu)
      rw [heq, spiderThread_first]
    | succ t ih =>
      intro u hu i
      let v : Fin k := ⟨t, by have := u.isLt; omega⟩
      have hprev := ih v rfl i
      have hadj : (SimpleGraph.pathGraph k).Adj v u := by
        rw [SimpleGraph.pathGraph_adj]
        left
        dsimp [v]
        omega
      exact hprev.trans (spiderThread_adj k hk p hp i hadj).reachable
  have hroot : ∀ x : SpiderVertex k hk p hp, (spider k hk p hp).Reachable root x := by
    intro x
    obtain ⟨i, u, rfl⟩ := spider_vertices_covered k hk p hp x
    exact hreach u.val u rfl i
  letI : Nonempty (SpiderVertex k hk p hp) := ⟨root⟩
  exact ⟨fun x y => (hroot x).symm.trans (hroot y)⟩

/-- The spider has `1+p(k-1)` vertices. -/
theorem spider_vertex_count (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    Fintype.card (SpiderVertex k hk p hp) = 1 + p*(k-1) := by
  have h := Fintype.card_compl_set ({lastTerminal k hk p hp} : Set (ThetaVertex k p))
  simp only [Fintype.card_unique] at h
  change Fintype.card (SpiderVertex k hk p hp) = Fintype.card (ThetaVertex k p) - 1 at h
  rw [theta_vertex_count k hk p] at h
  omega

/-- Deleting the second terminal removes exactly `p` of the `pk` edges. -/
theorem spider_edge_count (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    (spider k hk p hp).edgeFinset.card = p*(k-1) := by
  have h := (theta k hk p).card_edgeFinset_induce_compl_singleton
    (lastTerminal k hk p hp)
  have h' : Nat.card (spider k hk p hp).edgeSet =
      Nat.card ((theta k hk p).deleteIncidenceSet (lastTerminal k hk p hp)).edgeSet := by
    simpa only [spider, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using h
  have hdel := (theta k hk p).card_edgeFinset_deleteIncidenceSet
    (lastTerminal k hk p hp)
  have hdel' : Nat.card ((theta k hk p).deleteIncidenceSet (lastTerminal k hk p hp)).edgeSet =
      (theta k hk p).edgeFinset.card - (theta k hk p).degree (lastTerminal k hk p hp) := by
    simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hdel
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, h', hdel',
    theta_edge_card, lastTerminal_degree k hk p hp]
  rw [Nat.mul_sub_left_distrib]
  simp

/-- The induced spider is a tree, not just a union of paths. -/
theorem spider_isTree (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    (spider k hk p hp).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨spider_connected k hk p hp, ?_⟩
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, spider_edge_count,
    Nat.card_eq_fintype_card, spider_vertex_count]
  omega

/-- A host of minimum degree at least `p(k-1)` has a copy of the spider
rooted at any prescribed vertex. -/
theorem rooted_spider_copy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hmin : ∀ w, p*(k-1) ≤ G.degree w) :
    ∃ f : (spider k hk p hp).Copy G, f (spiderRoot k hk p hp) = z := by
  apply E571ThetaFamilyTreeEmbed.exists_rooted_tree_copy
    (spider k hk p hp) (spider_isTree k hk p hp) (spiderRoot k hk p hp) G z
  intro w
  rw [spider_vertex_count k hk p hp]
  simpa using hmin w

/-- Equivalently, such a host has `p` length-`k-1` paths emanating from
`z` that are pairwise vertex-disjoint away from `z`. -/
theorem exists_rooted_disjoint_branches {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hmin : ∀ w, p*(k-1) ≤ G.degree w) :
    ∃ f : Fin p → Fin k → V,
      (∀ i, f i ⟨0, by omega⟩ = z) ∧
      (∀ i u v, (SimpleGraph.pathGraph k).Adj u v → G.Adj (f i u) (f i v)) ∧
      (∀ i j u v, f i u = f j v ↔ u = v ∧ (u.val = 0 ∨ i = j)) := by
  obtain ⟨g, hg⟩ := rooted_spider_copy G z k hk p hp hmin
  refine ⟨fun i u => g (spiderThread k hk p hp i u), ?_, ?_, ?_⟩
  · intro i
    change g (spiderThread k hk p hp i ⟨0, by omega⟩) = z
    rw [spiderThread_first]
    exact hg
  · intro i u v huv
    exact g.toHom.map_adj (spiderThread_adj k hk p hp i huv)
  · intro i j u v
    constructor
    · intro heq
      exact (spiderThread_eq_iff k hk p hp i j u v).mp (g.injective heq)
    · intro heq
      exact congrArg g ((spiderThread_eq_iff k hk p hp i j u v).mpr heq)

end E571ThetaFamily
