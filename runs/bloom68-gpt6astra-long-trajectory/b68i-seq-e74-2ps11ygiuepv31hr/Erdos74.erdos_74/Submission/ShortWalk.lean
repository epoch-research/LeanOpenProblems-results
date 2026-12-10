import Submission.Basic

/-!
# Short odd walks in graphs covered by finitely many bounded balls

Only nonisolated vertices need to be covered; the ambient vertex type need not
be finite. Deleting finitely many edges preserves the radius bound after adding
the endpoints of the deleted edges to the anchors. Sampling a shortest path at
intervals of `2 * r + 1` then bounds component distances by the number of anchors.
Finally, parity of shortest paths from a root in each component gives a short
odd closed walk whenever the graph is not bipartite.

This file depends only on `Submission.Basic`, not on the other helper files.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}

private theorem shortWalk_left_mem_ends {D : Finset (Sym2 V)} {x y : V}
    (h : s(x, y) ∈ D) : x ∈ ends D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x, y), h,
    Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩

private theorem shortWalk_card_ends_le (D : Finset (Sym2 V)) :
    (ends D).card ≤ 2 * D.card := by
  classical
  unfold ends
  rw [Nat.mul_comm 2]
  apply Finset.card_biUnion_le_card_mul
  intro e _
  rw [Sym2.card_toFinset]
  split_ifs <;> omega

/-- Follow a walk towards its endpoint until the first deleted edge. If such an
edge is encountered, its near endpoint is a new anchor. -/
private theorem walk_to_anchor_after_delete (G : SimpleGraph V) (D : Finset (Sym2 V))
    {x y : V} (p : G.Walk x y) :
    ∃ a, (a = y ∨ a ∈ ends D) ∧
      ∃ q : (G.deleteEdges (D : Set (Sym2 V))).Walk x a, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, Or.inl rfl, .nil, le_rfl⟩
  | @cons x z y h p ih =>
    by_cases he : s(x, z) ∈ D
    · exact ⟨x, Or.inr (shortWalk_left_mem_ends he), .nil, Nat.zero_le _⟩
    · obtain ⟨a, ha, q, hq⟩ := ih
      refine ⟨a, ha, q.cons (by
        simpa only [SimpleGraph.deleteEdges_adj, Finset.mem_coe] using And.intro h he), ?_⟩
      simpa only [Walk.length_cons] using Nat.add_le_add_right hq 1

/-- Adding the endpoints of deleted edges preserves a bounded-radius cover.
The new witnessing walk uses only edges not in `D`. -/
theorem near_subset_near_deleteEdges_ends (G : SimpleGraph V) (S : Set V)
    (D : Finset (Sym2 V)) (r : ℕ) :
    near G S r ⊆ near (G.deleteEdges (D : Set (Sym2 V)))
      (S ∪ (ends D : Set V)) r := by
  rintro x ⟨s, hs, p, hp⟩
  obtain ⟨a, ha, q, hq⟩ := walk_to_anchor_after_delete G D p.reverse
  refine ⟨a, ?_, q.reverse, ?_⟩
  · rcases ha with rfl | ha
    · exact Or.inl hs
    · exact Or.inr ha
  · simpa only [Walk.length_reverse] using hq.trans (by simpa using hp)

/-- A finite radius-`r` cover of the nonisolated vertices bounds distances in
every connected component. Vertices sampled `2 * r + 1` apart on a shortest
path must have distinct anchors. -/
theorem dist_le_of_nonisolated_near (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (hcover : ∀ x y, G.Adj x y → x ∈ near G (S : Set V) r)
    {x y : V} (hxy : G.Reachable x y) :
    G.dist x y ≤ (2 * r + 1) * S.card := by
  classical
  obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
  by_contra hbound
  have hlong : (2 * r + 1) * S.card < p.length := by omega
  let v (i : Fin (S.card + 1)) : V := p.getVert ((2 * r + 1) * i.val)
  have hindex (i : Fin (S.card + 1)) : (2 * r + 1) * i.val < p.length := by
    have hi : i.val ≤ S.card := Nat.le_of_lt_succ i.isLt
    have := Nat.mul_le_mul_left (2 * r + 1) hi
    omega
  have hnear (i : Fin (S.card + 1)) :
      ∃ a ∈ S, ∃ q : G.Walk a (v i), q.length ≤ r :=
    hcover _ _ (p.adj_getVert_succ (hindex i))
  choose a ha q hq using hnear
  have hdist (i : Fin (S.card + 1)) :
      G.dist x (v i) = (2 * r + 1) * i.val := by
    have ht := SimpleGraph.length_eq_dist_of_subwalk hp
      (p.isSubwalk_take ((2 * r + 1) * i.val))
    simpa only [Walk.take_length, Nat.min_eq_left (hindex i).le] using ht.symm
  have hclose (i j : Fin (S.card + 1)) (haij : a i = a j) :
      (2 * r + 1) * j.val ≤ (2 * r + 1) * i.val + 2 * r := by
    have hb := SimpleGraph.dist_le
      (((p.take ((2 * r + 1) * i.val)).append (q i).reverse).append
        ((q j).copy haij.symm rfl))
    simp only [Walk.length_append, Walk.length_reverse, Walk.length_copy,
      Walk.take_length, Nat.min_eq_left (hindex i).le] at hb
    rw [hdist j] at hb
    have hi := hq i
    have hj := hq j
    omega
  have hle (i j : Fin (S.card + 1)) (haij : a i = a j) : i.val ≤ j.val := by
    by_contra hij
    have hgap := Nat.mul_le_mul_left (2 * r + 1)
      (show j.val + 1 ≤ i.val by omega)
    simp only [Nat.mul_add, Nat.mul_one] at hgap
    have hc := hclose j i haij.symm
    omega
  let f : Fin (S.card + 1) → S := fun i => ⟨a i, ha i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have haij : a i = a j := congrArg Subtype.val hij
    exact Fin.ext (le_antisymm (hle i j haij) (hle j i haij.symm))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hc
  omega

/-- A bound on distances within components gives a bound on an odd closed walk
in a nonbipartite graph, without requiring the graph or its components finite. -/
theorem short_odd_loop_of_component_dist_bound (G : SimpleGraph V) (L : ℕ)
    (hdiam : ∀ x y, G.Reachable x y → G.dist x y ≤ L) (hnot : ¬ Bip G) :
    ∃ x, ∃ w : G.Walk x x, Odd w.length ∧ w.length ≤ 2 * L + 1 := by
  classical
  by_contra hnone
  apply hnot
  let root : G.ConnectedComponent → V := fun C => C.nonempty_supp.choose
  have hroot (x : V) : G.Reachable (root (G.connectedComponentMk x)) x :=
    (G.connectedComponentMk x).reachable_of_mem_supp
      (G.connectedComponentMk x).nonempty_supp.choose_spec
      ConnectedComponent.connectedComponentMk_mem
  let c : V → Bool := fun x => decide (Even (G.dist (root (G.connectedComponentMk x)) x))
  refine ⟨c, ?_⟩
  intro x y hxy hcolor
  have hcomp : G.connectedComponentMk x = G.connectedComponentMk y :=
    ConnectedComponent.sound hxy.reachable
  let z := root (G.connectedComponentMk x)
  have hzx : G.Reachable z x := hroot x
  have hzy : G.Reachable z y := hzx.trans hxy.reachable
  obtain ⟨p, hp⟩ := hzx.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hzy.exists_walk_length_eq_dist
  have hpar : Even (G.dist z x) ↔ Even (G.dist z y) := by
    have hc : decide (Even (G.dist z x)) = decide (Even (G.dist z y)) := by
      simpa only [c, ← hcomp] using hcolor
    exact decide_eq_decide.mp hc
  let w : G.Walk z z := (p.concat hxy).append q.reverse
  have hwlen : w.length = G.dist z x + G.dist z y + 1 := by
    simp only [w, Walk.length_append, Walk.length_concat, Walk.length_reverse, hp, hq]
    omega
  have hodd : Odd w.length := by
    rw [hwlen]
    exact (Nat.even_add.mpr hpar).add_one
  have hlen : w.length ≤ 2 * L + 1 := by
    have hx := hdiam z x hzx
    have hy := hdiam z y hzy
    omega
  exact hnone ⟨z, w, hodd, hlen⟩

/-- Short odd closed walks for a finite cover of the nonisolated vertices. -/
theorem short_odd_loop_of_nonisolated_near (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (hcover : ∀ x y, G.Adj x y → x ∈ near G (S : Set V) r) (hnot : ¬ Bip G) :
    ∃ x, ∃ w : G.Walk x x,
      Odd w.length ∧ w.length ≤ 2 * ((2 * r + 1) * S.card) + 1 :=
  short_odd_loop_of_component_dist_bound G ((2 * r + 1) * S.card)
    (fun _ _ hxy => dist_le_of_nonisolated_near G S r hcover hxy) hnot

/-- The bounded-radius certificate building block. Isolated ambient vertices
are harmless, and neither finiteness of `V` nor connectivity is assumed.
The witnessing walk lives in the edge-deleted graph itself. -/
theorem short_odd_loop_after_delete (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (D : Finset (Sym2 V))
    (hcover : ∀ x y, G.Adj x y → x ∈ near G (S : Set V) r)
    (hnot : ¬ BipOff G D) :
    ∃ x, ∃ w : (G.deleteEdges (D : Set (Sym2 V))).Walk x x,
      Odd w.length ∧ w.length ≤ 4 * (r + 1) * (S.card + 2 * D.card + 1) + 1 := by
  classical
  let A : Finset V := S ∪ ends D
  have hA : A.card ≤ S.card + 2 * D.card :=
    (Finset.card_union_le S (ends D)).trans
      (Nat.add_le_add_left (shortWalk_card_ends_le D) S.card)
  have hcover' : ∀ x y, (G.deleteEdges (D : Set (Sym2 V))).Adj x y →
      x ∈ near (G.deleteEdges (D : Set (Sym2 V))) (A : Set V) r := by
    intro x y hxy
    have hx := near_subset_near_deleteEdges_ends G (S : Set V) D r (hcover x y hxy.1)
    simpa only [A, Finset.coe_union] using hx
  obtain ⟨x, w, hodd, hlen⟩ := short_odd_loop_of_nonisolated_near
    (G.deleteEdges (D : Set (Sym2 V))) A r hcover' hnot
  refine ⟨x, w, hodd, hlen.trans ?_⟩
  have hm := Nat.mul_le_mul_left (2 * (2 * r + 1)) hA
  nlinarith

end E74
