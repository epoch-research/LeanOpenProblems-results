import Submission.E184.GatewayBank

/-! # Concatenating client paths and relay connections inside a single cycle -/

namespace Erdos184.EG
open Erdos184.Router SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The vertex `v` is the common endpoint and need only be listed once. -/
theorem pathEdges_append_cons (l : List V) (v : V) (t : List V) :
    pathEdges (l ++ v :: t) = pathEdges (l ++ [v]) ∪ pathEdges (v :: t) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simpa only [List.cons_append, pathEdges_cons_cons, Finset.insert_union] using congrArg (insert s(a,b)) ih

/-- Flatten a sequence of nonempty blocks. -/
def blocks {n : ℕ} (a : Fin n → V) (t : Fin n → List V) : List V :=
  (List.ofFn (fun i ↦ a i :: t i)).flatten

private def after {n : ℕ} (a : Fin n → V) (z : V) (i : Fin n) : V :=
  if h : i.val + 1 < n then a ⟨i.val + 1, h⟩ else z

omit [DecidableEq V] in
private theorem after_succ {n : ℕ} (a : Fin (n+1) → V) (z : V) (i : Fin n) :
    after a z i.succ = after (a ∘ Fin.succ) z i := by
  by_cases h : i.val + 1 < n <;> simp [after, h]

private theorem biUnion_fin_succ {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin (n+1) → Finset α) :
    Finset.univ.biUnion f = f 0 ∪ Finset.univ.biUnion (f ∘ Fin.succ) := by
  ext x; simp [Fin.exists_fin_succ]

omit [DecidableEq V] in
private theorem blocks_succ {n : ℕ} (a : Fin (n+1) → V) (t : Fin (n+1) → List V) :
    blocks a t = (a 0 :: t 0) ++ blocks (a ∘ Fin.succ) (t ∘ Fin.succ) := by
  unfold blocks
  rw [List.ofFn_succ, List.flatten_cons]; rfl

private theorem blocks_append_card_edges {n : ℕ} (a : Fin n → V) (t : Fin n → List V) (z : V) :
    pathEdges (blocks a t ++ [z]) = Finset.univ.biUnion fun i ↦ pathEdges ((a i :: t i) ++ [after a z i]) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [biUnion_fin_succ, blocks_succ, List.append_assoc]
    have head : ∃ rest, blocks (a ∘ Fin.succ) (t ∘ Fin.succ) ++ [z] = after a z 0 :: rest := by
      cases n with
      | zero => simp [blocks, after]
      | succ m => rw [blocks_succ]; simp [after, List.cons_append]
    calc
      _ = pathEdges ((a 0 :: t 0) ++ [after a z 0]) ∪
          pathEdges (blocks (a ∘ Fin.succ) (t ∘ Fin.succ) ++ [z]) := by
            obtain ⟨rest, h⟩ := head
            rw [h, pathEdges_append_cons]
      _ = _ := by simp only [ih, Function.comp_def, after_succ]

/-- Exactly one edge to the next head per block, including the wraparound edge. -/
theorem cycleEdges_blocks {n : ℕ} (a : Fin (n+1) → V) (t : Fin (n+1) → List V) :
    cycleEdges (blocks a t) = Finset.univ.biUnion fun i ↦ pathEdges ((a i :: t i) ++ [a (i+1)]) := by
  have he : cycleEdges (blocks a t) = pathEdges (blocks a t ++ [a 0]) := by
    rw [blocks_succ]; rfl
  rw [he, blocks_append_card_edges]
  congr 1
  funext i
  have ha : after a (a 0) i = a (i + 1) := by
    unfold after
    split_ifs with h
    · congr 1; apply Fin.ext; simpa using (Fin.val_add_one_of_lt' h).symm
    · congr 1; apply Fin.ext; simp [show i = Fin.last n by apply Fin.ext; simp; omega]
  rw [ha]

omit [DecidableEq V] in
private theorem blocks_nodup {n : ℕ} (a : Fin n → V) (t : Fin n → List V)
    (h : ∀ i, (a i :: t i).Nodup)
    (hd : ∀ i j, i ≠ j → List.Disjoint (a i :: t i) (a j :: t j)) : (blocks a t).Nodup := by
  apply List.nodup_flatten.mpr
  refine ⟨?_, List.pairwise_ofFn.mpr fun i j hij ↦ hd _ _ hij.ne⟩
  intro l hl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  exact h i

variable {G : SimpleGraph V}

/-- A connector between distinct clients has a nonempty interior consisting
only of relays. In particular, even a one-edge client path closes to a cycle
of length at least three. -/
theorem link_body {x y : V} {p : G.Walk x y} {R B : Finset V} {F : ESet V} {L : ℕ}
    (h : Link R B F L p) (hx : x ∉ R) (hy : y ∉ R) (hne : x ≠ y) :
    ∃ m : List V, p.support = (x :: m) ++ [y] ∧ m.Nodup ∧
      (∀ v ∈ m, v ∈ relayVertices R p) ∧ m ≠ [] := by
  have form : ∃ m, p.support = (x :: m) ++ [y] := by
    cases p with
    | nil => exact False.elim (hne rfl)
    | cons a q =>
      refine ⟨q.support.dropLast, ?_⟩
      have ht := List.dropLast_concat_getLast q.support_ne_nil
      rw [Walk.getLast_support] at ht
      exact congrArg (List.cons _) ht.symm
  obtain ⟨m, hm⟩ := form
  have hh := h.simple.support_nodup
  rw [hm, List.nodup_append'] at hh
  have hxm := List.nodup_cons.mp hh.1
  refine ⟨m, hm, hxm.2, ?_, ?_⟩
  · intro v hv
    have hvp : v ∈ p.support := hm ▸ List.mem_append_left _ (List.mem_cons_of_mem _ hv)
    apply Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hvp, ?_⟩
    rcases h.inside v hvp with rfl | rfl | hr
    · exact False.elim (hxm.1 hv)
    · exact False.elim (hh.2.2 (List.mem_cons_of_mem _ hv) (List.mem_singleton_self _))
    · exact (Finset.mem_sdiff.mp hr).1
  · rintro rfl
    have he : s(x,y) ∈ p.edges.toFinset := by rw [← pathEdges_walk_support, hm]; simp
    obtain ⟨_, v, hv, hve⟩ := h.edge _ (List.mem_toFinset.mp he)
    have hvR := (Finset.mem_sdiff.mp hv).1
    exact (Sym2.mem_iff.mp hve).elim (fun hvx ↦ hx (hvx ▸ hvR)) (fun hvy ↦ hy (hvy ▸ hvR))

/-- Close a nonempty cyclically ordered batch of client paths. The exact
undirected edge set is the union of the base edges and all connector edges. -/
theorem isPiece_splice {n L : ℕ} {R B : Finset V} {F : ESet V}
    (a z : Fin (n+1) → V) (m : Fin (n+1) → List V)
    (q : ∀ i, G.Walk (z i) (a (i+1)))
    (hn : ∀ i, ((a i :: m i) ++ [z i]).Nodup)
    (hoff : ∀ i, ∀ v ∈ (a i :: m i) ++ [z i], v ∉ R)
    (hbase : ∀ i j, i ≠ j → List.Disjoint ((a i :: m i) ++ [z i]) ((a j :: m j) ++ [z j]))
    (hlink : ∀ i, Link R B F L (q i))
    (hrelay : ∀ i j, i ≠ j → Disjoint (relayVertices R (q i)) (relayVertices R (q j))) :
    IsPiece (Finset.univ.biUnion fun i ↦ pathEdges ((a i :: m i) ++ [z i]) ∪ (q i).edges.toFinset) := by
  let l (i : Fin (n+1)) := (a i :: m i) ++ [z i]
  have hs i : a i ∈ l i := by simp [l]
  have ht i : z i ∈ l i := by simp [l]
  have ne i : z i ≠ a (i+1) := by
    intro he
    by_cases hi : i = i+1
    · rw [← hi] at he
      exact (List.nodup_append'.mp (hn i)).2.2 (List.mem_cons_self ..) (by simp [he])
    · exact hbase _ _ hi (ht i) (show z i ∈ l (i+1) by rw [he]; exact hs (i+1))
  choose u hu hnu hru hpu using fun i ↦ link_body (hlink i) (hoff i _ (ht i))
    (hoff (i+1) _ (hs (i+1))) (ne i)
  let t (i : Fin (n+1)) := m i ++ z i :: u i
  have heq i : a i :: t i = l i ++ u i := by simp [t, l]
  have hur i v (hv : v ∈ u i) : v ∈ R := (Finset.mem_inter.mp (hru i v hv)).2
  refine Or.inr ⟨blocks a t, blocks_nodup a t ?_ ?_, ?_, ?_⟩
  · intro i
    rw [heq, List.nodup_append']
    exact ⟨hn i, hnu i, fun _ hv hvi ↦ hoff i _ hv (hur i _ hvi)⟩
  · intro i j hne v hi hj
    rw [heq, List.mem_append] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hbase _ _ hne hi hj
    · exact hoff i _ hi (hur _ _ hj)
    · exact hoff j _ hj (hur _ _ hi)
    · exact Finset.disjoint_left.mp (hrelay _ _ hne) (hru _ _ hi) (hru _ _ hj)
  · rw [blocks_succ, heq]
    have hpos := List.length_pos_iff.mpr (hpu 0)
    simp only [l, List.length_append, List.length_cons, List.length_nil] at *
    omega
  · rw [cycleEdges_blocks]
    congr 1
    funext i
    calc
      _ = pathEdges (l i) ∪ pathEdges (z i :: (u i ++ [a (i+1)])) := by
        rw [← pathEdges_walk_support, hu]; rfl
      _ = _ := by
        simpa [t, l, List.append_assoc] using
          (pathEdges_append_cons (a i :: m i) (z i) (u i ++ [a (i+1)])).symm

end Erdos184.EG
