import FormalConjecturesUtil

/-! # Stitching cyclic sequences of paths into simple cycles

The vertices on each item can be arbitrary: in particular an item may be a single edge or a
2-edge path. Each connector joins the end of an item to the start of its successor.
-/
namespace Erdos184.Stitch
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Concatenation of a sequence of walks, with endpoints in `a`. -/
def chain : {n : ℕ} → (a : Fin (n+1) → V) →
    ((i : Fin n) → G.Walk (a i.castSucc) (a i.succ)) → G.Walk (a 0) (a (Fin.last n))
  | 0, _, _ => .nil
  | n+1, a, p => (p 0).append (chain (fun j : Fin (n+1) => a j.succ) (fun j => p j.succ))

section Chain
variable {n : ℕ} (a : Fin (n+1) → V) (p : (i : Fin n) → G.Walk (a i.castSucc) (a i.succ))

lemma length_chain : (chain a p).length = ∑ i, (p i).length := by
  induction n with
  | zero => simp [chain]
  | succ n ih => unfold chain
                 erw [Walk.length_append, ih, Fin.sum_univ_succ]
                 rfl

lemma mem_edges_chain (e : Sym2 V) : e ∈ (chain a p).edges ↔ ∃ i, e ∈ (p i).edges := by
  induction n with
  | zero => simp [chain]
  | succ n ih => unfold chain
                 erw [Walk.edges_append, List.mem_append, ih, Fin.exists_fin_succ]
                 rfl

lemma mem_tail_chain (x : V) : x ∈ (chain a p).support.tail ↔ ∃ i, x ∈ (p i).support.tail := by
  induction n with
  | zero => simp [chain]
  | succ n ih => unfold chain
                 erw [Walk.tail_support_append, List.mem_append, ih, Fin.exists_fin_succ]
                 rfl

lemma tail_nodup_chain (hp : ∀ i, (p i).support.tail.Nodup)
    (hd : Pairwise fun i j => (p i).support.tail.Disjoint (p j).support.tail) :
    (chain a p).support.tail.Nodup := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    erw [chain, Walk.tail_support_append, List.nodup_append']
    refine ⟨hp 0, ih _ _ (fun i => hp i.succ) (fun i j hij => hd (Fin.succ_injective _ |>.ne hij)), ?_⟩
    intro x hx hxr
    obtain ⟨j, hj⟩ := (mem_tail_chain _ _ _).mp hxr
    exact hd (Fin.succ_ne_zero j).symm hx hj
end Chain

lemma cycle_of_tail_nodup {a : V} {P : G.Walk a a} (hn : P.support.tail.Nodup)
    (hl : 3 ≤ P.length) : P.IsCycle := by
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hl⟩
  rw [P.support_tail_of_not_nil (by intro h; simp [h.length_eq_zero] at hl)]
  exact hn

/-- The exact cyclic stitching statement: half-open path supports must be pairwise disjoint.
This form also permits an individual segment to itself be a closed walk. -/
theorem stitch_segments {n : ℕ} (a : Fin (n+1) → V)
    (p : (i : Fin (n+1)) → G.Walk (a i) (a (finRotate _ i)))
    (hp : ∀ i, (p i).support.tail.Nodup)
    (hd : Pairwise fun i j => (p i).support.tail.Disjoint (p j).support.tail)
    (hl : 3 ≤ ∑ i, (p i).length) :
    ∃ c : G.Walk (a 0) (a 0), c.IsCycle ∧ (∀ e, e ∈ c.edges ↔ ∃ i, e ∈ (p i).edges) ∧
      c.length = ∑ i, (p i).length := by
  let z : Fin ((n+1)+1) → V := @Fin.snoc _ (fun _ => V) a (a 0)
  have hz (i : Fin (n+1)) : z i.castSucc = a i := Fin.snoc_castSucc ..
  have hz' (i : Fin (n+1)) : a (finRotate _ i) = z i.succ := by
    induction i using Fin.lastCases with
    | last => simp [z]
    | cast i =>
      have h : (finRotate (n+1)) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [h]
      exact (hz i.succ).symm
  let p' := fun i : Fin (n+1) => (p i).copy (hz i).symm (hz' i)
  have h0 : z 0 = a 0 := hz 0
  have h1 : z (Fin.last (n+1)) = a 0 := Fin.snoc_last ..
  let c := (chain z p').copy h0 h1
  have hcL : c.length = ∑ i, (p i).length := by simp [c, p', length_chain]
  refine ⟨c, cycle_of_tail_nodup ?_ (hcL ▸ hl), ?_, hcL⟩
  · dsimp only [c]; rw [Walk.support_copy]
    apply tail_nodup_chain
    · simpa [p'] using hp
    · simpa [p'] using hd
  · intro e; simp [c, mem_edges_chain, p']

/-- Interior vertices of a route, excluding both endpoints. -/
def inside {u v : V} (p : G.Walk u v) : Set V := {x | x ∈ p.support ∧ x ≠ u ∧ x ≠ v}

lemma start_ne_of_mem_tail {u v x : V} {p : G.Walk u v} (hp : p.IsPath)
    (hx : x ∈ p.support.tail) : x ≠ u := by
  intro h; subst x
  exact ((p.cons_tail_support ▸ hp.support_nodup : (u :: p.support.tail).Nodup).notMem hx)

/-- Independently routed pieces close to a simple cycle. The `item` walks are real paths in one
matching/bin; they need not be edges. `route i` joins the end of item `i` to the start of
item `i+1` modulo the number of items. Route interiors must avoid every item and one another.
The last length condition excludes trying to use the same edge twice in a bin of size one.
The edge description is exact, not just a containment. -/
theorem stitch {n : ℕ} (a b : Fin (n+1) → V)
    (item : ∀ i, G.Walk (a i) (b i)) (route : ∀ i, G.Walk (b i) (a (finRotate _ i)))
    (hp : ∀ i, (item i).IsPath) (hq : ∀ i, (route i).IsPath)
    (hitems : Pairwise fun i j => (item i).support.Disjoint (item j).support)
    (havoid : ∀ i j, ∀ x ∈ inside (route i), x ∉ (item j).support)
    (hroutes : Pairwise fun i j => Disjoint (inside (route i)) (inside (route j)))
    (hl : 3 ≤ ∑ i, ((item i).length + (route i).length)) :
    ∃ c : G.Walk (a 0) (a 0), c.IsCycle ∧
      (∀ e, e ∈ c.edges ↔ ∃ i, e ∈ (item i).edges ∨ e ∈ (route i).edges) ∧
      c.length = ∑ i, ((item i).length + (route i).length) := by
  classical
  let nx := finRotate (n+1)
  have htail {i : Fin (n+1)} {x : V} (hx : x ∈ (route i).support.tail) :
      x = a (nx i) ∨ x ∈ inside (route i) := by
    by_cases h : x = a (nx i)
    · exact Or.inl h
    · exact Or.inr ⟨List.mem_of_mem_tail hx, start_ne_of_mem_tail (hq i) hx, h⟩
  have ha_dis {i j : Fin (n+1)} (hij : i ≠ j) : a i ≠ a j := by
    intro ha
    exact hitems hij (item i).start_mem_support (ha.symm ▸ (item j).start_mem_support)
  have hiq (i j : Fin (n+1)) : (item i).support.tail.Disjoint (route j).support.tail := by
    intro x hx hy
    cases htail hy with
    | inl ha =>
      subst x
      by_cases h : i = nx j
      · subst i; exact start_ne_of_mem_tail (hp _) hx rfl
      · exact hitems h (List.mem_of_mem_tail hx) (item _).start_mem_support
    | inr hx' => exact havoid _ _ _ hx' (List.mem_of_mem_tail hx)
  have hqq {i j : Fin (n+1)} (hne : i ≠ j) :
      (route i).support.tail.Disjoint (route j).support.tail := by
    intro x hi hj
    rcases htail hi with hei | hbi <;> rcases htail hj with hej | hbj
    · exact ha_dis (nx.injective.ne hne) (hei.symm.trans hej)
    · exact havoid j (nx i) x hbj (by rw [hei]; exact (item _).start_mem_support)
    · exact havoid i (nx j) x hbi (by rw [hej]; exact (item _).start_mem_support)
    · exact Set.disjoint_left.mp (hroutes hne) hbi hbj
  let both := fun i => (item i).append (route i)
  suffices H : ∃ c : G.Walk (a 0) (a 0), c.IsCycle ∧
      (∀ e, e ∈ c.edges ↔ ∃ i, e ∈ (both i).edges) ∧ c.length = ∑ i, (both i).length by
    simpa [both] using H
  refine stitch_segments _ _ ?_ ?_ ?_
  · intro i
    rw [Walk.tail_support_append, List.nodup_append']
    exact ⟨(hp i).support_nodup.tail, (hq i).support_nodup.tail, hiq i i⟩
  · intro i j hij
    simp only [both, Walk.tail_support_append, List.disjoint_append_left, List.disjoint_append_right]
    exact ⟨⟨(fun _ hi hj => hitems hij (List.mem_of_mem_tail hi) (List.mem_of_mem_tail hj)), (hiq j i).symm⟩,
      hiq i j, hqq hij⟩
  · simpa [both]

/-- Closing a single long path using a new route which is edge-disjoint and internally avoids
that path. In particular a one-edge path is allowed. -/
lemma close_pair {u v : V} {p : G.Walk u v} {q : G.Walk v u} (huv : u ≠ v)
    (hp : p.IsPath) (hq : q.IsPath) (he : p.edges.Disjoint q.edges)
    (ha : ∀ x ∈ inside q, x ∉ p.support) : (p.append q).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_append, Walk.tail_support_append, List.nodup_append']
  refine ⟨⟨hp.isTrail, hq.isTrail, he⟩, ?_, hp.support_nodup.tail, hq.support_nodup.tail, ?_⟩
  · intro h
    have hnil : (p.append q).Nil := h ▸ .nil
    exact huv (Walk.nil_append_iff.mp hnil).1.eq
  · intro x hx hy
    exact ha x ⟨List.mem_of_mem_tail hy, start_ne_of_mem_tail hq hy, start_ne_of_mem_tail hp hx⟩
      (List.mem_of_mem_tail hx)

end Erdos184.Stitch
