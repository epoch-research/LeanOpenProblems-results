import Submission.PLBase

/-! Scheduling edge transfers to obtain a path family with at most three ends at each vertex. -/

namespace Erdos184.PL

open SimpleGraph
open scoped BigOperators

universe u

section

variable {V : Type u} [Fintype V]

open scoped Classical in
/-- In the induction, an isolated vertex has both ends of its original singleton available. -/
private def Scheduled (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (F : Fin n → List V), (∀ i, valid (F i)) ∧ sumEdges F = G.edgeFinset.val ∧
    ∀ x : V, 2 ≤ (sumEnds F).count x ∧ (sumEnds F).count x ≤ 3 ∧
      (G.IsIsolated x → (sumEnds F).count x = 2)

open scoped Classical in
private theorem scheduled_empty (G : SimpleGraph V) (hG : G.edgeFinset = ∅) : Scheduled G := by
  let e := (Fintype.equivFin V).symm
  let F (i : Fin (Fintype.card V)) := [e i]
  refine ⟨_, F, fun i => by simp [F, valid], ?_, ?_⟩
  · simp only [F, sumEdges, ledges, Finset.sum_const_zero]
    exact (congrArg Finset.val hG).symm
  · intro x
    have h : (sumEnds F).count x = 2 := by
      rw [sumEnds, show (∑ i, lends (F i)) = ∑ v : V, lends [v] from
        e.sum_comp (fun v => lends [v]), Multiset.count_sum']
      simp only [show ∀ v : V, lends [v] = {v} + {v} from fun _ => rfl,
        Multiset.count_add, Multiset.count_singleton, Finset.sum_add_distrib]
      simp
    simp [h]

omit [Fintype V] in
/-- Adding a two-letter word uses one new end at each of its two vertices. -/
private theorem append_edge_word {n : ℕ} (F : Fin n → List V) (hF : ∀ i, valid (F i))
    (x y : V) (hxy : x ≠ y) :
    ∃ F' : Fin (n + 1) → List V, (∀ i, valid (F' i)) ∧
      sumEdges F' = sumEdges F + {s(x,y)} ∧ sumEnds F' = sumEnds F + {x} + {y} := by
  let F' : Fin (n + 1) → List V := Fin.cons [y, x] F
  refine ⟨F', ?_, ?_, ?_⟩
  · intro i
    exact Fin.cases (by simp [F', valid, hxy.symm]) (fun j => by simpa [F'] using hF j) i
  · simp [F', sumEdges, Fin.sum_univ_succ, ledges, add_comm, show s(y,x) = s(x,y) from Sym2.eq_swap]
  · simp only [F', sumEnds, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [show lends [y, x] = {y} + {x} from rfl]
    ac_rfl

omit [Fintype V] in
/-- If every vertex initially has at least two ends, donating one leaves it with a positive count. -/
private theorem mem_of_cursor [DecidableEq V] {t t₀ : Multiset V} {start cur : V}
    (hl : ∀ z, 2 ≤ t₀.count z) (hcur : t + {start} = t₀ + {cur}) (z : V) : z ∈ t := by
  apply Multiset.count_pos.mp
  have h := congrArg (Multiset.count z) hcur
  simp only [Multiset.count_add, Multiset.count_singleton] at h
  have := hl z
  split_ifs at h <;> omega

omit [Fintype V] in
/-- Move the distinguished extra end from `cur` to `next`. -/
private theorem advance_cursor {t t' t₀ : Multiset V} {start cur next : V}
    (hcur : t + {start} = t₀ + {cur}) (hm : t' + {cur} = t + {next}) :
    t' + {start} = t₀ + {next} := by
  apply add_right_cancel (b := ({cur} : Multiset V))
  calc
    (t' + {start}) + {cur} = (t' + {cur}) + {start} := by ac_rfl
    _ = (t + {start}) + {next} := by rw [hm]; ac_rfl
    _ = (t₀ + {next}) + {cur} := by rw [hcur]; ac_rfl

open scoped Classical in
/-- Deleting a nonempty set of distinct graph edges decreases the induction measure,
and the deleted edges account exactly for the difference of the two edge multisets. -/
private theorem deletion (G H : SimpleGraph V) (D : Finset (Sym2 V))
    (hH : H = G.deleteEdges D) (hD : D ⊆ G.edgeFinset) (hne : D.Nonempty) :
    H.edgeFinset.card < G.edgeFinset.card ∧ H.edgeFinset.val + D.val = G.edgeFinset.val := by
  have hfin : H.edgeFinset = G.edgeFinset \ D := by
    ext e
    simp only [Finset.mem_sdiff, mem_edgeFinset]
    rw [hH, edgeSet_deleteEdges]; rfl
  rw [hfin, Finset.sdiff_val]
  exact ⟨Finset.card_lt_card (Finset.sdiff_ssubset hD hne),
    tsub_add_cancel_of_le (Finset.val_le_iff.mpr hD)⟩

open scoped Classical in
/-- Insert the remaining edges of a walk. `E` accounts for both the edges already inserted
and those remaining; `t₀` is the multiset of ends before the traversal started. -/
private theorem transfer_walk (hT : TransferProperty.{u}) {G : SimpleGraph V}
    {start cur stop : V} (p : G.Walk cur stop) {E : Multiset (Sym2 V)} (hE : E.Nodup)
    {t₀ : Multiset V} (hl : ∀ z, 2 ≤ t₀.count z) {n : ℕ} (F : Fin n → List V)
    (hF : ∀ i, valid (F i)) (he : sumEdges F + (p.edges : Multiset (Sym2 V)) = E)
    (ht : sumEnds F + {start} = t₀ + {cur}) :
    ∃ F' : Fin n → List V, (∀ i, valid (F' i)) ∧ sumEdges F' = E ∧
      sumEnds F' + {start} = t₀ + {stop} := by
  induction p generalizing F with
  | nil => exact ⟨F, hF, by simpa using he, ht⟩
  | @cons cur next stop hcn p ih =>
    rw [Walk.edges_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, ← add_assoc] at he
    have hn : (sumEdges F + {s(cur,next)}).Nodup := (Multiset.nodup_add.mp (he ▸ hE)).1
    rw [add_comm, Multiset.singleton_add, Multiset.nodup_cons] at hn
    have hswap : s(next,cur) = s(cur,next) := Sym2.eq_swap
    obtain ⟨F', hF', he', ht'⟩ := hT F next cur hcn.ne.symm hF hn.2 (hswap ▸ hn.1)
      (mem_of_cursor hl ht)
    refine ih F' hF' ?_ (advance_cursor ht ht')
    rwa [he', hswap]

open scoped Classical in
/-- Removing a cycle makes the graph smaller. Its edges can all be restored without
changing any end count, because the cursor returns to its starting vertex. -/
private theorem scheduled_cycle (hT : TransferProperty.{u}) (G : SimpleGraph V) {v : V}
    (c : G.Walk v v) (hc : c.IsCycle)
    (ih : ∀ H : SimpleGraph V, H.edgeFinset.card < G.edgeFinset.card → Scheduled H) :
    Scheduled G := by
  let D := hc.isTrail.edgesFinset
  have hD : D ⊆ G.edgeFinset := fun _ he => mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hne : D.Nonempty := c.edges.exists_mem_of_ne_nil (Walk.edges_eq_nil.not.mpr hc.not_nil)
  let H := G.deleteEdges D
  obtain ⟨hlt, hrest⟩ := deletion G H D rfl hD hne
  obtain ⟨n, F, hF, he, hcF⟩ := ih H hlt
  have hall : sumEdges F + (c.edges : Multiset (Sym2 V)) = G.edgeFinset.val := by
    rw [he]; exact hrest
  obtain ⟨F', hF', he', ht'⟩ := transfer_walk hT (start := v) c G.edgeFinset.nodup
    (t₀ := sumEnds F) (fun z => (hcF z).1) F hF hall rfl
  refine ⟨n, F', hF', he', ?_⟩
  rw [add_right_cancel ht']
  intro z
  exact ⟨(hcF z).1, (hcF z).2.1, fun hz => (hcF z).2.2 fun w hw => hz w (G.deleteEdges_le D hw)⟩

/-- In a forest with an edge, take a degree-one vertex in the component of that edge.
Every neighbor in the ambient graph is in this same component. -/
private theorem leaf_of_forest (G : SimpleGraph V) (hn : G ≠ ⊥) (ha : G.IsAcyclic) :
    ∃ x y, G.Adj x y ∧ ∀ z, G.Adj x z → z = y := by
  classical
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hn
  let C := G.connectedComponentMk a
  have haC : a ∈ C := rfl
  have hbC : b ∈ C := C.mem_supp_of_adj_mem_supp haC hab
  let : Nontrivial C := ⟨⟨⟨a, haC⟩, ⟨b, hbC⟩, fun h => hab.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨x, hx⟩ := (ha.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  obtain ⟨y, hxy, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  refine ⟨x.val, y.val, hxy, fun z hz => ?_⟩
  let z' : C := ⟨z, C.mem_supp_of_adj_mem_supp x.property hz⟩
  exact congrArg Subtype.val (huniq z' hz)

open scoped Classical in
/-- Restore the edge at a leaf. Its neighbor either donates its third end,
or contributes a new end via a fresh two-letter word. -/
private theorem scheduled_leaf (hT : TransferProperty.{u}) (G : SimpleGraph V) {x y : V}
    (hxy : G.Adj x y) (huniq : ∀ z, G.Adj x z → z = y)
    (ih : ∀ H : SimpleGraph V, H.edgeFinset.card < G.edgeFinset.card → Scheduled H) :
    Scheduled G := by
  let D : Finset (Sym2 V) := {s(x,y)}
  have hD : D ⊆ G.edgeFinset := Finset.singleton_subset_iff.mpr (mem_edgeFinset.mpr hxy)
  let H := G.deleteEdges D
  have hxI : H.IsIsolated x := by
    intro z hz
    obtain ⟨haz, hmiss⟩ := deleteEdges_adj.mp hz
    exact hmiss (by simp [D, huniq z haz])
  obtain ⟨hlt, hrest⟩ := deletion G H D rfl hD (Finset.singleton_nonempty _)
  obtain ⟨n, F, hF, he, hcF⟩ := ih H hlt
  have hx := (hcF x).2.2 hxI
  have hall : sumEdges F + {s(x,y)} = G.edgeFinset.val := by
    rw [he]; exact hrest
  obtain ⟨k, Q, hQ, heQ, htQ⟩ : ∃ (k : ℕ) (Q : Fin k → List V),
      (∀ i, valid (Q i)) ∧ sumEdges Q = G.edgeFinset.val ∧
      (((sumEnds F).count y = 2 ∧ sumEnds Q = sumEnds F + {x} + {y}) ∨
       ((sumEnds F).count y = 3 ∧ sumEnds Q + {y} = sumEnds F + {x})) := by
    by_cases hy : (sumEnds F).count y = 2
    · obtain ⟨Q, hQ, heQ, htQ⟩ := append_edge_word F hF x y hxy.ne
      exact ⟨_, Q, hQ, heQ.trans hall, Or.inl ⟨hy, htQ⟩⟩
    · have hy' : (sumEnds F).count y = 3 := by
        have := (hcF y).1; have := (hcF y).2.1; omega
      have hn : (sumEdges F + {s(x,y)}).Nodup := hall ▸ G.edgeFinset.nodup
      rw [add_comm, Multiset.singleton_add, Multiset.nodup_cons] at hn
      obtain ⟨Q, hQ, heQ, htQ⟩ := hT F x y hxy.ne hF hn.2 hn.1
        (fun z => Multiset.count_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hcF z).1))
      exact ⟨_, Q, hQ, heQ.trans hall, Or.inr ⟨hy', htQ⟩⟩
  refine ⟨k, Q, hQ, heQ, fun z => ?_⟩
  obtain ⟨hzlo, hzhi, hIz⟩ := hcF z
  have hIz' (hz : G.IsIsolated z) : (sumEnds F).count z = 2 :=
    hIz fun w hw => hz w (G.deleteEdges_le D hw)
  have hIx : ¬ G.IsIsolated x := fun h => h y hxy
  have hIy : ¬ G.IsIsolated y := fun h => h x hxy.symm
  have hne := hxy.ne
  rcases htQ with ⟨hy, ht⟩ | ⟨hy, ht⟩ <;>
    have hc := congrArg (Multiset.count z) ht <;>
    simp only [Multiset.count_add, Multiset.count_singleton] at hc <;>
    split_ifs at hc <;> grind

private theorem scheduled (hT : TransferProperty.{u}) (G : SimpleGraph V) : Scheduled G := by
  classical
  induction hcard : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h k ih =>
    have smaller (H : SimpleGraph V) (hlt : H.edgeFinset.card < G.edgeFinset.card) :
        Scheduled H := ih _ (hcard ▸ hlt) H rfl
    by_cases hbot : G = ⊥
    · exact scheduled_empty G (edgeFinset_eq_empty.mpr hbot)
    by_cases ha : G.IsAcyclic
    · obtain ⟨x, y, hxy, huniq⟩ := leaf_of_forest G hbot ha
      exact scheduled_leaf hT G hxy huniq smaller
    · unfold IsAcyclic at ha
      push Not at ha
      obtain ⟨v, c, hc⟩ := ha
      exact scheduled_cycle hT G c hc smaller

end

open scoped Classical in
/-- A one-edge transfer operation suffices to schedule all edges of any finite simple graph,
using at most three ends at each vertex. -/
theorem exists_family_of_transfer (hT : TransferProperty.{u}) {V : Type u} [Fintype V]
    (G : SimpleGraph V) :
    ∃ (n : ℕ) (F : Fin n → List V), (∀ i, valid (F i)) ∧ sumEdges F = G.edgeFinset.val ∧
      (∀ x : V, (sumEnds F).count x ≤ 3) := by
  obtain ⟨n, F, hF, he, hc⟩ := scheduled hT G
  exact ⟨n, F, hF, he, fun x => (hc x).2.1⟩

end Erdos184.PL
