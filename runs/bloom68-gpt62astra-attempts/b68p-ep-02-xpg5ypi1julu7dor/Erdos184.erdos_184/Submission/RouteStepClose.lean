import Submission.RouteStepPay

/-! Purchases of a whole suffix. In a bypass the middle vertex of the first
rod is absent from the cycle, so both of its edges can be added as singles. -/
namespace EG.Route.Chain
open Finset
open scoped Classical

variable {P : Finset Rod} {opts : ℕ → Finset ℕ}

private theorem closed_edges (a : ℕ) (c : Chain) :
    cycleEdges a c.nodes = insert s(c.first.entry,a) (insert s(c.last.exit,a) c.pathEdges) := by
  calc
    cycleEdges a c.nodes = insert s(a,c.first.entry) (links (c.nodes ++ [a])).toFinset := by
      simp only [cycleEdges, nodes, List.cons_append, links, List.toFinset_cons]
    _ = _ := by rw [end_edges, Sym2.eq_swap (a := a) (b := c.first.entry)]

/-- A new connector between the two tips closes the entire open chain. -/
theorem buy_close (g : Geometry P opts) {c : Chain} (h : c.Valid P opts) {a : ℕ}
    (h₁ : a ∈ opts c.first.entry) (h₂ : a ∈ opts c.last.exit) (hf : a ∉ c.blues) :
    Bought c.rods opts 1 := by
  have fresh := fresh_node g h (sub h c.first_mem) c.first.entry_tip h₁ hf
  have hn := List.nodup_cons.mpr ⟨fresh, simple g h⟩
  refine ⟨cycleEdges a c.nodes, ∅, cycle_two hn, ?_, empty_subset _, ?_, ?_⟩
  · intro e he
    rw [closed_edges] at he
    rcases mem_insert.mp he with rfl | he
    · exact legal_spoke c.first_mem c.first.entry_tip h₁
    rcases mem_insert.mp he with rfl | he
    · exact legal_spoke c.last_mem c.last.exit_tip h₂
    · exact uses_path h he
  · rw [empty_union, closed_edges]
    exact (covers_path c).trans ((subset_insert ..).trans (subset_insert ..))
  · rw [empty_union]
    exact Pay.cycle a c.nodes hn (by have := nodes_length c; omega)

private theorem bypass_edges (a : ℕ) (r : Piece) (b : ℕ) (t : Chain) :
    cycleEdges a (r.exit :: b :: t.nodes) = insert s(r.exit,a) (insert s(r.exit,b)
      (insert s(t.first.entry,b) (insert s(t.last.exit,a) t.pathEdges))) := by
  calc
    _ = insert s(a,r.exit) (insert s(r.exit,b)
        (insert s(b,t.first.entry) (links (t.nodes ++ [a])).toFinset)) := by
      simp only [cycleEdges, nodes, List.cons_append, links, List.toFinset_cons]
    _ = _ := by rw [end_edges, Sym2.eq_swap (a := a) (b := r.exit), Sym2.eq_swap (a := b) (b := t.first.entry)]

/-- The new blue hits the exit rather than the entry of the first rod. Close
there and add that rod's two bypassed red edges. -/
theorem buy_bypass (g : Geometry P opts) {r : Piece} {b : ℕ} {t : Chain}
    (h : (more r b t).Valid P opts) {a : ℕ} (hy : a ∈ opts r.exit)
    (hx : a ∈ opts t.last.exit) (hf : a ∉ (more r b t).blues) :
    Bought (more r b t).rods opts 3 := by
  have fresh := fresh_node g h h.2.1 r.exit_tip hy hf
  let seg := r.exit :: b :: t.nodes
  have hn : (r.entry :: r.rod.b :: seg).Nodup := simple g h
  obtain ⟨hm, hs⟩ := List.nodup_cons.mp (List.nodup_cons.mp hn).2
  have hcycle : (a :: seg).Nodup := List.nodup_cons.mpr
    ⟨fun ha => fresh (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), hs⟩
  have mid : r.rod.b ∉ a :: seg := by
    simp only [List.mem_cons, not_or]
    exact ⟨fun eq => fresh (by rw [← eq]; simp), hm⟩
  have hd : Disjoint r.rod.edges (cycleEdges a seg) := by
    apply disjoint_left.mpr
    intro e he hc
    apply mid (mem_of_cycle hc ?_)
    simp only [Rod.edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> exact Sym2.mem_mk_right ..
  refine ⟨cycleEdges a seg, r.rod.edges, cycle_two hcycle, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [show seg = r.exit :: b :: t.nodes from rfl, bypass_edges] at he
    rcases mem_insert.mp he with rfl | he
    · exact legal_spoke (mem_insert_self ..) r.exit_tip hy
    rcases mem_insert.mp he with rfl | he
    · exact legal_spoke (mem_insert_self ..) r.exit_tip h.2.2.2.1
    rcases mem_insert.mp he with rfl | he
    · exact legal_spoke (mem_insert_of_mem t.first_mem) t.first.entry_tip h.2.2.2.2.1
    rcases mem_insert.mp he with rfl | he
    · exact legal_spoke (mem_insert_of_mem t.last_mem) t.last.exit_tip hx
    · exact (uses_path h.1 he).mono (subset_insert ..)
  · rw [rods, rodEdges_insert]; exact subset_union_left
  · rw [rods, rodEdges_insert, show seg = r.exit :: b :: t.nodes from rfl, bypass_edges]
    exact union_subset_union_right ((covers_path t).trans ((subset_insert ..).trans
      ((subset_insert ..).trans ((subset_insert ..).trans (subset_insert ..)))))
  · exact Pay.add hd (payRod (g.shape _ h.2.1)) (Pay.cycle a seg hcycle (by simp [seg]))

end EG.Route.Chain
