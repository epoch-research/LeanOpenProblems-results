import Submission.EG.RouteTerminals
import Submission.EG.RouteSwitch

/-! # Local network composition

Each path owns one shadow edge per unordered cell that it uses. Within a cluster it
owns links between all of its terminals, so repeated visits to a cluster or cell do
not require additional crossing edges or loop erasure.
-/

open SimpleGraph Finset Filter
open scoped Classical
namespace Research184
universe u
namespace Route

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B T : Finset V} {q k t : ℕ}
    {C U : Fin q → Finset V} {F : Fin q → Fin q → Finset (V × V)}
    {P : Fin k → ClientPath (inside G B)}

namespace Macros
variable (M : Macros C P F)

private noncomputable def wires (p : Fin k) : SimpleGraph V :=
  ⨆ (i : Fin q) (j : Fin q) (_ : i < j ∧ Cross C P i j p), edge (M.port i j p) (M.port j i p)

private theorem wire_adj (hF : Shadow G C U B F t) {p x y} : (M.wires p).Adj x y ↔
    ∃ i j, Cross C P i j p ∧ x = M.port i j p ∧ y = M.port j i p := by
  simp only [wires, iSup_adj]
  constructor
  · rintro ⟨i,j,h,he⟩
    rcases ((edge_adj ..).mp he).1 with hxy | hxy
    · exact ⟨i,j,h.2,hxy⟩
    · exact ⟨j,i,h.2.symm,hxy⟩
  · rintro ⟨i,j,h,rfl,rfl⟩
    have ne := (M.ports hF h).2.ne
    rcases lt_or_gt_of_ne h.1 with hij | hji
    · exact ⟨i,j,⟨hij,h⟩,(edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩⟩
    · exact ⟨j,i,⟨hji,h.symm⟩,(edge_adj ..).mpr ⟨Or.inr ⟨rfl,rfl⟩,ne⟩⟩

private theorem port_cluster (hF : Shadow G C U B F t) {i j p} (h : Cross C P i j p) :
    M.port i j p ∈ C i := (mem_sdiff.mp (M.ports hF h).1).1

private theorem port_clean (hF : Shadow G C U B F t) {i j p} (h : Cross C P i j p) :
    M.port i j p ∉ B := fun hb => (mem_sdiff.mp (M.ports hF h).1).2 (mem_union_right _ hb)

private theorem not_internal (hc : Clusters G T t q C) (hF : Shadow G C U B F t)
    {p x y i} (h : (M.wires p).Adj x y) (hx : x ∈ C i) (hy : y ∈ C i) : False := by
  obtain ⟨a,b,cross,rfl,rfl⟩ := (M.wire_adj hF).mp h
  exact cross.1 ((cluster_unique hc (M.port_cluster hF cross) hx).trans
    (cluster_unique hc hy (M.port_cluster hF cross.symm)))

private theorem wires_disjoint (hc : Clusters G T t q C) (hF : Shadow G C U B F t)
    {p r} (hne : p ≠ r) : Disjoint (M.wires p) (M.wires r) := by
  apply SimpleGraph.disjoint_left.mpr
  intro x y hp hr
  obtain ⟨i,j,cp,rfl,rfl⟩ := (M.wire_adj hF).mp hp
  obtain ⟨a,b,cr,hx,hy⟩ := (M.wire_adj hF).mp hr
  obtain rfl := cluster_unique hc (M.port_cluster hF cp) (hx ▸ M.port_cluster hF cr)
  obtain rfl := cluster_unique hc (M.port_cluster hF cp.symm) (hy ▸ M.port_cluster hF cr.symm)
  exact hne (M.unique cp cr hx hy)

omit [Fintype V] in
/-- Push the set reachable from `s` along the original walk. The invariant refers
only to the terminals of the current cluster, not to its original walk vertices. -/
private theorem follow (hB : B ⊆ univ.biUnion (fun i => C i \ U i)) (p : Fin k)
    (L : SimpleGraph V) (pairs : ∀ i, ∀ a ∈ M.terminals i p, ∀ b ∈ M.terminals i p, L.Reachable a b)
    (wire : ∀ {i j}, Cross C P i j p → L.Adj (M.port i j p) (M.port j i p)) :
    L.Reachable (P p).s (P p).t := by
  let Q (x : V) := ∀ i, x ∈ C i → ∀ a ∈ M.terminals i p, L.Reachable (P p).s a
  have start : Q (P p).s := fun i hs => pairs i _ (M.mem_terminals.mpr (.inl ⟨.inl rfl,hs⟩))
  have step {x y} (h : (P p).graph.Adj x y) (hx : Q x) : Q y := by
    intro j hy b hb
    have hg : (inside G B).Adj x y := (P p).walk.toSubgraph.spanningCoe_le h
    obtain ⟨i, hi⟩ := covered hB hg.2.1
    have hxC := (mem_sdiff.mp hi).1
    by_cases he : i = j
    · subst j; exact hx i hxC b hb
    · have hc : Cross C P i j p := ⟨he,x,hxC,y,hy,h⟩
      have ha := hx i hxC _ (M.mem_terminals.mpr (.inr ⟨j,hc,rfl⟩))
      exact (ha.trans (wire hc).reachable).trans
        (pairs j _ (M.mem_terminals.mpr (.inr ⟨i,hc.symm,rfl⟩)) b hb)
  have along (m : ℕ) (hm : m ≤ (P p).walk.length) : Q ((P p).walk.getVert m) := by
    induction m with
    | zero => simpa only [Walk.getVert_zero] using start
    | succ m ih => exact step ((P p).walk.toSubgraph_adj_getVert (Nat.lt_of_succ_le hm)) (ih (by omega))
  have finish : Q (P p).t := by simpa only [Walk.getVert_length] using along _ le_rfl
  obtain ⟨j,hj⟩ := covered hB (ends_mem (P p)).2
  have ht := (mem_sdiff.mp hj).1
  exact finish j ht _ (M.mem_terminals.mpr (.inl ⟨.inr rfl,ht⟩))

theorem assemble (hc : Clusters G T t q C) (hu : ∀ i, U i ⊆ C i)
    (hB : B ⊆ univ.biUnion (fun i => C i \ U i)) (hF : Shadow G C U B F t)
    (H : Fin q → Fin k → SimpleGraph V) (hH : ∀ i, BankLinks G (U i) (M.terminals i) (H i)) :
    ∃ L, OutsideSupply G B P L := by
  let L (p : Fin k) := (⨆ i, H i p) ⊔ M.wires p
  have adj {p x y} : (L p).Adj x y ↔ (∃ i, (H i p).Adj x y) ∨ (M.wires p).Adj x y := by
    simp only [L, sup_adj, iSup_adj]
  have loc {p i x y} (h : (H i p).Adj x y) : x ∈ C i ∧ y ∈ C i ∧
      (x ∉ B ∨ y ∉ B) ∧ (x ∈ B → x = (P p).s ∨ x = (P p).t) := by
    obtain ⟨hxy,hx,hy⟩ := (hH i).support p x y h
    have sub : M.terminals i p ∪ U i ⊆ C i := union_subset
      (fun _ ha => (mem_sdiff.mp (M.terminals_ports hc hu hB hF i p ha)).1) (hu i)
    refine ⟨sub hx,sub hy,hxy.imp (bank_clean hc hu hB) (bank_clean hc hu hB),?_⟩
    intro hb
    exact M.terminals_client hF ((mem_union.mp hx).resolve_right (fun h => bank_clean hc hu hB h hb)) hb
  refine ⟨L, fun p => ⟨?_,?_,?_⟩, ?_⟩
  · intro x y h
    rcases adj.mp h with ⟨i,h⟩ | h
    · exact (hH i).le p h
    · obtain ⟨i,j,cross,rfl,rfl⟩ := (M.wire_adj hF).mp h
      exact (M.ports hF cross).2
  · apply M.follow hB p (L p)
    · intro i a ha b hb
      have le : H i p ≤ L p := (le_iSup (fun j => H j p) i).trans le_sup_left
      exact Reachable.mono le ((hH i).reach p a ha b hb)
    · exact fun {i j} h => adj.mpr (.inr ((M.wire_adj hF).mpr ⟨i,j,h,rfl,rfl⟩))
  · intro x y h
    rcases adj.mp h with ⟨i,h⟩ | h
    · exact (loc h).2.2
    · obtain ⟨i,j,cross,rfl,rfl⟩ := (M.wire_adj hF).mp h
      exact ⟨.inl (M.port_clean hF cross), fun hx => (M.port_clean hF cross hx).elim⟩
  · intro p r hpr
    apply SimpleGraph.disjoint_left.mpr
    intro x y hp hr
    rcases adj.mp hp with ⟨i,hi⟩ | hp <;> rcases adj.mp hr with ⟨j,hj⟩ | hr
    · obtain rfl := cluster_unique hc (loc hi).1 (loc hj).1
      exact SimpleGraph.disjoint_left.mp ((hH i).disj _ _ hpr) x y hi hj
    · exact M.not_internal hc hF hr (loc hi).1 (loc hi).2.1
    · exact M.not_internal hc hF hp (loc hj).1 (loc hj).2.1
    · exact SimpleGraph.disjoint_left.mp (M.wires_disjoint hc hF hpr) x y hp hr

end Macros
end Route

/-- Compose private cluster switches and reserved intercluster edges into disjoint
outside supplies for every member of the client path system. -/
theorem route_paths : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (T B : Finset V) (q : ℕ)
      (C U : Fin q → Finset V) (F : Fin q → Fin q → Finset (V × V)),
    Fintype.card V ≤ t^1001 → Clusters G T t q C →
    (∀ i, U i ⊆ C i ∧ CanSwitch G (C i) (U i) (t^1120) (t^400)) →
    B ⊆ Finset.univ.biUnion (fun i => C i \ U i) → Shadow G C U B F t →
    ∀ (k : ℕ) (P : Fin k → ClientPath (inside G B)), ClientSystem (inside G B) P →
      ∃ L, OutsideSupply G B P L := by
  filter_upwards [eventually_ge_atTop 20] with t ht
  intro V _ G T B q C U F hn hc hU hB hF k P hP
  obtain ⟨M⟩ := Route.exists_macros hP hF
  have scale := Route.scale_bounds ht hn hc.1
  have hr : k*(q+2)*(q+2) ≤ t^1120 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hP.1)).trans scale.1
  have hu := fun i => (hU i).1
  choose H hH using fun i => Route.switch_terminals (M.terminals i) (M.terminals_ports hc hu hB hF i)
    (M.terminals_card i) (M.terminals_load hP hF i) hr scale.2 (hU i).2
  exact M.assemble hc hu hB hF H hH

end Research184
