import Submission.Base

/-! # Vertex lists and their edge sets

Elementary facts for converting simple graph paths to the vertex-list cycle
certificates used by `Pack`.
-/
namespace EG184.Routing
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem layout {p : List V} (hl : 2 ≤ p.length) : ∃ x m y, p = x :: (m ++ [y]) := by
  cases p with
  | nil => simp at hl
  | cons x l =>
    rcases l.eq_nil_or_concat' with rfl | ⟨m,y,rfl⟩
    · simp at hl
    · exact ⟨x,m,y,rfl⟩

theorem vertices_of_edge {p : List V} {u v : V} (he : s(u,v) ∈ pathEdges p) : u ∈ p ∧ v ∈ p := by
  induction p with
  | nil => simp [pathEdges] at he
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges] at he
    | cons b l =>
      rcases mem_insert.mp he with hab | htail
      · rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih htail).1,List.mem_cons_of_mem _ (ih htail).2⟩

theorem edge_of_vertex {p : List V} (hl : 2 ≤ p.length) {u : V} (hu : u ∈ p) :
    ∃ v, s(u,v) ∈ pathEdges p := by
  induction p with
  | nil => simp at hu
  | cons a l ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨b,mem_insert_self ..⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨a,Sym2.eq_swap .. ▸ mem_insert_self ..⟩
      cases l with
      | nil => simp at hu
      | cons c l =>
        obtain ⟨v,hv⟩ := ih (by simp) (List.mem_cons_of_mem _ hu)
        exact ⟨v,mem_insert_of_mem hv⟩

theorem edges_from_chain {R : Edges V} {p : List V} (h : p.IsChain (fun u v => s(u,v) ∈ R)) :
    pathEdges p ⊆ R := by
  induction p with
  | nil => simp [pathEdges]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges]
    | cons b l =>
      exact insert_subset (List.isChain_cons_cons.mp h).1 (ih (List.isChain_cons_cons.mp h).2)

theorem split_edges (l : List V) (v : V) (r : List V) :
    pathEdges (l ++ v::r) = pathEdges (l ++ [v]) ∪ pathEdges (v::r) := by
  induction l with
  | nil => simp [pathEdges]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges]
    | cons b l =>
      change insert s(a,b) (pathEdges ((b::l) ++ v::r)) = insert s(a,b) (pathEdges ((b::l) ++ [v])) ∪ _
      rw [ih,insert_union]

private theorem head_degree (a : V) (l : List V) (ha : a ∉ l) (K : Finset V) :
    (nbr (pathEdges (a::l)) K a).card ≤ 1 := by
  cases l with
  | nil => simp [nbr,pathEdges]
  | cons b l =>
    have hsub : nbr (pathEdges (a::b::l)) K a ⊆ {b} := by
      intro v hv
      rcases mem_insert.mp (mem_filter.mp hv).2 with he | he
      · exact mem_singleton.mpr (Sym2.congr_right.mp he)
      · exact (ha (vertices_of_edge he).1).elim
    simpa using card_le_card hsub

/-- Any vertex has degree at most two in the edge set of a simple path. -/
theorem path_degree {p : List V} (hn : p.Nodup) (K : Finset V) (v : V) :
    (nbr (pathEdges p) K v).card ≤ 2 := by
  induction p with
  | nil => simp [nbr,pathEdges]
  | cons a l ih =>
    cases l with
    | nil => simp [nbr,pathEdges]
    | cons b l =>
      obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
      by_cases hva : v = a
      · subst v; exact (head_degree a _ ha K).trans (by decide)
      by_cases hvb : v = b
      · subst v
        have hsub : nbr (pathEdges (a::b::l)) K b ⊆ insert a (nbr (pathEdges (b::l)) K b) := by
          intro w hw
          obtain ⟨hk,he⟩ := mem_filter.mp hw
          rcases mem_insert.mp he with he | he
          · exact mem_insert.mpr (Or.inl (Sym2.congr_right.mp (he.trans Sym2.eq_swap)))
          · exact mem_insert_of_mem (mem_filter.mpr ⟨hk,he⟩)
        have hcard := (card_le_card hsub).trans (card_insert_le ..)
        have ht' := head_degree b l (List.nodup_cons.mp ht).1 K
        omega
      · apply le_trans (card_le_card (t := nbr (pathEdges (b::l)) K v) ?_) (ih ht)
        intro w hw
        obtain ⟨hk,he⟩ := mem_filter.mp hw
        rcases mem_insert.mp he with he | he
        · rcases Sym2.eq_iff.mp he with he | he
          · exact (hva he.1).elim
          · exact (hvb he.1).elim
        · exact mem_filter.mpr ⟨hk,he⟩

end EG184.Routing
