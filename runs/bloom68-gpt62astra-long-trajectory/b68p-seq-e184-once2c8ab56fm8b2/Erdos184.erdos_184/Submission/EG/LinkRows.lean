import Submission.EG.LinkRowsCycle

/-! Link rows of oriented paths through common neighbors in a reserved set,
producing one edge-disjoint simple cycle per row. -/

namespace EG
namespace LinkRows

private theorem unit_cons (r : Row) (rs : List Row) :
    unitEdges (r :: rs) = inner r ∪ unitEdges rs := unionMap_append edgesOf r rs.flatten

private theorem load_cons (r : Row) (rs : List Row) (x : ℕ) :
    rowLoad (r :: rs) x = (r.flatMap endsList).count x + rowLoad rs x := by
  simp only [rowLoad, List.flatten_cons, List.flatMap_append, List.count_append]

private theorem tail_ok {r : Row} {rs : List Row} {T : Finset ℕ} {f : ℕ → ℕ} {E : Edges}
    {m d : ℕ} (ok : RowsOK (r :: rs) T f E m d) : RowsOK rs T f E m d where
  valid q hq := ok.valid _ (List.mem_cons_of_mem _ hq)
  disj := by
    have h := ok.disj
    rw [List.flatten_cons, List.map_append] at h
    exact (List.pairwise_append.mp h).2.1
  sub := fun _ h => ok.sub (by rw [unit_cons]; exact Finset.mem_union_right _ h)
  load x := by have h := ok.load x; rw [load_cons] at h; omega

private theorem paths_in {rs : List Row} {T : Finset ℕ} {f : ℕ → ℕ} {E : Edges} {m d : ℕ}
    (ok : RowsOK rs T f E m d) : ∀ p ∈ rs.flatten, p.toFinset ⊆ T := by
  intro p hp
  obtain ⟨r,hr,hp⟩ := List.mem_flatten.mp hp
  exact ((ok.valid r hr).2.2.2.2 p hp).2

private theorem inner_disjoint {r : Row} {rs : List Row}
    (hd : ((r :: rs).flatten.map edgesOf).Pairwise Disjoint) : Disjoint (inner r) (unitEdges rs) := by
  rw [List.flatten_cons, List.map_append] at hd
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨p,hp,hep⟩ := mem_unionMap.mp hi
  obtain ⟨q,hq,heq⟩ := mem_unionMap.mp (show e ∈ inner rs.flatten from hj)
  exact Finset.disjoint_left.mp (hd.rel_of_mem_append (List.mem_map_of_mem (f := edgesOf) hp)
    (List.mem_map_of_mem (f := edgesOf) hq)) hep heq

private theorem endpoints {p : List ℕ} {e : Edge} (he : e ∈ edgesOf p) :
    ∃ a ∈ p, ∃ b ∈ p, e = edge a b := by
  match p with
  | [] | [_] => simp [edgesOf] at he
  | x :: y :: t =>
    rcases Finset.mem_insert.mp he with rfl | h
    · exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · obtain ⟨a,ha,b,hb,he⟩ := endpoints (p := y :: t) h
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,he⟩

private theorem edge_eq_cases {a b x y : ℕ} (h : edge a b = edge x y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  simp only [edge, Prod.mk.injEq] at h
  omega

private theorem excludes_inner {T U : Finset ℕ} (htu : Disjoint T U) {r : Row}
    (hT : ∀ p ∈ r, p.toFinset ⊆ T) {e : Edge} (hi : e ∈ inner r)
    {P : ℕ → ℕ → Prop} (hs : Port T U P e) : False := by
  obtain ⟨p,hp,h⟩ := mem_unionMap.mp hi
  obtain ⟨a,ha,b,hb,rfl⟩ := endpoints h
  obtain ⟨x,_,c,hc,he,_⟩ := hs
  rcases edge_eq_cases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Finset.disjoint_left.mp htu (hT p hp (List.mem_toFinset.mpr hb)) hc
  · exact Finset.disjoint_left.mp htu (hT p hp (List.mem_toFinset.mpr ha)) hc

private theorem excludes_old {T U : Finset ℕ} (htu : Disjoint T U) {e : Edge} {old use : ℕ → List ℕ}
    (hn : Port T U (fun x c => c ∈ use x ∧ c ∉ old x) e)
    (ho : Port T U (fun x c => c ∈ old x) e) : False := by
  obtain ⟨x,hx,c,_,rfl,_,hn⟩ := hn
  obtain ⟨y,_,z,hz,he,ho⟩ := ho
  rcases edge_eq_cases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hn ho
  · exact Finset.disjoint_left.mp htu hx hz

private theorem port_mono {T U : Finset ℕ} {e : Edge} {P Q : ℕ → ℕ → Prop}
    (h : Port T U P e) (w : ∀ x c, P x c → Q x c) : Port T U Q e := by
  obtain ⟨x,hx,c,hc,he,hP⟩ := h
  exact ⟨x,hx,c,hc,he,w _ _ hP⟩

/-- Certificate for the rows already processed, with their exposed spokes
kept separate from the prescribed internal edges. -/
private structure Linked (rs : List Row) (T U : Finset ℕ) (E S : Edges) (used : ℕ → List ℕ) : Prop where
  packed : Packed (unitEdges rs ∪ S) rs.length
  load : ∀ x, (used x).length = rowLoad rs x
  spokes : ∀ e ∈ S, e ∈ E ∧ Port T U (fun x c => c ∈ used x) e

private theorem join_disjoint {r : Row} {rs : List Row} {T U : Finset ℕ} {f : ℕ → ℕ} {E S O : Edges}
    {m d : ℕ} {use old : ℕ → List ℕ} (ok : RowsOK (r :: rs) T f E m d) (htu : Disjoint T U)
    (hnew : Filling r T U E old S use) (hold : Linked rs T U E O old) :
    Disjoint (inner r ∪ S) (unitEdges rs ∪ O) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  rcases Finset.mem_union.mp he with hi | hs <;> rcases Finset.mem_union.mp hf with hj | ho
  · exact Finset.disjoint_left.mp (inner_disjoint ok.disj) hi hj
  · exact excludes_inner htu (fun p hp => ((ok.valid r List.mem_cons_self).2.2.2.2 p hp).2) hi
      (hold.spokes e ho).2
  · exact excludes_inner htu (paths_in (tail_ok ok)) hj (hnew.spokes e hs).2
  · exact excludes_old htu (hnew.spokes e hs).2 (hold.spokes e ho).2

private theorem build_rows {rs : List Row} {T U : Finset ℕ} {f : ℕ → ℕ} {E : Edges} {m d L : ℕ}
    (ok : RowsOK rs T f E m d) (htu : Disjoint T U)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → f x = f y → L ≤ (nbr U E x ∩ nbr U E y).card)
    (hsize : m + 2*d < L) : ∃ S used, Linked rs T U E S used := by
  induction rs with
  | nil =>
    refine ⟨∅, fun _ => [], ?_, fun _ => rfl, by simp⟩
    simpa only [unitEdges, List.flatten_nil, List.map_nil, List.foldr_nil, Finset.union_empty,
      List.length_nil] using Packed.empty
  | cons r rs ih =>
    have okt := tail_ok ok
    obtain ⟨O,old,hold⟩ := ih okt
    have hload (x : ℕ) : (old x).length ≤ d := by rw [hold.load]; exact okt.load x
    obtain ⟨S,use,hnew⟩ := fill_row (ok.valid r List.mem_cons_self) htu hc hsize old hload
    refine ⟨S ∪ O, fun x => use x ++ old x, ?_, ?_, ?_⟩
    · have hjoin := (Packed.piece hnew.piece).join hold.packed (join_disjoint ok htu hnew hold)
      have he : (inner r ∪ S) ∪ (unitEdges rs ∪ O) = unitEdges (r :: rs) ∪ (S ∪ O) := by
        rw [unit_cons]; ac_rfl
      simpa only [he, List.length_cons, Nat.one_add] using hjoin
    · intro x
      rw [List.length_append, hnew.load, hold.load, load_cons]
    · intro e he
      rcases Finset.mem_union.mp he with hs | ho
      · obtain ⟨hE,hp⟩ := hnew.spokes _ hs
        exact ⟨hE, port_mono hp fun _ _ h => List.mem_append_left _ h.1⟩
      · obtain ⟨hE,hp⟩ := hold.spokes _ ho
        exact ⟨hE, port_mono hp fun _ _ h => List.mem_append_right _ h⟩

end LinkRows

/-- Close each row with fresh two-edge links through `U`. The resulting
edge-disjoint cycles contain every prescribed segment edge. -/
theorem link_rows {rs : List Row} {T U : Finset ℕ} {f : ℕ → ℕ} {E : Edges} {m d L : ℕ}
    (ok : RowsOK rs T f E m d) (htu : Disjoint T U)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → f x = f y → L ≤ ((nbr U E x) ∩ (nbr U E y)).card)
    (hsize : m + 2*d < L) : ∃ F : Edges, F ⊆ E ∧ unitEdges rs ⊆ F ∧ Packed F rs.length := by
  obtain ⟨S, used, h⟩ := LinkRows.build_rows ok htu hc hsize
  exact ⟨unitEdges rs ∪ S, Finset.union_subset ok.sub (fun e he => (h.spokes e he).1),
    Finset.subset_union_left, h.packed⟩

end EG
