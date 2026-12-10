import Submission.E184.Bank

/-! # Alternating quotient pieces and the list gluing lemma

A `Turn` visits one left vertex between two right vertices. In a cyclic list of
turns the outgoing row is the incoming row of the next turn, including at the seam.
All incidence sets are ordered pairs (left, right), not undirected edges.
-/

namespace Erdos184.EG.Lift

variable {L R : Type*}

structure Turn (L R : Type*) where
  bank : L
  req : R × R
  deriving DecidableEq

abbrev Turn.src (t : Turn L R) := t.req.1
abbrev Turn.dst (t : Turn L R) := t.req.2

/-- The chain starts at `x`, joins consecutive turns, and ends at `y`. -/
def Linked : List (Turn L R) → R → R → Prop
  | [], x, y => x = y
  | t :: ts, x, y => t.src = x ∧ Linked ts t.dst y

/-- Undecorated quotient pieces. Neither routes nor original vertices in zones
are part of a quotient decomposition. -/
inductive QPiece (L R : Type*)
  | single (bank : L) (row : R)
  | cycle (ts : List (Turn L R))
  deriving DecidableEq

structure SimpleTurns (ts : List (Turn L R)) : Prop where
  closed : ∃ x, Linked ts x x
  length : 2 ≤ ts.length
  banks : (ts.map Turn.bank).Nodup
  rows : (ts.map Turn.src).Nodup
  distinct : ∀ t ∈ ts, t.src ≠ t.dst

def QPiece.Good : QPiece L R → Prop
  | .single _ _ => True
  | .cycle ts => SimpleTurns ts

section Slots
variable [DecidableEq L] [DecidableEq R]

def Turn.slots (t : Turn L R) : Finset (L × R) := {(t.bank, t.src), (t.bank, t.dst)}

def QPiece.slots : QPiece L R → Finset (L × R)
  | .single b r => {(b,r)}
  | .cycle ts => ts.toFinset.biUnion Turn.slots

def QPiece.turns : QPiece L R → Finset (Turn L R)
  | .single _ _ => ∅
  | .cycle ts => ts.toFinset

lemma QPiece.turn_subset {q : QPiece L R} {t : Turn L R} (ht : t ∈ q.turns) : t.slots ⊆ q.slots := by
  cases q with
  | single => simp [turns] at ht
  | cycle ts => exact Finset.subset_biUnion_of_mem _ ht

lemma QPiece.src_mem {q : QPiece L R} {t : Turn L R} (ht : t ∈ q.turns) :
    (t.bank, t.src) ∈ q.slots := q.turn_subset ht (by simp [Turn.slots])

lemma QPiece.dst_mem {q : QPiece L R} {t : Turn L R} (ht : t ∈ q.turns) :
    (t.bank, t.dst) ∈ q.slots := q.turn_subset ht (by simp [Turn.slots])

lemma QPiece.Good.distinct {q : QPiece L R} (hq : q.Good) {t : Turn L R} (ht : t ∈ q.turns) :
    t.src ≠ t.dst := by
  cases q with
  | single => simp [QPiece.turns] at ht
  | cycle ts => exact (show SimpleTurns ts from hq).distinct _ (List.mem_toFinset.mp ht)

lemma QPiece.Good.unique {q : QPiece L R} (hq : q.Good) {s t : Turn L R}
    (hs : s ∈ q.turns) (ht : t ∈ q.turns) (h : s.bank = t.bank) : s = t := by
  cases q with
  | single => simp [QPiece.turns] at hs
  | cycle ts =>
    exact List.inj_on_of_nodup_map (show SimpleTurns ts from hq).banks
      (List.mem_toFinset.mp hs) (List.mem_toFinset.mp ht) h

/-- A cost partition in *ordered bipartite incidence* coordinates. -/
def QCost (E : Finset (L × R)) (k : ℕ) : Prop :=
  ∃ D : Finset (QPiece L R), (∀ q ∈ D, q.Good) ∧ (D : Set (QPiece L R)).PairwiseDisjoint QPiece.slots ∧
    D.biUnion QPiece.slots = E ∧ D.card ≤ k

end Slots

variable {V : Type*} [DecidableEq V]

/-- Compute the union in shared-endpoint concatenation (no bridge edge). -/
lemma pathEdges_join (l : List V) (x : V) (r : List V) :
    pathEdges (l ++ x :: r) = pathEdges (l ++ [x]) ∪ pathEdges (x :: r) := by
  induction l with
  | nil => simp
  | cons a l ih => cases l <;> simp_all [Finset.insert_union]

private lemma segment_edges {p : List V} {h k : V} (a b : V)
    (hh : p.head? = some h) (hk : p.getLast? = some k) :
    pathEdges ((a :: p) ++ [b]) = {s(h,a), s(k,b)} ∪ pathEdges p := by
  have hpre : pathEdges (a :: p) = insert s(h,a) (pathEdges p) := by
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp hh
    simp [Sym2.eq_swap (a := a) (b := h)]
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hk
  have hjoin := pathEdges_join (a :: ys) k [b]
  simpa [List.append_assoc, hpre, Finset.insert_union, Finset.union_insert,
    Finset.insert_comm] using hjoin

/-- In the cyclic list each row is written *before* its visit; no row is
repeated at the seam. `path t` includes both gates, even for singleton routes. -/
def vertices (path : Turn L V → List V) (ts : List (Turn L V)) : List V :=
  ts.flatMap fun t ↦ t.src :: path t

omit [DecidableEq V] in
private lemma vertices_head (path : Turn L V → List V) {ts : List (Turn L V)} {x y : V}
    (hc : Linked ts x y) : ∃ ws, vertices path ts ++ [y] = x :: ws := by
  cases ts with
  | nil => exact ⟨[], by simp [vertices, show x = y from hc]⟩
  | cons t ts => exact ⟨path t ++ (vertices path ts ++ [y]), by simp [vertices, hc.1]⟩

section Gluing
variable [DecidableEq L]

private lemma walk_edges (path : Turn L V → List V) (gate : L → V → V)
    {ts : List (Turn L V)} {x y : V} (hc : Linked ts x y)
    (hh : ∀ t ∈ ts, (path t).head? = some (gate t.bank t.src))
    (hk : ∀ t ∈ ts, (path t).getLast? = some (gate t.bank t.dst)) :
    pathEdges (vertices path ts ++ [y]) = ts.toFinset.biUnion (fun t ↦
      ({s(gate t.bank t.src,t.src), s(gate t.bank t.dst,t.dst)} : ESet V) ∪ pathEdges (path t)) := by
  induction ts generalizing x with
  | nil => simp [vertices]
  | cons t ts ih =>
    obtain ⟨ws, hw⟩ := vertices_head path hc.2
    have hs := segment_edges t.src t.dst (hh t (by simp)) (hk t (by simp))
    have ht := ih hc.2 (fun s h ↦ hh s (List.mem_cons_of_mem _ h))
      (fun s h ↦ hk s (List.mem_cons_of_mem _ h))
    change pathEdges (((t.src :: path t) ++ vertices path ts) ++ [y]) = _
    rw [List.append_assoc, hw, pathEdges_join, ← hw, hs, ht]
    simp only [List.toFinset_cons, Finset.biUnion_insert]

lemma vertices_edges (path : Turn L V → List V) (gate : L → V → V) {ts : List (Turn L V)}
    (hc : SimpleTurns ts)
    (hh : ∀ t ∈ ts, (path t).head? = some (gate t.bank t.src))
    (hk : ∀ t ∈ ts, (path t).getLast? = some (gate t.bank t.dst)) :
    cycleEdges (vertices path ts) = ts.toFinset.biUnion (fun t ↦
      ({s(gate t.bank t.src,t.src), s(gate t.bank t.dst,t.dst)} : ESet V) ∪ pathEdges (path t)) := by
  obtain ⟨x, hx⟩ := hc.closed
  have h := walk_edges path gate hx hh hk
  cases ts with
  | nil => simp [vertices, cycleEdges]
  | cons t ts => rw [← hx.1] at h; exact h

end Gluing

omit [DecidableEq V] in
lemma vertices_nodup {ts : List (Turn L V)} (hc : SimpleTurns ts) (path : Turn L V → List V)
    (hs : ∀ t ∈ ts, (path t).Nodup)
    (hrow : ∀ t ∈ ts, ∀ u ∈ ts, t.src ∉ path u)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, t.bank ≠ u.bank → List.Disjoint (path t) (path u)) :
    (vertices path ts).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun t ht ↦ List.nodup_cons.mpr ⟨hrow t ht t ht, hs t ht⟩, ?_⟩
  have hl := List.pairwise_map.mp (show (ts.map Turn.bank).Pairwise (· ≠ ·) from hc.banks)
  have hr := List.pairwise_map.mp (show (ts.map Turn.src).Pairwise (· ≠ ·) from hc.rows)
  apply (hl.and hr).imp_of_mem
  intro t u ht hu h x hx hy
  rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with hy | hy
  · exact h.2 hy
  · exact hrow t ht u hu hy
  · exact hrow u hu t ht (hy ▸ hx)
  · exact hsep t ht u hu h.1 hx hy

omit [DecidableEq V] in
private lemma two_mul_le_vertices (path : Turn L V → List V) (ts : List (Turn L V))
    (hn : ∀ t ∈ ts, path t ≠ []) : 2 * ts.length ≤ (vertices path ts).length := by
  induction ts with
  | nil => simp [vertices]
  | cons t ts ih =>
    have ht := ih (fun u hu ↦ hn u (List.mem_cons_of_mem _ hu))
    have hp := List.length_pos_iff.mpr (hn t (by simp))
    change 2 * (t :: ts).length ≤ ((t.src :: path t) ++ vertices path ts).length
    simp only [List.length_cons, List.length_append]; omega

omit [DecidableEq V] in
lemma vertices_length {ts : List (Turn L V)} (hc : SimpleTurns ts) (path : Turn L V → List V)
    (hn : ∀ t ∈ ts, path t ≠ []) : 3 ≤ (vertices path ts).length := by
  have := two_mul_le_vertices path ts hn
  have := hc.length
  omega

end Erdos184.EG.Lift
