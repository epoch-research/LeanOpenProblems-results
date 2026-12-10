import Submission.EGPacking

/-!
# Words for cyclically joined batches

A piece stores a leg and the interior of the connector *after* it. The
fallback vertex `z` is used only at the end of a list of pieces. Taking it
to be the start of the batch makes both the vertex word and the accounting
of terminal occurrences cyclic, including for a batch with just one leg.
-/

namespace EG.Join

/-- Start of the next leg, or the vertex at which to close the word. -/
def start (z : ℕ) : List Leg → ℕ
  | [] => z
  | l :: _ => l.a

/-- The endpoints of all the still-to-be-made requests, with multiplicities. -/
def demand (z : ℕ) : List Leg → Multiset ℕ
  | [] => 0
  | l :: t => ({l.b} + {start z t}) + demand z t

private theorem demand_balance (z : ℕ) (ls : List Leg) :
    {start z ls} + demand z ls = (↑(ls.flatMap Leg.ends) : Multiset ℕ) + {z} := by
  induction ls with
  | nil => simp [start, demand]
  | cons l t ih =>
    change {l.a} + (({l.b} + {start z t}) + demand z t) =
      (({l.a} + {l.b}) + (↑(t.flatMap Leg.ends) : Multiset ℕ)) + {z}
    calc
      _ = ({l.a} + {l.b}) + ({start z t} + demand z t) := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

/-- In a whole batch the rotation of destinations neither duplicates nor
loses any occurrence of a terminal. -/
theorem demand_cycle (ls : List Leg) :
    demand (start 0 ls) ls = ↑(ls.flatMap Leg.ends) := by
  have h := demand_balance (start 0 ls) ls
  have hs : start (start 0 ls) ls = start 0 ls := by cases ls <;> rfl
  rw [hs, add_comm _ ({start 0 ls} : Multiset ℕ)] at h
  exact add_left_cancel h

/-- In particular the two ends of each request are distinct: the *whole*
multiset of endpoint occurrences in a valid batch is duplicate-free. -/
theorem demand_ok {P W : Finset ℕ} {ls : List Leg} (hok : BatchOK P W ls) :
    (demand (start 0 ls) ls).Nodup ∧
      ∀ x ∈ demand (start 0 ls) ls, x ∈ W ∧ x ∉ P := by
  rw [demand_cycle]
  constructor
  · apply Multiset.coe_nodup.mpr
    exact hok.1.sublist (List.Sublist.flatMap_right ls (fun l _ =>
      (List.sublist_append_right l.mid [l.b]).cons_cons l.a))
  · intro x hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp hx)
    obtain ⟨ha, hb, hp⟩ := hok.2 l hl
    rcases (by simpa [Leg.ends] using hx : x = l.a ∨ x = l.b) with rfl | rfl
    · exact ⟨ha, hp _ (by simp [Leg.word])⟩
    · exact ⟨hb, hp _ (by simp [Leg.word])⟩

abbrev Piece := Leg × List ℕ

/-- `body` does not repeat the closing vertex. -/
def body (ps : List Piece) := ps.flatMap fun p => p.1.word ++ p.2

/-- Only the connector edges; in particular no leg edges are included here. -/
def wires (z : ℕ) : List Piece → Multiset Edge
  | [] => 0
  | (l, m) :: ps =>
    ↑(chainEdges (l.b :: (m ++ [start z (ps.map Prod.fst)]))) + wires z ps

/-- Certificate of batch-local vertex exclusion. It makes no assertion that
interiors in *different* batches are disjoint. -/
structure Filling (P Z : Finset ℕ) (ls : List Leg) (ps : List Piece) : Prop where
  legs : ps.map Prod.fst = ls
  simple : (ps.flatMap Prod.snd).Nodup
  inside : ∀ x ∈ ps.flatMap Prod.snd, x ∈ P \ Z
  nonempty : ∀ p ∈ ps, p.2 ≠ []

theorem Filling.nil (P Z : Finset ℕ) : Filling P Z [] [] := by
  constructor <;> simp

theorem Filling.cons {P Z : Finset ℕ} {ls : List Leg} {ps : List Piece} (l : Leg)
    {m : List ℕ} (hne : m ≠ []) (hnd : m.Nodup) (hm : ∀ x ∈ m, x ∈ P \ Z)
    (h : Filling P (Z ∪ m.toFinset) ls ps) : Filling P Z (l :: ls) ((l, m) :: ps) := by
  refine ⟨by simp [h.legs], List.nodup_append'.mpr ⟨hnd, h.simple, ?_⟩, ?_, ?_⟩
  · intro x hx ht
    exact (Finset.mem_sdiff.mp (h.inside x ht)).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hm x h1
    · obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp (h.inside x h2)
      exact Finset.mem_sdiff.mpr ⟨hin, fun hz => hout (Finset.mem_union_left _ hz)⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hne
    · exact h.nonempty p hp

private theorem body_vertices (ps : List Piece) :
    (↑(body ps) : Multiset ℕ) = ↑((ps.map Prod.fst).flatMap Leg.word) + ↑(ps.flatMap Prod.snd) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (↑p.1.word + ↑p.2) + (↑(body ps) : Multiset ℕ) =
      (↑p.1.word + ↑((ps.map Prod.fst).flatMap Leg.word)) + (↑p.2 + ↑(ps.flatMap Prod.snd))
    rw [ih]; ac_rfl

/-- Splitting a chain at a shared vertex does not add a spurious edge. -/
theorem chain_splice (p : List ℕ) (x : ℕ) (t : List ℕ) :
    chainEdges (p ++ (x :: t)) = chainEdges (p ++ [x]) ++ chainEdges (x :: t) := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b p _ ih => exact congrArg (List.cons s(a,b)) (ih b)

private theorem piece_splice (l : Leg) (m : List ℕ) (y : ℕ) (t : List ℕ) :
    chainEdges ((l.word ++ m) ++ (y :: t)) =
      l.edges ++ (chainEdges (l.b :: (m ++ [y])) ++ chainEdges (y :: t)) := by
  have h := chain_splice (l.a :: l.mid) l.b (m ++ y :: t)
  rw [show chainEdges (l.b :: (m ++ y :: t)) = _ from chain_splice (l.b :: m) y t] at h
  simpa only [Leg.word, Leg.edges, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using h

private theorem body_start (ps : List Piece) (z : ℕ) :
    ∃ t, body ps ++ [z] = start z (ps.map Prod.fst) :: t := by
  cases ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps => exact ⟨_, rfl⟩

private theorem body_edges (ps : List Piece) (z : ℕ) :
    (↑(chainEdges (body ps ++ [z])) : Multiset Edge) =
      ↑((ps.map Prod.fst).flatMap Leg.edges) + wires z ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨l, m⟩ := p
    obtain ⟨t, ht⟩ := body_start ps z
    have h : chainEdges (body ((l,m) :: ps) ++ [z]) = l.edges ++
        (chainEdges (l.b :: (m ++ [start z (ps.map Prod.fst)])) ++ chainEdges (body ps ++ [z])) := by
      change chainEdges (((l.word ++ m) ++ body ps) ++ [z]) = _
      rw [List.append_assoc, ht, piece_splice]
    rw [h]
    simp only [List.map_cons, List.flatMap_cons, wires, ← Multiset.coe_add, ih]
    ac_rfl

/-- A filled nonempty batch is one simple ring, paid for by its *exact*
multiset of exterior and connector edges. An empty batch costs nothing. -/
theorem filling_cost {P W Z : Finset ℕ} {ls : List Leg} {ps : List Piece}
    (hok : BatchOK P W ls) (h : Filling P Z ls ps) :
    Cost (↑(ls.flatMap Leg.edges) + wires (start 0 ls) ps) 1 := by
  cases ps with
  | nil =>
    have he : ls = [] := h.legs.symm
    subst ls
    exact Cost.zero.mono (by decide)
  | cons p ps =>
    let u := p :: ps
    have hv : (↑(body u) : Multiset ℕ) = ↑(ls.flatMap Leg.word) + ↑(u.flatMap Prod.snd) := by
      rw [body_vertices, h.legs]
    have hn : (body u).Nodup := by
      apply Multiset.coe_nodup.mp
      rw [hv]
      refine Multiset.nodup_add.mpr ⟨hok.1, h.simple, Multiset.disjoint_left.mpr ?_⟩
      intro x hx hm
      obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp hx)
      exact (hok.2 l hl).2.2 x hx (Finset.mem_sdiff.mp (h.inside x hm)).1
    have hlen : 3 ≤ (body u).length := by
      have hm := List.length_pos_iff.mpr (h.nonempty p List.mem_cons_self)
      simp only [u, body, List.flatMap_cons, List.length_append, Leg.word, List.length_cons]
      omega
    have heq : ↑(ls.flatMap Leg.edges) + wires (start 0 ls) u = (↑(ringEdges (body u)) : Multiset Edge) := by
      rw [← h.legs, ← body_edges]
      rfl
    have hg : Good (↑(ls.flatMap Leg.edges) + wires (start 0 ls) u) := Or.inr ⟨body u, hn, hlen, heq⟩
    exact ⟨{_}, by simpa using hg, by simp [u], by simp⟩

end EG.Join
