import FormalConjecturesUtil

/-! # Concatenating distinct vertex fibres around a cycle -/

namespace Erdos184.Portal
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A walk segment with its endpoints as data. -/
structure Segment (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst

namespace Segment

abbrev supp (p : Segment G) := p.walk.support
abbrev edgs (p : Segment G) := p.walk.edges
abbrev Follows (p q : Segment G) := G.Adj p.dst q.src
abbrev link (p q : Segment G) : Sym2 V := s(p.dst,q.src)

/-- The junctions between successive segments (without closing edge). -/
def links {α : Type*} {β : Type*} (f : α → α → β) : List α → List β
  | a :: b :: l => f a b :: links f (b :: l)
  | _ => []

@[simp] lemma links_nil {α β : Type*} (f : α → α → β) : links f [] = [] := rfl
@[simp] lemma links_singleton {α β : Type*} (f : α → α → β) (a : α) :
    links f [a] = [] := rfl
@[simp] lemma links_cons_cons {α β : Type*} (f : α → α → β) (a b : α) (l : List α) :
    links f (a :: b :: l) = f a b :: links f (b :: l) := rfl

/-- Join the segments of a nonempty chain by their indicated junction edges. -/
lemma joinSegments (l : List (Segment G)) (hne : l ≠ []) (hc : l.IsChain Follows) :
    ∃ w : G.Walk (l.head hne).src (l.getLast hne).dst,
      w.support = l.flatMap supp ∧ ∀ e, e ∈ w.edges ↔
        (∃ p ∈ l, e ∈ p.edgs) ∨ e ∈ links link l := by
  match l with
  | [] => contradiction
  | [p] =>
    exact ⟨p.walk, by simp, by simp⟩
  | p :: q :: t =>
    have hpq : G.Adj p.dst q.src := (List.isChain_cons_cons.mp hc).1
    obtain ⟨w, hs, he⟩ := joinSegments (q :: t) (by simp) (List.isChain_cons_cons.mp hc).2
    simp only [List.head_cons, List.getLast_cons_cons] at w ⊢
    use p.walk.append (Walk.cons hpq w)
    constructor
    · rw [Walk.support_append]
      change p.supp ++ w.support = p.supp ++ List.flatMap supp (q :: t)
      exact congrArg (p.supp ++ ·) hs
    · intro e
      rw [Walk.edges_append]
      change e ∈ p.edgs ++ p.link q :: w.edges ↔ _
      simp only [List.mem_append, List.mem_cons, links_cons_cons]
      grind

/-- A circular chain of pairwise vertex-disjoint paths, joined by edges, forms a simple cycle.
We specify all the edges of the resulting cycle. Segments may consist of a single vertex. -/
theorem closeSegments (l : List (Segment G)) (hne : l ≠ []) (hc : l.IsChain Follows)
    (hclose : (l.getLast hne).Follows (l.head hne))
    (hs : ∀ p ∈ l, p.walk.IsPath)
    (hd : l.Pairwise fun p q ↦ p.supp.Disjoint q.supp)
    (hl : 3 ≤ (l.flatMap supp).length) :
    ∃ w : G.Walk (l.getLast hne).dst (l.getLast hne).dst,
      w.IsCycle ∧ ∀ e, e ∈ w.edges ↔
        (∃ p ∈ l, e ∈ p.edgs) ∨ e ∈ links link l ∨ e = link (l.getLast hne) (l.head hne) := by
  obtain ⟨p, hp, he⟩ := joinSegments l hne hc
  have hp' : p.IsPath := Walk.IsPath.mk' (by
    rw [hp]
    exact List.nodup_flatMap.mpr ⟨fun s hs' ↦ (hs s hs').support_nodup, hd⟩)
  have hlen : 3 ≤ p.length + 1 := by simpa [← hp] using hl
  use Walk.cons hclose p
  constructor
  · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    simpa using And.intro hp' hlen
  · intro e
    simp [Walk.edges_cons, he, or_comm, or_left_comm]

/-- Junctions are exactly the consecutive-index pairs of a list. -/
lemma mem_links_iff {α β : Type*} (f : α → α → β) (l : List α) (e : β) :
    e ∈ links f l ↔ ∃ (i : ℕ) (h : i+1 < l.length), e = f (l[i]'(by omega)) l[i+1] := by
  match l with
  | [] | [_] => simp
  | p :: q :: t =>
    rw [links_cons_cons, List.mem_cons, mem_links_iff f (q :: t)]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨i+1, by simpa using hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, by simpa using hi, rfl⟩

lemma length_le_length_flatMap_supp (l : List (Segment G)) :
    l.length ≤ (l.flatMap supp).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : 0 < p.supp.length := List.length_pos_iff.mpr (Walk.support_ne_nil _)
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

/-- Indexed variant of `closeSegments`: one segment per vertex of a cyclic index type.
The output cycle's edges are exactly all links and all internal segment edges. -/
theorem closeFin {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Segment G)
    (hlink : ∀ i, (p i).Follows (p (finRotate n i)))
    (hpath : ∀ i, (p i).walk.IsPath)
    (hdis : Pairwise fun i j ↦ (p i).supp.Disjoint (p j).supp) :
    ∃ c : Cycle G, ∀ e, e ∈ c.edges ↔
      (∃ i, e ∈ (p i).edgs) ∨ ∃ i, e = (p i).link (p (finRotate n i)) := by
  cases n with
  | zero => omega
  | succ n =>
    have ne : List.ofFn p ≠ [] := List.ofFn_eq_nil_iff.not.mpr (by omega)
    have hi : (List.ofFn p).IsChain Follows := by
      rw [List.isChain_ofFn]
      intro i h
      simpa only [finRotate_of_lt (show i < n by omega)] using hlink ⟨i, by omega⟩
    have hh : (List.ofFn p).head ne = p 0 := List.head_ofFn ne
    have hh' : (List.ofFn p).getLast ne = p (Fin.last n) := List.getLast_ofFn_succ _
    have hclose : ((List.ofFn p).getLast ne).Follows ((List.ofFn p).head ne) := by
      rw [hh, hh', ← finRotate_last]
      exact hlink _
    obtain ⟨w, hw, he⟩ := closeSegments (List.ofFn p) ne hi hclose
      (List.forall_mem_ofFn_iff.mpr hpath) (List.pairwise_ofFn.mpr fun i j h ↦ hdis (ne_of_lt h))
      ((show 3 ≤ (List.ofFn p).length by simpa using hn).trans (length_le_length_flatMap_supp _))
    refine ⟨⟨_,w,hw⟩, fun e ↦ ?_⟩
    change e ∈ w.edges ↔ _
    rw [he, hh, hh', mem_links_iff]
    simp only [List.mem_ofFn, List.length_ofFn, List.getElem_ofFn]
    constructor
    · rintro (⟨s,⟨i,rfl⟩,hi⟩ | ⟨i, h, hh⟩ | h)
      · exact Or.inl ⟨i,hi⟩
      · exact Or.inr ⟨⟨i, by omega⟩, by simpa only [finRotate_of_lt (show i < n by omega)] using hh⟩
      · exact Or.inr ⟨Fin.last n, by simpa only [finRotate_last] using h⟩
    · rintro (⟨i, hi⟩ | ⟨⟨i, h⟩, rfl⟩)
      · exact Or.inl ⟨p i,⟨i,rfl⟩,hi⟩
      · by_cases h' : i < n
        · exact Or.inr (Or.inl ⟨i, by omega, by rw [finRotate_of_lt h']⟩)
        · have : i = n := by omega
          subst i
          exact Or.inr (Or.inr (by rw [finRotate_last']; rfl))

end Segment
end Erdos184.Portal
