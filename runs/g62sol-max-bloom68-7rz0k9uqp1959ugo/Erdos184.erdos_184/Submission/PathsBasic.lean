import FormalConjecturesUtil

/-!
# Edge and endpoint multisets of path systems

We keep the paths indexed, and record their edges with multiplicity. Equality of
this multiset with the edge finset of a graph encodes an edge partition.
-/

namespace Erdos184.Paths

open SimpleGraph
open scoped BigOperators

universe u i

variable {V : Type u} {G : SimpleGraph V} {I : Type i}

/-- A nonempty simple path, with a chosen orientation. -/
structure Piece (G : SimpleGraph V) where
  start : V
  finish : V
  walk : G.Walk start finish
  simple : walk.IsPath
  ne : start ≠ finish

namespace Piece

/-- The two endpoint slots of a piece, numbered `false` and `true`. -/
def endpoint (p : Piece G) (b : Bool) : V := if b then p.finish else p.start

/-- The edges of a piece, forgetting their traversal order. -/
def edges (p : Piece G) : Multiset (Sym2 V) := p.walk.edges

/-- The two endpoints of a piece, forgetting their order. -/
def ends (p : Piece G) : Multiset V := {p.start} + {p.finish}

lemma not_nil (p : Piece G) : ¬p.walk.Nil := fun h => p.ne (p.simple.nil_iff_eq.mp h)

/-- Reverse the orientation of a piece. -/
def reverse (p : Piece G) : Piece G :=
  ⟨p.finish, p.start, p.walk.reverse, p.simple.reverse, p.ne.symm⟩

@[simp] lemma edges_reverse (p : Piece G) : p.reverse.edges = p.edges := by
  simp [edges, reverse, Walk.edges_reverse]

@[simp] lemma ends_reverse (p : Piece G) : p.reverse.ends = p.ends := add_comm _ _

@[simp] lemma endpoint_reverse (p : Piece G) (b : Bool) :
    p.reverse.endpoint b = p.endpoint (!b) := by cases b <;> rfl

lemma mem_edges_iff (p : Piece G) (e : Sym2 V) : e ∈ p.edges ↔ e ∈ p.walk.edgeSet := Iff.rfl

lemma ends_eq_sum (p : Piece G) : p.ends = ∑ b : Bool, ({p.endpoint b} : Multiset V) := by
  rw [Fintype.sum_bool]
  exact add_comm _ _

end Piece

variable [Fintype I]

/-- The multiset of all edges in an indexed family of nonempty paths. -/
def edgeBag (P : I → Piece G) : Multiset (Sym2 V) := ∑ j, (P j).edges

/-- The multiset of all endpoints in an indexed family of nonempty paths. -/
def endBag (P : I → Piece G) : Multiset V := ∑ j, (P j).ends

open scoped Classical in
/-- The number of endpoint occurrences of a vertex in the path system. -/
noncomputable def endpointCount (P : I → Piece G) (v : V) : ℕ := (endBag P).count v

open scoped Classical in
/-- An edge partition into paths. Edges in the graph have multiplicity exactly one. -/
def IsDecomposition [Fintype V] (P : I → Piece G) : Prop := edgeBag P = G.edgeFinset.val

lemma mem_edgeBag {P : I → Piece G} {e : Sym2 V} :
    e ∈ edgeBag P ↔ ∃ j, e ∈ (P j).walk.edgeSet := by
  simp [edgeBag, Piece.mem_edges_iff]

lemma unique_of_nodup_edgeBag {P : I → Piece G} (hP : (edgeBag P).Nodup)
    {e : Sym2 V} {a b : I} (ha : e ∈ (P a).walk.edgeSet) (hb : e ∈ (P b).walk.edgeSet) : a = b := by
  classical
  by_contra h
  unfold edgeBag at hP
  rw [← Finset.sum_erase_add Finset.univ (fun j => (P j).edges) (Finset.mem_univ a)] at hP
  have hb' : e ∈ ∑ j ∈ Finset.univ.erase a, (P j).edges :=
    Multiset.mem_sum.mpr ⟨b, by simp [Ne.symm h], hb⟩
  exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hP).2.2 hb' ha

/-- The multiset condition gives edge coverage and edge-disjointness, in terms of walk edge sets. -/
theorem IsDecomposition.existsUnique [Fintype V] {P : I → Piece G} (h : IsDecomposition P)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃! j, e ∈ (P j).walk.edgeSet := by
  classical
  unfold IsDecomposition at h
  have hem : e ∈ edgeBag P := by rw [h]; simpa using he
  obtain ⟨j, hj⟩ := mem_edgeBag.mp hem
  refine ⟨j, hj, fun l hl => unique_of_nodup_edgeBag ?_ hl hj⟩
  rw [h]
  exact Finset.nodup _

/-- Edge sets of distinct pieces in a decomposition are disjoint. -/
theorem IsDecomposition.disjoint [Fintype V] {P : I → Piece G} (h : IsDecomposition P)
    {j l : I} (hne : j ≠ l) : Disjoint (P j).walk.edgeSet (P l).walk.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e hj hl
  apply hne
  apply unique_of_nodup_edgeBag _ hj hl
  unfold IsDecomposition at h
  rw [h]
  exact Finset.nodup _

lemma endBag_eq_sum_slots (P : I → Piece G) :
    endBag P = ∑ s : I × Bool, ({(P s.1).endpoint s.2} : Multiset V) := by
  simp_rw [endBag, Fintype.sum_prod_type, Piece.ends_eq_sum]

open scoped Classical in
lemma endpointCount_eq_card (P : I → Piece G) (v : V) :
    endpointCount P v = (Finset.univ.filter (fun s : I × Bool => (P s.1).endpoint s.2 = v)).card := by
  classical
  simp only [endpointCount, endBag_eq_sum_slots, Multiset.count_sum', Multiset.count_singleton,
    eq_comm (a := v), Finset.card_filter]

/-- The sum of endpoint multiplicities is twice the number of paths. -/
theorem sum_endpointCount [Fintype V] (P : I → Piece G) :
    ∑ v, endpointCount P v = 2 * Fintype.card I := by
  classical
  rw [show (∑ v, endpointCount P v) = (endBag P).card by
    exact Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)]
  rw [endBag_eq_sum_slots]
  simp [Multiset.card_sum]
  omega

/-- Add one piece to the start of a family indexed by `Fin`. -/
def cons {k : ℕ} (p : Piece G) (P : Fin k → Piece G) : Fin (k + 1) → Piece G := Fin.cons p P

@[simp] lemma edgeBag_cons {k : ℕ} (p : Piece G) (P : Fin k → Piece G) :
    edgeBag (cons p P) = p.edges + edgeBag P := by
  simp [edgeBag, Fin.sum_univ_succ, cons]

@[simp] lemma endBag_cons {k : ℕ} (p : Piece G) (P : Fin k → Piece G) :
    endBag (cons p P) = p.ends + endBag P := by
  simp [endBag, Fin.sum_univ_succ, cons]

lemma sum_balance {M : Type*} [AddCommMonoid M] (f g : I → M) (j : I) (a b : M)
    (hoff : ∀ l ≠ j, g l = f l) (hj : g j + a = f j + b) :
    (∑ l, g l) + a = (∑ l, f l) + b := by
  classical
  have hrest : (∑ l ∈ Finset.univ.erase j, g l) = ∑ l ∈ Finset.univ.erase j, f l :=
    Finset.sum_congr rfl (fun l hl => hoff l (Finset.mem_erase.mp hl).1)
  rw [← Finset.sum_erase_add _ g (Finset.mem_univ j), ← Finset.sum_erase_add _ f (Finset.mem_univ j),
    add_assoc, add_assoc, hrest, hj]

lemma nodup_of_swap {α : Type*} {A B : Multiset α} {a b : α}
    (hA : A.Nodup) (ha : a ∉ A) (h : B + {b} = A + {a}) : B.Nodup ∧ b ∉ B := by
  have h' : (A + {a}).Nodup := by simp [Multiset.nodup_add, Multiset.disjoint_right, hA, ha]
  have h'' := Multiset.nodup_add.mp (h ▸ h' : (B + {b}).Nodup)
  exact ⟨h''.1, fun hb => Multiset.disjoint_left.mp h''.2.2 hb (by simp)⟩

end Erdos184.Paths
