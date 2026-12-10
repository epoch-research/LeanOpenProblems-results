import Submission.EGBase
/-! # Edge and endpoint bags for augmenting simple path decompositions -/

namespace EG.PathPack
variable {V : Type*}

/-- Edge multiset of a vertex sequence, retaining multiplicity. -/
def edges : List V → Multiset (Sym2 V)
  | a :: b :: l => {s(a,b)} + edges (b :: l)
  | _ => 0

def first (l : List V) : Multiset V := l.head?.elim 0 fun x => {x}
def ends (l : List V) : Multiset V := first l + first l.reverse

@[simp] theorem first_cons (a : V) (l : List V) : first (a::l) = {a} := rfl
@[simp] theorem first_nil : first ([] : List V) = 0 := rfl
@[simp] theorem ends_reverse (l : List V) : ends l.reverse = ends l := by
  simp [ends, add_comm]

theorem edges_pivot (p q : List V) (u : V) :
    edges (p ++ u::q) = edges (p ++ [u]) + edges (u::q) := by
  induction p with
  | nil => simp [edges]
  | cons a p ih => cases p with
    | nil => simp [edges]
    | cons b p =>
      simpa only [List.cons_append, edges, add_assoc] using congrArg ({s(a,b)} + ·) ih

@[simp] theorem edges_reverse (p : List V) : edges p.reverse = edges p := by
  match p with
  | [] | [_] => simp [edges]
  | a::b::p =>
    have ih := edges_reverse (b::p)
    simp only [List.reverse_cons] at ih ⊢
    rw [List.append_assoc, List.singleton_append, edges_pivot, ih]
    simp only [edges, add_zero]; rw [Sym2.eq_swap (a:=b) (b:=a), add_comm]

@[simp] theorem edges_toFinset [DecidableEq V] (p : List V) : (edges p).toFinset = pathEdges p := by
  match p with
  | [] | [_] => simp [edges, pathEdges]
  | a::b::p => simp [edges, pathEdges, edges_toFinset (b::p)]

/-- A path through `u` consists of two outward arms. -/
def joinAt (u : V) (p : List V × List V) := p.1.reverse ++ u :: p.2

theorem edges_joinAt (u : V) (p q : List V) :
    edges (joinAt u (p,q)) = edges (u::p) + edges (u::q) := by
  unfold joinAt; rw [edges_pivot]; simpa using
    congrArg (· + edges (u :: q)) (edges_reverse (u :: p))

def tip (u : V) (p : List V) : V := p.getLast?.getD u

theorem first_join (u : V) (p q : List V) : first (joinAt u (p,q)) = {tip u p} := by
  simp only [joinAt, first, List.head?_append, List.head?_reverse, List.head?_cons, tip]
  cases p.getLast? <;> rfl

theorem reverse_joinAt (u : V) (p q : List V) : (joinAt u (p,q)).reverse = joinAt u (q,p) := by
  simp [joinAt]

theorem ends_joinAt (u : V) (p q : List V) :
    ends (joinAt u (p,q)) = {tip u p} + {tip u q} := by
  rw [ends, first_join, reverse_joinAt, first_join]

/-- A nonempty arm records its root neighbor and its outside endpoint. -/
def slot (p : List V) : Multiset (V × V) := match p.head?, p.getLast? with
  | some a, some b => {(a,b)}
  | _, _ => 0

@[simp] theorem slot_nil : slot ([] : List V) = 0 := rfl
@[simp] theorem slot_cons (a : V) (p : List V) : slot (a::p) = {(a, p.getLast?.getD a)} := by
  simp [slot, List.getLast?_cons]

def pad (u : V) (p : List V) : Multiset V := if p = [] then {u} else 0

theorem tip_parts (u : V) (p : List V) : ({tip u p} : Multiset V) = pad u p + (slot p).map Prod.snd := by
  cases p <;> simp [pad, tip, List.getLast?_cons]

theorem edges_arm (u : V) (p : List V) :
    edges (u::p) = edges p + ((slot p).map Prod.fst).map (fun w => s(u,w)) := by
  cases p with
  | nil => simp [edges]
  | cons a p => rw [edges]; simp [add_comm]

abbrev AList (V : Type*) := Multiset (List V × List V)

/-- Total of `f` over both arms of each pair. -/
def total {W : Type*} (f : List V → Multiset W) (A : AList V) : Multiset W :=
  Multiset.bind A (fun p => f p.1 + f p.2)

theorem edge_parts (u : V) (A : AList V) :
    ((Multiset.map (joinAt u) A).bind edges) = total edges A +
        ((total slot A).map Prod.fst).map (fun w => s(u,w)) := by
  induction A using Multiset.induction_on with
  | empty => simp [total]
  | cons p a ih =>
    rcases p with ⟨p,q⟩
    simp only [Multiset.map_cons, Multiset.cons_bind, edges_joinAt, edges_arm]
    rw [ih]; simp only [total, Multiset.cons_bind, Multiset.map_add]; ac_rfl

theorem end_parts (u : V) (A : AList V) :
    ((Multiset.map (joinAt u) A).bind ends) = total (pad u) A + (total slot A).map Prod.snd := by
  induction A using Multiset.induction_on with
  | empty => simp [total]
  | cons p a ih =>
    rcases p with ⟨p,q⟩
    simp only [Multiset.map_cons, Multiset.cons_bind, ends_joinAt, tip_parts]
    rw [ih]; simp only [total, Multiset.cons_bind, Multiset.map_add]; ac_rfl

theorem mem_total_pad {u x : V} {A : AList V} (h : x ∈ total (pad u) A) : x = u := by
  obtain ⟨⟨p,q⟩, _, h⟩ := Multiset.mem_bind.mp h
  rcases Multiset.mem_add.mp h with h|h <;> unfold pad at h <;> split at h <;> simp_all

/-- Split a path system at an anchor. -/
theorem split_at (D : Multiset (List V)) (u : V) :
    ∃ (F : Multiset (List V)) (A : AList V), D = F + A.map (joinAt u) ∧ ∀ p ∈ F, u ∉ p := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | cons p D ih =>
    obtain ⟨F,A,rfl,h⟩ := ih
    by_cases hp : u ∈ p
    · obtain ⟨a,b,rfl⟩ := List.append_of_mem hp
      exact ⟨F,(a.reverse,b) ::ₘ A,by simp [joinAt], h⟩
    · exact ⟨p::ₘF,A,by simp,by simpa [hp] using h⟩

variable [DecidableEq V]
def turn (S : Finset V) (p : List V) : List V := if ∃ w ∈ p.head?, w ∈ S then p.reverse else p
def swapAt (S : Finset V) (s : V × V) := if s.1 ∈ S then s.swap else s
def turnPair (S : Finset V) (p : List V × List V) := (turn S p.1, turn S p.2)

theorem turn_perm (S : Finset V) (p : List V) : (turn S p).Perm p := by
  unfold turn; split <;> simp

theorem joinAt_turn_nodup (u : V) (S : Finset V) (p : List V × List V)
    (hp : (joinAt u p).Nodup) : (joinAt u (turnPair S p)).Nodup := by
  obtain ⟨p,q⟩ := p
  apply List.Perm.nodup_iff _ |>.2 hp
  exact (((List.reverse_perm _).trans (turn_perm S p)).trans (List.reverse_perm p).symm).append
    ((turn_perm S q).cons u)

@[simp] theorem edges_turn (S : Finset V) (p : List V) : edges (turn S p) = edges p := by
  unfold turn; split <;> simp
@[simp] theorem pad_turn (u : V) (S : Finset V) (p : List V) : pad u (turn S p) = pad u p := by
  unfold turn pad; split <;> simp

theorem slot_turn (S : Finset V) (p : List V) : slot (turn S p) = (slot p).map (swapAt S) := by
  cases p with
  | nil => simp [turn, slot]
  | cons a p =>
    by_cases h : a ∈ S <;>
      simp [turn, h, slot, List.getLast?_cons, swapAt, Prod.swap]

theorem turn_parts_edges (S : Finset V) (A : AList V) :
    total edges (A.map (turnPair S)) = total edges A := by
  simp [total, Multiset.bind_map, turnPair]

theorem turn_parts_pad (u : V) (S : Finset V) (A : AList V) :
    total (pad u) (A.map (turnPair S)) = total (pad u) A := by
  simp [total, Multiset.bind_map, turnPair]

theorem turn_parts_slot (S : Finset V) (A : AList V) :
    total slot (A.map (turnPair S)) = (total slot A).map (swapAt S) := by
  simp [total, Multiset.bind_map, Multiset.map_bind, turnPair, slot_turn]

end EG.PathPack
