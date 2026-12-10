import FormalConjecturesUtil

/-! # Marking and rerouting labels of polygonal book palettes

A page at a central edge is a three-step path with two inner vertices. Each page charges at
most one end of the edge: a charge is made only when that end and the far vertex have many
common neighbors. In this event the other vertex can be chosen *after* all the fixed vertices
of all books have been placed. The charged end is the only one where the far label can be
persistent. The book therefore has an orientation with few persistent far labels. -/

namespace Erdos713.Reroute

open Fintype Finset SimpleGraph
open scoped Classical
variable {V : Type*} {J : Type*} {I : Type*} {r : ℕ}

/-- Labels of a book: `root b` is one end of the central edge; `port b j` is its neighbor
in the `j`-th page. The Bool argument lets the same palette be looked at in either direction. -/
structure Raw (V : Type*) (r : ℕ) where
  root : Bool → V
  port : Bool → Fin r → V

def Raw.Legal (P : Raw V r) (G : SimpleGraph V) : Prop :=
  (∀ b, G.Adj (P.root b) (P.root (!b))) ∧
  (∀ b j, G.Adj (P.root b) (P.port b j)) ∧
    ∀ b j, G.Adj (P.port b j) (P.port (!b) j)

/-- Index of all physical vertex labels of an unmarked book, including the central edge. -/
abbrev Slot (r : ℕ) := Bool ⊕ (Bool × Fin r)

def Raw.label (P : Raw V r) : Slot r → V := Sum.elim P.root fun j ↦ P.port j.1 j.2

def Raw.Separated (P : Raw V r) : Prop := Function.Injective P.label

theorem Raw.root_ne_port (P : Raw V r) (h : P.Separated) (b c : Bool) (j : Fin r) :
    P.root b ≠ P.port c j := by
  intro eq
  have he := h (show P.label (.inl b) = P.label (.inr (c,j)) from eq)
  cases he

noncomputable def cn [Fintype V] (G : SimpleGraph V) (x y : V) : Finset V :=
  {z | G.Adj x z ∧ G.Adj y z}

@[simp] theorem mem_cn [Fintype V] {G : SimpleGraph V} {x y z : V} :
    z ∈ cn G x y ↔ G.Adj x z ∧ G.Adj y z := by classical simp [cn]

/-- Edges used by this palette; a bound on occupancy of these tokens makes returns along
edges in the same orientation unlikely. -/
noncomputable def Raw.edges (P : Raw V r) : Finset (Sym2 V) :=
  insert s(P.root false, P.root true) <|
    (univ.image fun t : Bool × Fin r ↦ s(P.root t.1, P.port t.1 t.2)) ∪
      (univ.image fun j : Fin r ↦ s(P.port false j, P.port true j))

theorem Raw.root_port_mem_edges (P : Raw V r) (b : Bool) (j : Fin r) :
    s(P.root b, P.port b j) ∈ P.edges := by
  classical
  exact mem_insert_of_mem <| mem_union_left _ (mem_image.mpr ⟨(b,j), mem_univ _, rfl⟩)

theorem Raw.root_root_mem_edges (P : Raw V r) (b : Bool) :
    s(P.root b, P.root (!b)) ∈ P.edges := by
  classical
  cases b <;> simp [Raw.edges, eq_comm]

section Marks

variable [Fintype V] (G : SimpleGraph V) (T : ℕ) (P : Raw V r)

/-- Deterministic tie-breaking matters only if both diagonals have many completions:
we can release just one inner vertex and still charge at most one orientation. -/
noncomputable def claim (j : Fin r) : Option Bool :=
  if T < #(cn G (P.root false) (P.port true j)) then some false
  else if T < #(cn G (P.root true) (P.port false j)) then some true else none

/-- Indices of the persistent far ports when this book is viewed from side `b`. For these
pages the near port is released, and for charges to `!b` the far port is released. -/
noncomputable def marked (b : Bool) : Finset (Fin r) := {j | claim G T P j = some b}

@[simp] theorem mem_marked {b : Bool} {j : Fin r} :
    j ∈ marked G T P b ↔ claim G T P j = some b := by
  classical simp [marked]

theorem marked_disjoint (b : Bool) : Disjoint (marked G T P b) (marked G T P (!b)) := by
  classical
  refine Finset.disjoint_left.mpr fun j h hj ↦ ?_
  have h1 := (mem_marked G T P).mp h
  have h2 := (mem_marked G T P).mp hj
  exact Bool.not_ne_self b (Option.some.inj (h2.symm.trans h1))

theorem exists_light : ∃ b, #(marked G T P b) ≤ r / 2 := by
  classical
  have h := Finset.card_union_of_disjoint (marked_disjoint G T P false)
  have h' := Finset.card_le_univ (marked G T P false ∪ marked G T P true)
  simp only [Bool.not_false, Fintype.card_fin] at h h'
  rw [h] at h'
  by_cases hl : #(marked G T P false) ≤ r/2
  · exact ⟨false, hl⟩
  · exact ⟨true, by omega⟩

theorem many_of_mem_marked {b : Bool} {j : Fin r} (h : j ∈ marked G T P b) :
    T < #(cn G (P.root b) (P.port (!b) j)) := by
  rw [mem_marked, claim] at h
  cases b <;> split_ifs at h <;> simp_all

theorem small_of_unclaimed {j : Fin r} (h : claim G T P j = none) (b : Bool) :
    #(cn G (P.root b) (P.port (!b) j)) ≤ T := by
  rw [claim] at h
  cases b <;> split_ifs at h <;> simp_all

/-- Labels that can be kept while looking from `b`, apart from persistent return labels.
Include the central-edge partner (the anchor). The central vertex itself is not included. -/
noncomputable def diffuse (b : Bool) : Finset V :=
  insert (P.root (!b)) (({j | j ∉ marked G T P b} : Finset (Fin r)).image (P.port b) ∪
    ((univ.filter fun j ↦ claim G T P j = none).image (P.port (!b))))

noncomputable def rigid (b : Bool) : Finset V := (marked G T P b).image (P.port (!b))

theorem card_rigid_le (b : Bool) : #(rigid G T P b) ≤ #(marked G T P b) :=
  Finset.card_image_le

theorem rigid_subset {b : Bool} {w : V} (h : w ∈ rigid G T P b) (hs : P.Separated) :
    P.root b ≠ w ∧ T < #(cn G (P.root b) w) := by
  classical
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  exact ⟨P.root_ne_port hs _ _ _, many_of_mem_marked G T P hj⟩

/-- Every retained port is either a diffuse label or a rigid label; every missing port has
many independent replacements. A port vanishes precisely on charges to its own end. -/
theorem retained_port {b c : Bool} {j : Fin r} (h : j ∉ marked G T P c) :
    P.port c j ∈ diffuse G T P b ∪ rigid G T P b := by
  classical
  by_cases hbc : c = b
  · subst c
    apply mem_union_left
    apply mem_insert_of_mem
    apply mem_union_left
    exact mem_image.mpr ⟨j, by simpa using h, rfl⟩
  · have he : c = !b := Bool.eq_not_iff.mpr hbc
    subst c
    by_cases hh : j ∈ marked G T P b
    · exact mem_union_right _ (mem_image.mpr ⟨j,hh,rfl⟩)
    · have hz : claim G T P j = none := by
        rw [mem_marked] at h hh
        cases h' : claim G T P j with
        | none => rfl
        | some t => cases t <;> cases b <;> simp_all
      apply mem_union_left
      apply mem_insert_of_mem
      apply mem_union_right
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩

end Marks

section Anchors
variable [Fintype V] (G : SimpleGraph V) (T L : ℕ) (x : V) (A : Finset V)
  (p : V → Raw V r) (b : V → Bool)

/-- Uniform-anchor marginal. For each legal `a ∈ A`, the start of `p a` viewed from `b a` is
`x`, and its central-edge partner is `a`. Suppose each physical edge token occurs among at
most `L` palettes. Then every possible diffuse label belongs to at most `L+T` choices.
Crucially, no factor depending on the number of vertices is paid; even a highly reused
twin label does not affect this estimate. -/
theorem count_diffuse
    (hx : ∀ a ∈ A, (p a).root (b a) = x)
    (ha : ∀ a ∈ A, (p a).root (!(b a)) = a)
    (hG : ∀ a ∈ A, (p a).Legal G)
    (hload : ∀ w, #(A.filter fun a ↦ s(x,w) ∈ (p a).edges) ≤ L) (w : V) :
    #(A.filter fun a ↦ w ∈ diffuse G T (p a) (b a)) ≤ L + T := by
  classical
  let E := A.filter fun a ↦ s(x,w) ∈ (p a).edges
  let C := if #(cn G x w) ≤ T then cn G x w else ∅
  have hC : #C ≤ T := by dsimp [C]; split_ifs <;> simp_all
  apply (Finset.card_le_card (t := E ∪ C) ?_).trans
  · exact (card_union_le ..).trans (Nat.add_le_add (hload w) hC)
  intro a ham
  obtain ⟨ham,ha'⟩ := Finset.mem_filter.mp ham
  rw [diffuse, ha a ham] at ha'
  rcases Finset.mem_insert.mp ha' with hw | hc
  · apply mem_union_left
    apply mem_filter.mpr ∘ And.intro ham
    simpa [hx a ham, ha a ham, hw] using (p a).root_root_mem_edges (b a)
  rcases Finset.mem_union.mp hc with hc | hc
  · obtain ⟨j, _, hw⟩ := Finset.mem_image.mp hc
    apply mem_union_left
    apply mem_filter.mpr ∘ And.intro ham
    simpa only [hx a ham, hw] using (p a).root_port_mem_edges (b a) j
  · obtain ⟨j,hj,hw⟩ := Finset.mem_image.mp hc
    have hz := (Finset.mem_filter.mp hj).2
    have hs := small_of_unclaimed G T (p a) hz (b a)
    rw [hx a ham, hw] at hs
    apply mem_union_right
    dsimp [C]
    rw [if_pos hs, mem_cn]
    constructor
    · simpa only [hx a ham,ha a ham] using (hG a ham).1 (b a)
    · simpa only [ha a ham,hw] using ((hG a ham).2.1 (!(b a)) j).symm

omit [Fintype V] in
/-- Transfer an unoriented edge-cap from assignments on actual physical edge tokens. -/
theorem local_load {L : ℕ} {E : Finset (Sym2 V)} (x : V) (A : Finset V)
    (tokens : Sym2 V → Finset (Sym2 V)) (h : ∀ a ∈ A, s(x,a) ∈ E)
    (hglob : ∀ w, #(E.filter fun e ↦ s(x,w) ∈ tokens e) ≤ L) (w : V) :
    #(A.filter fun a ↦ s(x,w) ∈ tokens s(x,a)) ≤ L := by
  classical
  apply (Finset.card_le_card_of_injOn (t := E.filter fun e ↦ s(x,w) ∈ tokens e)
      (fun a ↦ s(x,a)) ?_ ?_).trans (hglob w)
  · intro a h'
    obtain ⟨ha,hw⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨h a ha,hw⟩
  · intro a _ b _ hab
    rcases Sym2.eq_iff.mp hab with h' | h'
    · exact h'.2
    · exact h'.2.trans h'.1

end Anchors
end Erdos713.Reroute
