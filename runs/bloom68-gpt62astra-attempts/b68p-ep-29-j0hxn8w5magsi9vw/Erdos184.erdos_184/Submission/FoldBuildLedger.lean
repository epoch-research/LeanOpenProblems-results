import Submission.Select
import Submission.Separation

/-!
# Exact physical edge ledger for a boundary fold

`S` is the residual of the *boundary graph*, not of the whole host. Everything
outside the internal and boundary graphs is untouched. The only exceptional
edges of `S` are those between `D` and `X`.
-/
namespace EG184.FoldBuild
open Finset SimpleGraph

variable {V : Type*}

/-- The spanning graph of edges internal to `P` (vertices outside `P` are isolates). -/
def inside (G : SimpleGraph V) (P : Finset V) : SimpleGraph V := G.between P P

/-- Only the `A`–`Pᶜ` crossings, in the original ambient vertex type. -/
def boundary (G : SimpleGraph V) (A P : Finset V) : SimpleGraph V := G.between A (P : Set V)ᶜ

/-- Edges neither set aside on `P` nor passed to the sparse boundary step. -/
def untouched (G : SimpleGraph V) (A P : Finset V) : SimpleGraph V :=
  G \ (inside G P ⊔ boundary G A P)

/-- Ordinary payload on the *original* vertex type, before applying the fold. -/
def ordinary (G S : SimpleGraph V) (A P D X : Finset V) : SimpleGraph V :=
  untouched G A P ⊔ (S \ S.between D X)

private theorem mk_mem_edges (L : SimpleGraph V) [Fintype L.edgeSet] (x y : V) :
    s(x,y) ∈ L.edgeFinset ↔ L.Adj x y := mem_edgeFinset.trans L.mem_edgeSet

theorem inside_edgeFinset (G : SimpleGraph V) (P : Finset V) [Fintype (inside G P).edgeSet] :
    (inside G P).edgeFinset = edgesWithin G P := by
  ext e
  induction e using Sym2.inductionOn with | _ x y =>
  rw [mk_mem_edges, mk_mem_edgesWithin, inside, between_adj]
  simp only [mem_coe, or_self]
  tauto

open scoped Classical in
/-- The selector count is *unoriented*: summing degrees only on `A` counts
all boundary edges exactly once, including with isolates in the ambient graph. -/
theorem boundary_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) {A P : Finset V}
    (hAP : A ⊆ P) [Fintype (boundary G A P).edgeSet] :
    (boundary G A P).edgeFinset.card = EG184Rich.cut G A Pᶜ := by
  have hb : (boundary G A P).IsBipartiteWith A (↑(Pᶜ) : Set V) := by
    rw [coe_compl]
    exact between_isBipartiteWith (Set.disjoint_left.mpr fun _ hx ho => ho (hAP hx))
  have hcount : (boundary G A P).edgeFinset.card = ∑ x ∈ A, (boundary G A P).degree x := by
    convert! (isBipartiteWith_sum_degrees_eq_card_edges hb).symm using 3
  rw [hcount, EG184Rich.cut]
  apply sum_congr rfl
  intro x hx
  rw [← card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset hb hx]
  apply congrArg Finset.card (filter_congr _)
  intro y hy
  exact ⟨And.left, fun h => ⟨h, Or.inl ⟨hx, mem_compl.mp hy⟩⟩⟩

variable {G S : SimpleGraph V} {A P Z : Finset V} {x y : V}

/-- No untouched edge has an endpoint in `A`. -/
theorem untouched_not_at (hAP : A ⊆ P) (hx : x ∈ A) : ¬(untouched G A P).Adj x y := by
  rintro ⟨h, hn⟩
  by_cases hy : y ∈ P
  · exact hn (Or.inl ⟨h, Or.inl ⟨hAP hx, hy⟩⟩)
  · exact hn (Or.inr ⟨h, Or.inl ⟨hx, hy⟩⟩)

theorem residual_outside (hAP : A ⊆ P) (hS : S ≤ boundary G A P) (hx : x ∈ A)
    (hs : S.Adj x y) : y ∉ P := by
  rcases (hS hs).2 with h | h
  · exact h.2
  · exact False.elim (h.1 (hAP hx))

/-- Exact ordinary star at a port. Shared vertices on the *outside* shore
are excluded only here, not from all genuine edges. -/
theorem ordinary_at_port [DecidableEq V] (hAP : A ⊆ P) (hS : S ≤ boundary G A P) (hx : x ∈ A \ Z) :
    (ordinary G S A P (A \ Z) (Z \ P)).Adj x y ↔ S.Adj x y ∧ y ∉ Z := by
  have hA := (mem_sdiff.mp hx).1
  constructor
  · rintro (h | ⟨hs, hn⟩)
    · exact False.elim (untouched_not_at hAP hA h)
    · exact ⟨hs, fun hy => hn ⟨hs, Or.inl ⟨hx, mem_sdiff.mpr
        ⟨hy, residual_outside hAP hS hA hs⟩⟩⟩⟩
  · rintro ⟨hs, hy⟩
    refine Or.inr ⟨hs, ?_⟩
    rintro ⟨_, h | h⟩
    · exact hy (mem_sdiff.mp h.2).1
    · exact (mem_sdiff.mp h.1).2 (hAP hA)

/-- In particular *every* surviving boundary edge at a shared vertex of `A`
remains in the ordinary graph. The fold leaves that vertex genuine. -/
theorem ordinary_at_shared [DecidableEq V] (hAP : A ⊆ P) (hA : x ∈ A) (hz : x ∈ Z) (hs : S.Adj x y) :
    (ordinary G S A P (A \ Z) (Z \ P)).Adj x y := by
  refine Or.inr ⟨hs, ?_⟩
  rintro ⟨_, h | h⟩
  · exact (mem_sdiff.mp h.1).2 hz
  · exact (mem_sdiff.mp h.1).2 (hAP hA)

/-- A four-part disjoint union, with disjointness in the order needed for
three successive applications of `Packs.union`. -/
structure Inventory {α : Type*} [DecidableEq α] (total inner ord exc paid : Finset α) : Prop where
  eq_union : total = inner ∪ ord ∪ exc ∪ paid
  disjoint_ord : Disjoint inner ord
  disjoint_exc : Disjoint (inner ∪ ord) exc
  disjoint_paid : Disjoint (inner ∪ ord ∪ exc) paid

private theorem partition_ledger {α : Type*} [DecidableEq α] {g i b s e : Finset α}
    (hi : i ⊆ g) (hb : b ⊆ g) (hs : s ⊆ b) (he : e ⊆ s) (hd : Disjoint i b) :
    Inventory g i ((g \ (i ∪ b)) ∪ (s \ e)) e (b \ s) := by
  have facts (x : α) : (x ∈ i → x ∈ g) ∧ (x ∈ b → x ∈ g) ∧ (x ∈ s → x ∈ b) ∧
      (x ∈ e → x ∈ s) ∧ (x ∈ i → x ∉ b) := ⟨@hi x, @hb x, @hs x, @he x, fun hx => Finset.disjoint_left.mp hd hx⟩
  constructor
  · ext x
    have := facts x
    simp only [mem_union, mem_sdiff]
    tauto
  all_goals
    refine Finset.disjoint_left.mpr (fun x => ?_)
    have := facts x
    simp only [mem_union, mem_sdiff]
    tauto

/-- Exact real-edge inventory; it is independent of any subsequent routing.
`K` is exactly the set difference paid by `exists_strip_long_cycles`. -/
theorem inventory_of_residual [Fintype V] (hS : S ≤ boundary G A P) (D X : Finset V)
    [Fintype G.edgeSet] [Fintype (boundary G A P).edgeSet] [Fintype S.edgeSet]
    [Fintype (ordinary G S A P D X).edgeSet] [Fintype (S.between D X).edgeSet] [DecidableEq (Sym2 V)] :
    Inventory G.edgeFinset (edgesWithin G P) (ordinary G S A P D X).edgeFinset
      (S.between D X).edgeFinset ((boundary G A P).edgeFinset \ S.edgeFinset) := by
  classical
  have hd : Disjoint (inside G P).edgeFinset (boundary G A P).edgeFinset := by
    refine Finset.disjoint_left.mpr (fun e => ?_)
    induction e using Sym2.inductionOn with | _ x y =>
    rw [mk_mem_edges, mk_mem_edges, inside, boundary, between_adj, between_adj]
    simp only [mem_coe, Set.mem_compl_iff]
    tauto
  have ord_eq : (ordinary G S A P D X).edgeFinset =
      (G.edgeFinset \ ((inside G P).edgeFinset ∪ (boundary G A P).edgeFinset)) ∪
        (S.edgeFinset \ (S.between D X).edgeFinset) := by
    ext e
    induction e using Sym2.inductionOn with | _ x y =>
    simp only [mem_union, mem_sdiff, mk_mem_edges]
    rfl
  rw [← inside_edgeFinset, ord_eq]
  exact partition_ledger (edgeFinset_mono (show inside G P ≤ G from between_le))
    (edgeFinset_mono (show boundary G A P ≤ G from between_le)) (edgeFinset_mono hS)
    (edgeFinset_mono between_le) hd

end EG184.FoldBuild
