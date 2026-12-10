import Mathlib

/-!
# An independent linear lower bound for extremal numbers

Every finite simple graph with at least two unordered edges has extremal number
at least `n / 2` (natural-number division). No bipartiteness assumption is needed.

The hosts are a matching on consecutive pairs of vertices and a star. If the
forbidden graph embeds in the matching, each of its vertices has at most one
neighbor. Such a graph with two edges cannot embed in a star.

This file does not import `Submission.Spec` or use either conjectural declaration.
-/

namespace Erdos713

open SimpleGraph
open scoped Classical

namespace LinearLowerBound

/-- A matching with consecutive pairs `0--1`, `2--3`, ... as edges. -/
def pairMatching (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ a.val / 2 = b.val / 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Every vertex in the consecutive-pair matching has at most one neighbor. -/
lemma pairMatching_unique_neighbor {n : ℕ} {a b c : Fin n}
    (hab : (pairMatching n).Adj a b) (hac : (pairMatching n).Adj a c) : b = c := by
  change a ≠ b ∧ a.val / 2 = b.val / 2 at hab
  change a ≠ c ∧ a.val / 2 = c.val / 2 at hac
  have hab' : a.val ≠ b.val := fun h ↦ hab.1 (Fin.ext h)
  have hac' : a.val ≠ c.val := fun h ↦ hac.1 (Fin.ext h)
  apply Fin.ext
  omega

/-- The consecutive-pair matching has at least `floor(n/2)` unordered edges. -/
lemma half_le_card_edgeFinset_pairMatching (n : ℕ) :
    n / 2 ≤ (pairMatching n).edgeFinset.card := by
  let a (i : Fin (n / 2)) : Fin n := ⟨2 * i.val, by omega⟩
  let b (i : Fin (n / 2)) : Fin n := ⟨2 * i.val + 1, by omega⟩
  have hadj (i : Fin (n / 2)) : (pairMatching n).Adj (a i) (b i) := by
    constructor
    · intro h
      have h' := congrArg Fin.val h
      dsimp [a, b] at h'
      omega
    · dsimp [a, b]
      omega
  let f : Fin (n / 2) → (pairMatching n).edgeSet :=
    fun i ↦ ⟨s(a i, b i), by simpa only [mem_edgeSet] using hadj i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h : s(a i, b i) = s(a j, b j) := congrArg Subtype.val hij
    rcases Sym2.eq_iff.mp h with h | h
    · have h' := congrArg Fin.val h.1
      apply Fin.ext
      dsimp [a] at h'
      omega
    · have h' := congrArg Fin.val h.1
      dsimp [a, b] at h'
      omega
  simpa only [Fintype.card_fin, card_edgeSet] using Fintype.card_le_of_injective f hf

/-- A graph with two edges and at most one neighbor at each vertex is star-free.
Isolated vertices are allowed, and the host vertex type need not be finite. -/
lemma free_starGraph_of_unique_neighbor {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : 2 ≤ G.edgeFinset.card)
    (hunique : ∀ {a b c : V}, G.Adj a b → G.Adj a c → b = c) (r : W) :
    G.Free (starGraph r) := by
  rintro ⟨f⟩
  have hcard : G.edgeFinset.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he e' he'
    induction e using Sym2.inductionOn with
    | _ a b =>
      induction e' using Sym2.inductionOn with
      | _ c d =>
        have hab : G.Adj a b := by simpa only [mem_edgeFinset, mem_edgeSet] using he
        have hcd : G.Adj c d := by simpa only [mem_edgeFinset, mem_edgeSet] using he'
        have hab' := (starGraph_adj.mp (f.toHom.map_adj hab)).2
        have hcd' := (starGraph_adj.mp (f.toHom.map_adj hcd)).2
        rcases hab' with ha | hb <;> rcases hcd' with hc | hd
        · have hac : a = c := f.injective (ha.trans hc.symm)
          subst c
          have hbd := hunique hab hcd
          subst d
          rfl
        · have had : a = d := f.injective (ha.trans hd.symm)
          subst d
          have hbc := hunique hab hcd.symm
          subst c
          exact Sym2.eq_swap
        · have hbc : b = c := f.injective (hb.trans hc.symm)
          subst c
          have had := hunique hab.symm hcd
          subst d
          exact Sym2.eq_swap
        · have hbd : b = d := f.injective (hb.trans hd.symm)
          subst d
          have hac := hunique hab.symm hcd.symm
          subst c
          rfl
  omega

/-- Any graph with two edges is absent from at least one of a matching and a star. -/
lemma free_pairMatching_or_starGraph {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : 2 ≤ G.edgeFinset.card) (n : ℕ) (r : W) :
    G.Free (pairMatching n) ∨ G.Free (starGraph r) := by
  by_cases h : G.Free (pairMatching n)
  · exact Or.inl h
  · right
    obtain ⟨f⟩ := not_free.mp h
    apply free_starGraph_of_unique_neighbor G hG (r := r)
    intro a b c hab hac
    apply f.injective
    exact pairMatching_unique_neighbor (f.toHom.map_adj hab) (f.toHom.map_adj hac)

end LinearLowerBound

/-- A uniform linear lower bound for every finite simple graph with at least two
unordered edges. Here `n / 2` is `floor(n/2)`. Bipartiteness is not required. -/
theorem half_le_extremalNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : 2 ≤ G.edgeFinset.card) (n : ℕ) :
    n / 2 ≤ extremalNumber n G := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    let r : Fin (n + 1) := 0
    rcases LinearLowerBound.free_pairMatching_or_starGraph G hG (n + 1) r with hm | hs
    · have h := (LinearLowerBound.half_le_card_edgeFinset_pairMatching (n + 1)).trans
        (card_edgeFinset_le_extremalNumber hm)
      simpa only [Fintype.card_fin] using h
    · have hcard := (isTree_starGraph r).card_edgeFinset
      have hbound := card_edgeFinset_le_extremalNumber hs
      simp only [Fintype.card_fin] at hcard hbound
      have hhalf : (n + 1) / 2 ≤ (starGraph r).edgeFinset.card := by omega
      exact hhalf.trans hbound

end Erdos713
