import FormalConjecturesUtil

/-!
Auxiliary notions for the edge-bipartization argument.  Phases are real numbers
modulo two, represented by real lifts; no quotient topology is needed.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- Every edge has phase difference close to an odd integer. -/
def NearOdd (G : SimpleGraph V) (φ : V → ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y →
    ∃ m : ℤ, Odd m ∧ |φ x - φ y - (m : ℝ)| ≤ δ

/-- An approximate circular two-coloring with the indicated error. -/
def HasPhase (G : SimpleGraph V) (δ : ℝ) : Prop :=
  ∃ φ : V → ℝ, NearOdd G φ δ

/-- All odd simple cycles have length strictly greater than the cutoff. -/
def NoShortOddCycles (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ ⦃x : V⦄ (p : G.Walk x x), p.IsCycle → Odd p.length → L < p.length

/-- Small subgraphs have a bipartizing edge set of size less than `t`. -/
def SmallBipartizations (G : SimpleGraph V) (M : ℕ → ℕ) : Prop :=
  ∀ (A : G.Subgraph) (t : ℕ), 0 < t → A.verts.Finite →
    A.verts.ncard ≤ M t →
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
      (A.deleteEdges E).coe.IsBipartite ∧ E.ncard < t

lemma NearOdd.mono {G H : SimpleGraph V} {φ : V → ℝ} {δ : ℝ}
    (h : NearOdd G φ δ) (hHG : H ≤ G) : NearOdd H φ δ :=
  fun _ _ hxy => h (hHG hxy)

lemma NearOdd.mono_error {G : SimpleGraph V} {φ : V → ℝ} {δ ε : ℝ}
    (h : NearOdd G φ δ) (hδε : δ ≤ ε) : NearOdd G φ ε := by
  intro x y hxy
  obtain ⟨m, hm, hbound⟩ := h hxy
  exact ⟨m, hm, hbound.trans hδε⟩

lemma HasPhase.mono {G H : SimpleGraph V} {δ : ℝ}
    (h : HasPhase G δ) (hHG : H ≤ G) : HasPhase H δ := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, hφ.mono hHG⟩

lemma HasPhase.mono_error {G : SimpleGraph V} {δ ε : ℝ}
    (h : HasPhase G δ) (hδε : δ ≤ ε) : HasPhase G ε := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, hφ.mono_error hδε⟩

lemma NoShortOddCycles.mono {G H : SimpleGraph V} {L : ℕ}
    (h : NoShortOddCycles G L) (hHG : H ≤ G) : NoShortOddCycles H L := by
  intro x p hp ho
  have hp' : (p.mapLe hHG).IsCycle := hp.mapLe hHG
  have ho' : Odd (p.mapLe hHG).length := by simpa using ho
  simpa using h (p.mapLe hHG) hp' ho'

lemma NoShortOddCycles.mono_cutoff {G : SimpleGraph V} {L K : ℕ}
    (h : NoShortOddCycles G L) (hKL : K ≤ L) : NoShortOddCycles G K :=
  fun _ p hp ho => lt_of_le_of_lt hKL (h p hp ho)

end Erdos74Proof
