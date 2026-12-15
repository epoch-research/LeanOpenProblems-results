import FormalConjecturesUtil

/-!
# De Bruijn–Erdős Compactness for Finite Colorability

This file proves the De Bruijn–Erdős compactness theorem for `k`-colorability of graphs
(for `k > 0`) via Tychonoff's theorem, together with the immediate consequence that a
`k`-colorable graph does not have chromatic number `⊤`.
-/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- De Bruijn–Erdős compactness: if every finite induced subgraph of `G` is `k`-colorable
(for `k > 0`), then `G` itself is `k`-colorable. -/
theorem colorable_of_forall_finset_induce {V : Type u} (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (h : ∀ s : Finset V, (G.induce (s : Set V)).Colorable k) : G.Colorable k := by
  classical
  let _ : TopologicalSpace (Fin k) := ⊥
  have _ : DiscreteTopology (Fin k) := ⟨rfl⟩
  let C : Finset V → Set (V → Fin k) :=
    fun s => { c | ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v }
  have hClosed : ∀ s : Finset V, IsClosed (C s) := by
    intro s
    have hEq : C s = ⋂ u ∈ s, ⋂ v ∈ s, ⋂ (_ : G.Adj u v),
        { c : V → Fin k | c u ≠ c v } := by
      ext c
      simp [C]
    rw [hEq]
    refine isClosed_biInter fun u _ => isClosed_biInter fun v _ => isClosed_iInter fun _ => ?_
    have hCont : Continuous (fun c : V → Fin k => (c u, c v)) :=
      (continuous_apply u).prodMk (continuous_apply v)
    exact (isClosed_discrete { p : Fin k × Fin k | p.1 ≠ p.2 }).preimage hCont
  have hCompact : ∀ s : Finset V, IsCompact (C s) :=
    fun s => (hClosed s).isCompact
  have hNonempty : ∀ s : Finset V, (C s).Nonempty := by
    intro s
    obtain ⟨col⟩ := h s
    refine ⟨fun v => if hv : v ∈ s then col ⟨v, hv⟩ else ⟨0, hk⟩, ?_⟩
    intro u hu v hv huv
    simp only [hu, hv, ↓reduceDIte]
    exact col.valid huv
  have hDir : Directed (fun x y => x ⊇ y) C := by
    intro s₁ s₂
    refine ⟨s₁ ∪ s₂, ?_, ?_⟩
    · intro c hc u hu v hv huv
      exact hc u (Finset.mem_union_left s₂ hu) v (Finset.mem_union_left s₂ hv) huv
    · intro c hc u hu v hv huv
      exact hc u (Finset.mem_union_right s₁ hu) v (Finset.mem_union_right s₁ hv) huv
  obtain ⟨c, hc⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hDir hNonempty hCompact hClosed
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v huv
  have hMem : c ∈ C {u, v} := Set.mem_iInter.mp hc {u, v}
  exact hMem u (by simp) v (by simp) huv

/-- A `k`-colorable graph cannot have chromatic number `⊤`. -/
theorem not_chromaticNumber_eq_top_of_colorable {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : G.Colorable k) : G.chromaticNumber ≠ ⊤ := by
  intro htop
  have hle : G.chromaticNumber ≤ (k : ℕ∞) := h.chromaticNumber_le
  rw [htop] at hle
  exact not_lt_of_ge hle (WithTop.coe_lt_top k)

end Erdos74Proof
