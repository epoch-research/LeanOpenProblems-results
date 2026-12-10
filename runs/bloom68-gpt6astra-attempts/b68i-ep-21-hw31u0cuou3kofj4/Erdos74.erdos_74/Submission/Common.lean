import FormalConjecturesUtil

/-! Auxiliary graph-coloring notions used in the multiscale argument. -/
namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- An ambient natural-valued coloring, required to be proper only on `s`. -/
def ValidOn (G : SimpleGraph V) (s : Set V) (k : ℕ) (c : V → ℕ) : Prop :=
  (∀ v, c v < k) ∧ ∀ ⦃v w⦄, v ∈ s → w ∈ s → G.Adj v w → c v ≠ c w

/-- Colorability of the graph induced on a set, with a coloring extended to the ambient type. -/
def ColorOn (G : SimpleGraph V) (s : Set V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, ValidOn G s k c

/-- All induced subgraphs on at most `L` vertices are bipartite. -/
def LocalBip (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ s : Finset V, s.card ≤ L → ColorOn G (s : Set V) 2

/-- Closed neighborhoods, using bounded walks so that disconnected vertices cause no ambiguity. -/
def Near (G : SimpleGraph V) (D : Set V) (R : ℕ) : Set V :=
  {v | ∃ d ∈ D, ∃ p : G.Walk d v, p.length ≤ R}

lemma ValidOn.mono {G H : SimpleGraph V} {s t : Set V} {k : ℕ} {c : V → ℕ}
    (h : ValidOn G s k c) (hHG : H ≤ G) (hts : t ⊆ s) : ValidOn H t k c :=
  ⟨h.1, fun _ _ hv hw hadj => h.2 (hts hv) (hts hw) (hHG hadj)⟩

lemma ColorOn.mono {G H : SimpleGraph V} {s t : Set V} {k : ℕ}
    (h : ColorOn G s k) (hHG : H ≤ G) (hts : t ⊆ s) : ColorOn H t k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono hHG hts⟩

lemma colorOn_univ_iff {G : SimpleGraph V} {k : ℕ} :
    ColorOn G Set.univ k ↔ G.Colorable k := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hc.1 v⟩) ?_⟩
    intro v w h he
    exact hc.2 (Set.mem_univ _) (Set.mem_univ _) h (congrArg Fin.val he)
  · rintro ⟨c⟩
    refine ⟨fun v => (c v).val, fun v => (c v).isLt, ?_⟩
    intro v w _ _ h he
    exact c.valid h (Fin.ext he)

lemma colorOn_induce_iff {G : SimpleGraph V} {s : Set V} {k : ℕ} (hk : 0 < k) :
    ColorOn G s k ↔ (G.induce s).Colorable k := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hc.1 v⟩) ?_⟩
    intro v w h he
    exact hc.2 v.property w.property h (congrArg Fin.val he)
  · rintro ⟨c⟩
    refine ⟨fun v => if hv : v ∈ s then (c ⟨v, hv⟩).val else 0, ?_, ?_⟩
    · intro v
      dsimp only
      split_ifs
      · exact (c _).isLt
      · exact hk
    · intro v w hv hw hadj he
      simp only [dif_pos hv, dif_pos hw] at he
      exact c.valid (show (G.induce s).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hadj) (Fin.ext he)

lemma localBip_mono {G H : SimpleGraph V} {L M : ℕ}
    (h : LocalBip G L) (hHG : H ≤ G) (hML : M ≤ L) : LocalBip H M := by
  intro s hs
  exact (h s (hs.trans hML)).mono hHG Set.Subset.rfl

end Erdos74Proof
