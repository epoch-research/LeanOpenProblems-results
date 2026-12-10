import Submission.HighminBase

/-! # Partitioning the edges outside a reserve by host labels -/

open SimpleGraph

namespace Erdos184.Highmin

variable {V ι : Type*}

/-- On a mutual edge the distinct labels `(c u, f u)` are swapped at the other end.
Comparing them in a chosen order gives a two-coloring. -/
theorem mutualG_bipartite (G : SimpleGraph V) (c f : V → ι) :
    ∃ χ : V → Bool, ∀ ⦃u v⦄, (mutualG G c f).Adj u v → χ u ≠ χ v := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  refine ⟨fun x ↦ decide (c x < f x), ?_⟩
  rintro u v ⟨_, hne, hu, hv⟩
  rcases lt_or_gt_of_ne hne with h | h <;> simp [hu, hv, h, h.not_gt]

variable [Fintype V]

open scoped Classical in
/-- Partition data for the three graphs defined in `HighminBase`. The reserve is
removed before classifying the edges; no host-family or favorite-label hypotheses are needed. -/
structure DataSplit (G : SimpleGraph V) (R : Finset V) (c f : V → ι) : Prop where
  inside_le : inside (away G R) c ≤ G
  rare_le : rare (away G R) c f ≤ G
  mutual_le : mutualG (away G R) c f ≤ G
  inside_rare_disjoint : Disjoint (inside (away G R) c) (rare (away G R) c f)
  sup_mutual_disjoint :
    Disjoint (inside (away G R) c ⊔ rare (away G R) c f) (mutualG (away G R) c f)
  bipartite : ∃ χ : V → Bool, ∀ ⦃u v⦄, (mutualG (away G R) c f).Adj u v → χ u ≠ χ v
  sup_eq : inside (away G R) c ⊔ rare (away G R) c f ⊔ mutualG (away G R) c f = away G R
  rare_mono : ∀ {R₀ : Finset V}, R₀ ⊆ R → rare (away G R) c f ≤ away (rare G c f) R₀
  outside : ∀ {e : Sym2 V}, e ∈ (away G R).edgeFinset → ∀ x ∈ e, x ∉ R

/-- Split all edges outside `R` into inside, rare crossing and mutual crossing edges. -/
theorem data_split (G : SimpleGraph V) (R : Finset V) (c f : V → ι) : DataSplit G R c f where
  inside_le := fun _ _ h ↦ h.1.1
  rare_le := fun _ _ h ↦ h.1.1
  mutual_le := fun _ _ h ↦ h.1.1
  inside_rare_disjoint := SimpleGraph.disjoint_left.mpr fun _ _ hi hr ↦ hr.2.1 hi.2
  sup_mutual_disjoint := SimpleGraph.disjoint_left.mpr <| by
    rintro u v (hi | hr) hm
    · exact hm.2.1 hi.2
    · exact hr.2.2.elim (fun hn ↦ hn hm.2.2.1) (fun hn ↦ hn hm.2.2.2)
  bipartite := mutualG_bipartite (away G R) c f
  sup_eq := by
    ext u v
    simp only [sup_adj, inside, rare, mutualG]
    tauto
  rare_mono := by
    intro R₀ hR u v h
    exact ⟨⟨h.1.1, h.2⟩, fun hu ↦ h.1.2.1 (hR hu), fun hv ↦ h.1.2.2 (hR hv)⟩
  outside := by
    classical
    intro e
    induction e using Sym2.inductionOn with
    | hf u v =>
      intro he
      have huv : (away G R).Adj u v := mem_edgeFinset.mp he
      exact Sym2.forall_mem_pair.mpr huv.2

variable {G : SimpleGraph V} {R R₀ : Finset V} {c f : V → ι}

open scoped Classical in
/-- Edge-finset form of the partition, with the inside and rare data edges grouped first. -/
theorem DataSplit.edge_cover (d : DataSplit G R c f) :
    (inside (away G R) c).edgeFinset ∪ (rare (away G R) c f).edgeFinset ∪
      (mutualG (away G R) c f).edgeFinset = (away G R).edgeFinset := by
  simpa only [edgeFinset_sup] using congrArg (fun H : SimpleGraph V ↦ H.edgeFinset) d.sup_eq

open scoped Classical in
/-- A degree bound for rare edges off the smaller reserve applies to the rare data graph. -/
theorem DataSplit.rare_degree_le (d : DataSplit G R c f) (hR : R₀ ⊆ R) (x : V) :
    (rare (away G R) c f).degree x ≤ (away (rare G c f) R₀).degree x :=
  SimpleGraph.degree_le_of_le (d.rare_mono hR)

end Erdos184.Highmin
