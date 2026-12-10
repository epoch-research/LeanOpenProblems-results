import Submission.ColoredLift.Basic
import Submission.ColoredLift.Transport

/-! Assembly of exact decompositions of edge-disjoint lifted graphs. -/

namespace ColoredLift

open SimpleGraph

variable {V A B : Type*} [Fintype V] {G G₁ G₂ : SimpleGraph V}

lemma GoodPiece.promote {K : G₁.Subgraph} (h : G₁ ≤ G) (hK : GoodPiece K) :
    GoodPiece (K.promote h) := by
  classical
  rcases hK with hc | he
  · left
    refine ⟨hc.1, ?_⟩
    intro u
    have hu := hc.2 ⟨u.val, u.property⟩
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard] at hu ⊢
    simpa only [Subgraph.neighborSet, Subgraph.promote] using hu
  · right
    rw [Subgraph.coe_edgeFinset_card_eq_ncard] at he ⊢
    exact he

/-- Combine decompositions of two edge-disjoint spanning subgraphs. -/
lemma HasDecomposition.union {b₁ b₂ : ℕ}
    (d₁ : HasDecomposition G₁ b₁) (d₂ : HasDecomposition G₂ b₂)
    (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G) (hd : Disjoint G₁ G₂) (hu : G₁ ⊔ G₂ = G) :
    HasDecomposition G (b₁ + b₂) := by
  classical
  obtain ⟨D₁, hp₁, hd₁, hc₁⟩ := d₁
  obtain ⟨D₂, hp₂, hd₂, hc₂⟩ := d₂
  refine ⟨promoteDecomposition h₁ D₁ ∪ promoteDecomposition h₂ D₂, ?_,
    hd₁.promote_union hd₂ h₁ h₂ hd hu, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · obtain ⟨K, hK0, rfl⟩ := (mem_promoteDecomposition h₁ D₁ K).mp hK
      exact (hp₁ K hK0).promote h₁
    · obtain ⟨K, hK0, rfl⟩ := (mem_promoteDecomposition h₂ D₂ K).mp hK
      exact (hp₂ K hK0).promote h₂
  · calc
      (promoteDecomposition h₁ D₁ ∪ promoteDecomposition h₂ D₂).card ≤
          (promoteDecomposition h₁ D₁).card + (promoteDecomposition h₂ D₂).card :=
        Finset.card_union_le _ _
      _ = D₁.card + D₂.card := by simp
      _ ≤ b₁ + b₂ := Nat.add_le_add hc₁ hc₂

open scoped Classical in
/-- Insert one cycle after decomposing its exact edge complement. -/
lemma HasDecomposition.insert_cycle {C : G.Subgraph} {b : ℕ}
    (d : HasDecomposition (G \ C.spanningCoe) b)
    (hc : C.coe.Connected ∧ C.coe.IsRegularOfDegree 2) :
    HasDecomposition G (b + 1) := by
  classical
  obtain ⟨D, hp, hd, hb⟩ := d
  refine ⟨insert C (promoteDecomposition sdiff_le D), ?_, hd.insert_sdiff, ?_⟩
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact Or.inl hc
    · obtain ⟨K, hK0, rfl⟩ := (mem_promoteDecomposition sdiff_le D K).mp hK
      exact (hp K hK0).promote sdiff_le
  · have hcard : (insert C (promoteDecomposition sdiff_le D)).card ≤ D.card + 1 := by
      simpa using Finset.card_insert_le C (promoteDecomposition sdiff_le D)
    omega

omit [Fintype V] in
/-- Reassemble the lift from any original edge split. -/
lemma HasDecomposition.lift_split [Fintype A] [Fintype B]
    {H K : SimpleGraph A} {c : Sym2 A → B} {b₁ b₂ : ℕ}
    (hp : Proper H c) (hK : K ≤ H)
    (d₁ : HasDecomposition (graph K c) b₁)
    (d₂ : HasDecomposition (graph (H \ K) c) b₂) :
    HasDecomposition (graph H c) (b₁ + b₂) := by
  apply d₁.union d₂ (graph_mono hK c) (graph_mono sdiff_le c)
    (graph_disjoint hp hK sdiff_le disjoint_sdiff_self_right)
  rw [← graph_sup, sup_sdiff_cancel_right hK]

end ColoredLift
