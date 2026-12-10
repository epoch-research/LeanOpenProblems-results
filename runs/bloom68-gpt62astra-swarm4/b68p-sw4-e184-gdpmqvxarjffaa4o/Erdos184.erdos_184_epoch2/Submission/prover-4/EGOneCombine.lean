import Submission.EGOneDefs

/-! # Combining the edge budgets for routed guest paths -/

namespace EG.One

variable {V : Type*} [DecidableEq V]

private theorem cost_split_sdiff {A M C : Finset (Sym2 V)} (hM : M ⊆ A) (hC : C ⊆ M) :
    cost (A \ C) ≤ cost (A \ M) + cost (M \ C) := by
  rw [← Finset.sdiff_union_sdiff_cancel hM hC]
  exact cost_union_le (Finset.sdiff_disjoint.mono_right Finset.sdiff_subset)

/-- Charge the routed groups in full, and charge only the unused root edges to `budget`. -/
theorem combine (E J F G : Finset (Sym2 V)) (R S : Finset V) (P : Finset (List V))
    (D L B : ℕ) (l r : List V → V) (hJE : J ⊆ E) (hFJ : F ⊆ J) (hGF : G ⊆ F)
    (hJnone : ∀ e ∈ J, ∀ z ∈ R, z ∉ e) (hEJ : cover (E \ J) R)
    (hg : Guests G S P D L) (hr : Routed P E R l r)
    (budget : ∀ K ⊆ E, cover K R → cost K ≤ B) :
    cost E ≤ cost (J \ F) + cost (F \ G) + cost (P.biUnion (extEdges l r)) +
      (G \ P.biUnion pathEdges).card + B := by
  let Q := P.biUnion pathEdges
  let T := P.biUnion (extEdges l r)
  let K := (E \ J) \ T
  have hQT : Q ⊆ T := Finset.biUnion_mono hr.sub
  have hTE : T ⊆ E := Finset.biUnion_subset.mpr hr.subset
  -- On root-free edges, extending the guests does not change their union.
  have hdiff : J \ T = J \ Q := by
    ext e
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨heJ, hnT⟩
      exact ⟨heJ, fun h ↦ hnT (hQT h)⟩
    · rintro ⟨heJ, hnQ⟩
      refine ⟨heJ, fun heT ↦ ?_⟩
      obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp heT
      have hn : e ∉ pathEdges p := fun h ↦ hnQ (Finset.mem_biUnion.mpr ⟨p, hp, h⟩)
      obtain ⟨z, hz, hze⟩ := hr.extra p hp e (Finset.mem_sdiff.mpr ⟨hep, hn⟩)
      exact hJnone e heJ z hz hze
  have hK : cost K ≤ B := budget K (Finset.sdiff_subset.trans Finset.sdiff_subset)
    (fun e he ↦ hEJ e (Finset.mem_sdiff.mp he).1)
  have hE := cost_union_le (Finset.disjoint_sdiff : Disjoint T (E \ T))
  rw [Finset.union_sdiff_of_subset hTE] at hE
  have hrem : cost (E \ T) ≤ cost (J \ Q) + cost K := calc
    cost (E \ T) = cost ((J \ T) ∪ K) := by
      dsimp only [K]
      rw [← Finset.union_sdiff_distrib, Finset.union_sdiff_of_subset hJE]
    _ ≤ cost (J \ T) + cost K := cost_union_le
      ((Finset.disjoint_sdiff : Disjoint J (E \ J)).mono Finset.sdiff_subset Finset.sdiff_subset)
    _ = _ := by rw [hdiff]
  have hJG := cost_split_sdiff hFJ hGF
  have hJQ := cost_split_sdiff (hGF.trans hFJ) (show Q ⊆ G from hg.inside)
  have hleft := cost_le_card (G \ Q)
  change cost E ≤ cost (J \ F) + cost (F \ G) + cost T + (G \ Q).card + B
  omega

end EG.One
