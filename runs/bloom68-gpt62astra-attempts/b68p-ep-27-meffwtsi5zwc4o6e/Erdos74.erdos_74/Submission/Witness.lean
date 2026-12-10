import Submission.Core

/-! Bounded certificates for the failure of a simultaneous edge repair. -/

namespace E74

variable {V : Type*}

private theorem restrict_twoOn {G : SimpleGraph V} {s t : Finset V} (hst : s ⊆ t)
    (ht : TwoOn G (t : Set V)) : TwoOn G (s : Set V) := by
  obtain ⟨c, hc⟩ := ht
  refine ⟨c, ?_⟩
  intro v w hv hw hvw
  exact hc (hst hv) (hst hw) hvw

private theorem repair_hits_pair {G : SimpleGraph V} {B : Finset V} {D : Finset (Sym2 V)}
    (hbad : ¬ TwoOn G (B : Set V)) (hfix : TwoOn (G.deleteEdges (D : Set _)) (B : Set V)) :
    ∃ v ∈ B, ∃ w ∈ B, s(v, w) ∈ D := by
  classical
  by_contra hmiss
  apply hbad
  obtain ⟨c, hc⟩ := hfix
  refine ⟨c, ?_⟩
  intro v w hv hw hvw
  exact hc hv hw (SimpleGraph.deleteEdges_adj.mpr ⟨hvw, fun he ↦ hmiss ⟨v, hv, w, hw, he⟩⟩)

private theorem delete_one_then (G : SimpleGraph V) [DecidableEq (Sym2 V)]
    (e : Sym2 V) (D : Finset (Sym2 V)) :
    (G.deleteEdges {e}).deleteEdges (D : Set _) = G.deleteEdges (↑(insert e D) : Set _) := by
  rw [SimpleGraph.deleteEdges_deleteEdges, Set.singleton_union, Finset.coe_insert]

private theorem bounded_certificate (G : SimpleGraph V) (r k : ℕ)
    (h : ∀ D : Finset (Sym2 V), D.card ≤ k →
      ∃ B : Finset V, B.card ≤ r ∧ ¬ TwoOn (G.deleteEdges (D : Set _)) (B : Set V)) :
    ∃ S : Finset V, S.card ≤ witnessSize r k ∧
      ∀ D : Finset (Sym2 V), D.card ≤ k → ¬ TwoOn (G.deleteEdges (D : Set _)) (S : Set V) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨B, hB, hbad⟩ := h ∅ (by simp)
    refine ⟨B, hB, ?_⟩
    intro D hD
    have hD₀ : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hD)
    subst D
    exact hbad
  | succ k ih =>
    obtain ⟨B, hB, hbad₀⟩ := h ∅ (by simp)
    have hbad : ¬ TwoOn G (B : Set V) := by
      simpa only [Finset.coe_empty, SimpleGraph.deleteEdges_empty] using hbad₀
    -- After one deletion, a simultaneous repair with budget k would extend to one for G.
    have branch (p : V × V) : ∃ C : Finset V, C.card ≤ witnessSize r k ∧
        ∀ D : Finset (Sym2 V), D.card ≤ k →
          ¬ TwoOn ((G.deleteEdges {s(p.1, p.2)}).deleteEdges (D : Set _)) (C : Set V) := by
      apply ih
      intro D hD
      rw [delete_one_then]
      exact h _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hD))
    choose C hC hfail using branch
    let P := B.product B
    let S := B ∪ P.biUnion C
    refine ⟨S, ?_, ?_⟩
    · calc
        S.card ≤ B.card + (P.biUnion C).card := Finset.card_union_le _ _
        _ ≤ r + P.card * witnessSize r k := Nat.add_le_add hB
          (Finset.card_biUnion_le_card_mul P C _ (fun p _ ↦ hC p))
        _ ≤ r + r * r * witnessSize r k := by
          rw [show P.card = B.card * B.card from Finset.card_product _ _]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hB hB)) _
    · intro D hD hfix
      have hfixB : TwoOn (G.deleteEdges (D : Set _)) (B : Set V) :=
        restrict_twoOn Finset.subset_union_left hfix
      obtain ⟨v, hv, w, hw, he⟩ := repair_hits_pair hbad hfixB
      have hp : (v, w) ∈ P := Finset.mem_product.mpr ⟨hv, hw⟩
      have hsub : C (v, w) ⊆ S :=
        (Finset.subset_biUnion_of_mem C hp).trans Finset.subset_union_right
      have hsmall : (D.erase s(v, w)).card ≤ k := by
        rw [Finset.card_erase_of_mem he]
        omega
      apply hfail (v, w) (D.erase s(v, w)) hsmall
      rw [delete_one_then, Finset.insert_erase he]
      exact restrict_twoOn hsub hfix

/-- Repairs on all sets up to the witness bound imply a single repair on all `r`-sets. -/
theorem repairs {V : Type*} (G : SimpleGraph V) (r k : ℕ)
    (h : ∀ s : Finset V, s.card ≤ witnessSize r k →
      ∃ D : Finset (Sym2 V), D.card ≤ k ∧ TwoOn (G.deleteEdges (D : Set (Sym2 V))) (s : Set V)) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∀ s : Finset V, s.card ≤ r →
      TwoOn (G.deleteEdges (D : Set (Sym2 V))) (s : Set V) := by
  classical
  by_contra! hbad
  obtain ⟨S, hS, hfail⟩ := bounded_certificate G r k hbad
  obtain ⟨D, hD, hfix⟩ := h S hS
  exact hfail D hD hfix

end E74
