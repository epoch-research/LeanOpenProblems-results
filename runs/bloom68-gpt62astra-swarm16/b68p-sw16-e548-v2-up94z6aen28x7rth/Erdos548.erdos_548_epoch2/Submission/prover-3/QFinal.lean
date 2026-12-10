import Submission.QInduct
import Submission.QBase
import Submission.QGood
import Submission.QBad

/-! # The surplus of initial arrangements over possible losses

Every leaf addition loses at most one arrangement per permutation of the host.
If the average degree exceeds the number of additions, an arrangement survives. -/

namespace Queue548
open SimpleGraph
universe u v
variable {V : Type v} [Fintype V] {G : SimpleGraph V}

theorem arr_lower_bound {A : Type u} [Fintype A] (T : SimpleGraph A) (hT : T.IsTree)
    (h2 : 2 ≤ Fintype.card A) :
    2 * G.edgeSet.ncard * (Fintype.card V - 1).factorial ≤
      Nat.card (Arr T G) + (Fintype.card A - 2) * (Fintype.card V).factorial := by
  classical
  apply tree_leaf_bound (fun S ↦ Nat.card (Arr S G)) _ _ ?_ ?_ T hT h2
  · intro B _ S hS hB
    exact base_count G S hB
  · intro B _ S hS h3 v hv
    obtain ⟨w, hvw, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    have hC : Fintype.card ({v}ᶜ : Set B) = Fintype.card B - 1 := by
      rw [Fintype.card_compl_set]; simp
    have hsub : (S.induce {v}ᶜ).IsTree :=
      ⟨hS.connected.induce_compl_singleton_of_degree_eq_one hv, hS.isAcyclic.induce _⟩
    let r : ({v}ᶜ : Set B) := ⟨w, hvw.ne.symm⟩
    have hbad : Nat.card {s : Arr (S.induce {v}ᶜ) G // Bad r s} ≤
        (Fintype.card V).factorial := bad_le hsub r (by omega)
    have hgood : Nat.card {s : Arr (S.induce {v}ᶜ) G // ¬Bad r s} ≤
        Nat.card (Arr S G) := good_le hS h3 hvw hu
    have hp := Nat.card_congr (Equiv.sumCompl (fun s : Arr (S.induce {v}ᶜ) G ↦ Bad r s))
    rw [Nat.card_sum] at hp
    omega

theorem solve (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  by_cases hk0 : k = 0
  · subst k
    exact singleton_copy (by omega) T G
  have hk' : 2 ≤ Fintype.card (Fin (k+1)) := by simpa using (by omega : 2 ≤ k+1)
  have hc := arr_lower_bound (G := G) T hT hk'
  simp only [Fintype.card_fin] at hc
  have hs := seed_gt_losses (n := n) (k := k) (e := G.edgeSet.ncard) (by omega) (by omega) H
  have he : k + 1 - 2 = k - 1 := by omega
  rw [he] at hc
  have hnot := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Arr T G))).1
  exact ⟨hnot.some.f⟩

end Queue548
