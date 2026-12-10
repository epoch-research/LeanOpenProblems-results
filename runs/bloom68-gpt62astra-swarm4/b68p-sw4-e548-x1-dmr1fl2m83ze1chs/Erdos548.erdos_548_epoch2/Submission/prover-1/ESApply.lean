import Submission.ESDefs

/-! # Reading the tree potential bound in a squarefree model -/

namespace Erdos548.ES

open SimpleGraph
open scoped BigOperators

/-- Without a copy of `T`, every homomorphism repeats a vertex variable, so its
contribution to the potential vanishes in the squarefree model. -/
private theorem pot_eq_zero_of_not_contained {V W : Type} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} (M : Model G) (h : ¬ T.IsContained G) :
    pot T G M.X M.C M.D = 0 := by
  classical
  unfold pot part
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro f _
  have hf : ¬ Function.Injective f := fun hinj => h ⟨f.toCopy hinj⟩
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  rw [Finset.prod_mul_distrib]
  apply mul_eq_zero_of_left
  rw [← Finset.mul_prod_erase Finset.univ (fun v => M.X (f v)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) (fun v => M.X (f v)) hj,
    ← mul_assoc, hij, M.sq_zero, zero_mul]

private theorem top_mono {W : Type} [Fintype W] {G : SimpleGraph W} (M : Model G)
    {a b : M.R} (h : LeAdd a b) : M.top a ≤ M.top b := by
  obtain ⟨z, rfl⟩ := h
  rw [map_add]
  exact Nat.le_add_right _ _

/-- The additive potential bound forces a copy under the given edge threshold. -/
theorem apply_bound {n k : ℕ} (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (M : Model G)
    (hb : 2 ≤ Fintype.card (Fin (k + 1)) →
      LeAdd (M.D ^ 2 * edgePoly G M.X)
        (pot T G M.X M.C M.D + (Fintype.card (Fin (k + 1)) - 2) • M.D)) :
    T.IsContained G := by
  classical
  cases k with
  | zero =>
    rw [Subsingleton.elim (α := SimpleGraph (Fin 1)) T ⊥, bot_isContained_iff_card_le]
    simpa only [Fintype.card_fin] using hk
  | succ k =>
    by_contra h
    have hle := top_mono M (hb (by simp))
    rw [pot_eq_zero_of_not_contained M h, zero_add, map_nsmul, M.top_D, M.top_edge] at hle
    have hfac : 2 * G.edgeSet.ncard * (n - 1).factorial ≤ k * n.factorial := by
      simpa [nsmul_eq_mul] using hle
    have hn : n ≠ 0 := by omega
    rw [← Nat.mul_factorial_pred hn, ← Nat.mul_assoc] at hfac
    have hq : (2 : ℚ) * G.edgeSet.ncard ≤ (k : ℚ) * n := by
      exact_mod_cast Nat.le_of_mul_le_mul_right hfac (Nat.factorial_pos _)
    simp only [Nat.cast_succ, add_sub_cancel_right] at H
    linarith only [H, hq]

end Erdos548.ES
