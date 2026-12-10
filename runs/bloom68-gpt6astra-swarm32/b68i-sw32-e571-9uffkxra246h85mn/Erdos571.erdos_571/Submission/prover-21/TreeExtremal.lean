import Submission.TreeEmbedding
import Submission.DenseCore

/-! Linear upper bounds for forbidden finite trees. -/
open SimpleGraph Filter
namespace Erdos571.TreeEmbedding

lemma card_edgeFinset_le_of_free_tree {V W : Type*} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel G.Adj]
    (hT : T.IsTree) (hfree : T.Free G) :
    G.edgeFinset.card ≤ Fintype.card V * Fintype.card W := by
  classical
  obtain ⟨S, hdeg, hbound⟩ := Regularization.exists_dense_core G (Fintype.card V)
  have hempty : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    letI : Nonempty (S : Set W) := ⟨⟨w, hw⟩⟩
    exact hfree ((isContained_of_degree_ge T (G.induce (S : Set W)) hT hdeg).trans
      ⟨Copy.induce G (S : Set W)⟩)
  have hzero : (G.induce (S : Set W)).edgeFinset.card = 0 := by
    haveI : IsEmpty (S : Set W) := ⟨fun v => by simpa [hempty] using v.property⟩
    simp
    exact Subsingleton.elim _ _
  simpa [hempty, hzero] using hbound

lemma extremalNumber_le_card_mul {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (n : ℕ) :
    extremalNumber n T ≤ Fintype.card V * n := by
  simpa only [Fintype.card_fin] using
    (extremalNumber_le_iff (V := Fin n) T (Fintype.card V * n)).mpr
      (fun G _ hfree => by
        simpa only [Fintype.card_fin] using card_edgeFinset_le_of_free_tree T G hT hfree)

lemma extremalNumber_isBigO {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (Fintype.card V : ℝ)
  filter_upwards with n
  have he : (0 : ℝ) ≤ extremalNumber n T := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hn]
  exact_mod_cast extremalNumber_le_card_mul T hT n

lemma extremalNumber_isBigO_rpow_one {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  simpa only [Real.rpow_one] using extremalNumber_isBigO T hT
end Erdos571.TreeEmbedding

