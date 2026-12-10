import Submission.BookCount12
import Submission.WedgeBridge20
import Submission.CloneClusters

/-! Elementary index and cast adapters for the book-stability argument. -/
open scoped Classical symmDiff
namespace Erdos713.BookStability

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem esum_one_real [Fintype G.edgeSet] :
    BookCount.esum G (fun _ _ => (1 : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
  simpa [BookCount.esum, ← Nat.cast_sum, SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card] using
    (congrArg ((↑) : ℕ → ℝ) G.sum_degrees_eq_twice_card_edges)

theorem card_nbr_eq_degree (i : V) [Fintype (G.neighborSet i)] :
    (BookCount.nbr G i).card = G.degree i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext z; simp

variable [DecidableEq V]

theorem labelDist_nbr_eq_card_symmDiff (i j : V) :
    Clustering.labelDist (BookCount.nbr G) i j = (BookCount.nbr G i ∆ BookCount.nbr G j).card := rfl

omit [DecidableEq V] in
theorem nbr_fun_eq_neighborFinset [DecidableRel G.Adj] :
    BookCount.nbr G = fun i => G.neighborFinset i := by
  funext i; ext z; simp

theorem labelDist_nbr_eq_neighborFinset [DecidableRel G.Adj] (i j : V) :
    Clustering.labelDist (BookCount.nbr G) i j = (G.neighborFinset i ∆ G.neighborFinset j).card := by
  simp only [Clustering.labelDist, nbr_fun_eq_neighborFinset G]

omit [DecidableEq V] in
theorem cdeg_nbr_eq_codeg (i j : V) :
    WedgeBridge.cdeg (BookCount.nbr G) i j = BookCount.codeg G i j := by
  unfold WedgeBridge.cdeg BookCount.codeg
  congr 1
  ext z; simp

omit [Fintype V] in
theorem labelDist_add_twice_cdeg (N : V → Finset V) (i j : V) :
    Clustering.labelDist N i j + 2 * WedgeBridge.cdeg N i j = (N i).card + (N j).card := by
  let s := N i
  let t := N j
  have hc : WedgeBridge.cdeg N i j = (s ∩ t).card := by
    unfold WedgeBridge.cdeg
    apply congrArg Finset.card
    ext z; simp [s, t]
  rw [hc]
  change (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint
    (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.sdiff_disjoint)]
  have h := Finset.card_sdiff_add_card_inter s t
  have h' := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h'
  omega

theorem labelDist_add_twice_codeg_real [DecidableRel G.Adj] (i j : V) :
    (Clustering.labelDist (BookCount.nbr G) i j : ℝ) + 2 * (BookCount.codeg G i j : ℝ) =
      (G.degree i : ℝ) + G.degree j := by
  have h := labelDist_add_twice_cdeg (BookCount.nbr G) i j
  rw [cdeg_nbr_eq_codeg, card_nbr_eq_degree G i, card_nbr_eq_degree G j] at h
  exact_mod_cast h

end Erdos713.BookStability
