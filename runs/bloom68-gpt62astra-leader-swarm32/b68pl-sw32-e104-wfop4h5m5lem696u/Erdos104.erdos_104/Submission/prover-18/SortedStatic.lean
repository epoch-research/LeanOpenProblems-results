import Submission.SortedPlacement
import Submission.FixedStatic

/-! # The uniform sorted-region estimate from the ordinary static quota -/

namespace Erdos104.SortedWorld
open GaugeLayer
universe u v w t

/-- Uniform in the valued field, valuation and both sets of labels: the fixed-radius
estimate applies to the actual proper realizations of every locked world. -/
theorem sparse_of_static (H : AdditiveStatic.StaticQuota ℝ) (K : ℕ) : Sparse.{u,v,w,t} K := by
  have h := FixedQuota.fixed_static (rows.{u,v,w,t} K) H (k := K+1) (Nat.succ_pos K)
    (fun T => T.at _ (Nat.le_succ K)) (placements K)
    (fun T => T.site_inj.injOn) (fun T => T.site_inj.injOn) (fun T e _ => T.different e)
  intro j
  obtain ⟨N,hN⟩ := h j
  exact ⟨N, fun T n hn hw _ => hN T n hn hw⟩

/-- A proper ordinary realization and genuine sorted valued incidences are uniformly
sparse whenever the literal ordinary static configurations are uniformly sparse. -/
theorem finite_sorted_of_static (H : AdditiveStatic.StaticQuota ℝ) (K d : ℕ) :
    ∃ T, Diagram.FiniteSortedQuota.{u,v,w,t} K d T :=
  sorted K d (sparse_of_static H K) H

end Erdos104.SortedWorld
