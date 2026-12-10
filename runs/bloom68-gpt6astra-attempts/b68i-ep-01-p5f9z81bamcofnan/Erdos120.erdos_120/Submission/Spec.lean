import FormalConjecturesUtil
import Submission.NullSequence
import Submission.Covering
import Submission.FinePattern

/-!
# Erdős Problem 120

*Reference:*
- [erdosproblems.com/120](https://www.erdosproblems.com/120)
- [St20](http://matwbn.icm.edu.pl/ksiazki/fm/fm1/fm1111.pdf) Steinhaus, Hugo, Sur les distances des points dans les ensembles de measure positive. Fund. Math. (1920), 93-104.
-/

open Set MeasureTheory

namespace Erdos120

/--
There exists a set $E \subseteq \mathbb{R}$, dependent on set $A \subseteq \mathbb{R}$,
of positive measure which does not contain any set of the shape $a * A + b$
for some $a,b \in \mathbb{R}$ and $a \neq 0$?
-/
def Erdos120For (A : Set ℝ) : Prop := ∃ E : Set ℝ,
  MeasurableSet E ∧ 0 < volume E ∧ ∀ a b : ℝ, a ≠ 0 → ¬ .image (fun x => a * x + b) A ⊆ E

/-- A reduction of the full statement to positive strictly decreasing null sequences.
Neither side of this equivalence is assumed or asserted unconditionally. -/
theorem reduction_to_nullSeq :
    (∀ A : Set ℝ, A.Infinite → Erdos120For A) ↔
      ∀ u : ℕ → ℝ, StrictAnti u → (∀ n, 0 < u n) →
        Filter.Tendsto u Filter.atTop (nhds 0) → Erdos120For (range u) :=
  Erdos120Reduction.all_infinite_iff_nullSeq

/-- Small local hitting sets would settle the conjecture. The existence of those
sets is an explicit hypothesis, and is the outstanding step in this approach. -/
theorem of_small_local_holes
    (h : ∀ u : ℕ → ℝ, StrictAnti u → (∀ n, 0 < u n) →
      Filter.Tendsto u Filter.atTop (nhds 0) → ∀ ε : ℝ, 0 < ε →
        ∃ G : Set ℝ, MeasurableSet G ∧ volume G < ENNReal.ofReal ε ∧
          Erdos120Covering.Hits (range u) G Erdos120Covering.localParameterBox) :
    ∀ A : Set ℝ, A.Infinite → Erdos120For A := by
  apply reduction_to_nullSeq.mpr
  intro u hu hpos hlim
  exact Erdos120Covering.avoidable_of_small_hits_local (h u hu hpos hlim)

/-- The conjecture holds for positive strictly decreasing null sequences whose
successive ratios tend to one. The ratio condition is an additional hypothesis. -/
theorem of_slow_decay {u : ℕ → ℝ}
    (hu : StrictAnti u) (hpos : ∀ n, 0 < u n)
    (hlim : Filter.Tendsto u Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n => u (n + 1) / u n)
      Filter.atTop (nhds 1)) :
    Erdos120For (range u) :=
  Erdos120Covering.avoidable_range_of_slow_decay hu hpos hlim hratio

/--
Let $A \subseteq \mathbb{R}$ be an infinite set. Must there be a set $E \subseteq \mathbb{R}$
of positive measure which does not contain any set of the shape $a * A + b$
for some $a,b \in \mathbb{R}$ and $a \neq 0$?
-/
theorem erdos_120 : ∀ A : Set ℝ, A.Infinite → Erdos120For A := by
  sorry

end Erdos120

theorem Erdos120.erdos_120.disproof : ¬ (type_of% @Erdos120.erdos_120) := sorry
