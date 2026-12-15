import Submission.Erdos74GrotzschExact
import Submission.Erdos74Girth7Infinite
import Submission.Erdos74ExactOddGirth

/-!
# Verified four-chromatic partials for Erdős 74

This is the convenient entry point for the independent, axiom-audited
partials:

* `Research74TriangleFreeFourExact.four_chromatic_with_exact_startup_on_nat`
  uses the explicit eleven-vertex Mycielskian of `C₅`.  For the specification's
  actual maximum over all finite subgraphs, its profile is exactly 0 through
  size 4, 1 at sizes 5--7, 2 at sizes 8--9, 3 at size 10, and 4 at size 11.
* `Research74Girth7Infinite.odd_girth_seven_of_six_from_seven` uses an explicit
  22-vertex layered Mycielski graph, giving odd girth exactly 7 and zero local
  distances through size 6 when a divergent budget is at least 6 thereafter.
* `Research74ArbitraryStartup.four_chromatic_with_arbitrary_startup_on_nat`
  gives any prescribed finite zero startup using a finite shift-graph critical
  component and slow odd cycles.  Its explicit uniform budget is very large.
* `Research74ExactOddGirth.exact_odd_girth_for_odd` gives exactly any specified
  odd girth `q ≥ 3` by adjoining a `q`-cycle, at the cost of one extra unit in
  the already large uniform startup bound.

All these witnesses have chromatic number exactly four, not infinite chromatic
number.  The imports use `Spec` for definitions, not its sorry-backed theorem
or disproof.  Namespace-wide audits in the imported modules reject every axiom
other than `propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms Research74Grotzsch.chromatic_four
#print axioms Research74GrotzschExact.max_profile
#print axioms Research74TriangleFreeFourExact.four_chromatic_with_exact_startup_on_nat
#print axioms Research74Girth7Infinite.odd_girth_seven_with_finite_bipartizations_on_nat
#print axioms Research74ShiftFour.finite_four_with_explicit_startup
#print axioms Research74ArbitraryStartup.four_chromatic_with_arbitrary_startup_on_nat
#print axioms Research74ExactOddGirth.exact_odd_girth_for_odd
