import Submission.Erdos74FiniteEquiv
import Lean.Util.CollectAxioms

/-!
# Optional axiom audit for the Erdős 74 developments

Build or run this module separately to check all declarations in the three
new namespaces. It rejects every axiom except `propext`, `Classical.choice`,
and `Quot.sound`, and prints the dependencies of representative results.
This audit module is not imported by the mathematical developments.
-/

open Lean Elab Command in
run_cmd do
  let prefixes : Array Name := #[`Independent74, `Research74Sigma, `Research74FiniteEquiv]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if prefixes.any (fun ns => ns.isPrefixOf name) then names.push name else names
  for ns in prefixes do
    unless declarations.any (fun name => ns.isPrefixOf name) do
      throwError "No declarations found in namespace {ns}"
  for name in declarations do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Declaration {name} depends on disallowed axiom {axiomName}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations; permitted: propext, Classical.choice, Quot.sound."

#print axioms Independent74.max_bound_iff
#print axioms Independent74.max_bound_iff_induced
#print axioms Independent74.countable_witness_of_chromatic_top
#print axioms Independent74.nat_witness_of_any_universe
#print axioms Independent74.ulift_witness_from_nat
#print axioms Independent74.universe_equiv_nat
#print axioms Independent74.formal_spec_iff_nat
#print axioms Independent74.formal_spec_iff_monotone_nat
#print axioms Independent74.formal_spec_iff_induced_property
#print axioms Research74Sigma.bipartite_of_fiber_bipartizations
#print axioms Research74Sigma.liftedDeletions_finite_card_le
#print axioms Research74Sigma.sigmaGraph_maxDist_le_of_component_budgets
#print axioms Research74Sigma.geometric_shares_le
#print axioms Research74Sigma.sigmaGraph_maxDist_le_of_geometric_shares
#print axioms Research74Sigma.sigmaGraph_chromatic_top
#print axioms Research74Sigma.finitePrinciple_implies_spec_type0
#print axioms Research74FiniteEquiv.spec_implies_finitePrinciple
#print axioms Research74FiniteEquiv.finitePrinciple_iff_spec
