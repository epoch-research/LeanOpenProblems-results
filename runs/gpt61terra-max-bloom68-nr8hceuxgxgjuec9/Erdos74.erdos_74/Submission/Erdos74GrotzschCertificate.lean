import Submission.Erdos74Grotzsch
import Lean.Util.CollectAxioms

/-!
# Finite lower-bound certificates for the eleven-vertex graph

For each size from five to eleven, the displayed vertex set requires at least
`startupBudget` monochromatic edges in every two-coloring.  The test is
exhaustive but uses `decide` and kernel reduction, not native evaluation.
-/

open SimpleGraph
open Research74Grotzsch

namespace Research74GrotzschCertificate

/-- A size-`i+5` vertex set attaining the startup profile. -/
def witnessSet : Fin 7 → Finset (Fin 11)
  | 0 => {0,1,2,3,4}
  | 1 => {0,1,2,3,4,5}
  | 2 => {0,1,2,3,4,5,6}
  | 3 => {0,1,2,3,4,5,6,8}
  | 4 => {0,1,2,3,4,5,6,7,8}
  | 5 => {0,1,2,3,4,5,6,7,8,9}
  | _ => {0,1,2,3,4,5,6,7,8,9,10}

lemma witnessSet_card (i : Fin 7) : (witnessSet i).card = i.val + 5 := by
  fin_cases i <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Each undirected edge is represented just once in `edgeTable`. -/
lemma edgeTable_injective : ∀ p q : Fin 11 × Fin 11,
    p ∈ edgeTable.toFinset → q ∈ edgeTable.toFinset →
    s(p.1, p.2) = s(q.1, q.2) → p = q := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma edgeTable_adjacent : ∀ p : Fin 11 × Fin 11,
    p ∈ edgeTable.toFinset → F.Adj p.1 p.2 := by
  decide

/-- Edges of the induced graph on `S` whose endpoints are both in `C` or
    both outside `C`. -/
def monoPairs (S C : Finset (Fin 11)) : Finset (Fin 11 × Fin 11) :=
  edgeTable.toFinset.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S ∧ (p.1 ∈ C ↔ p.2 ∈ C))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The seven lower-bound certificates.  Complementing colors lets us assume
    `0 ∉ C`, while vertices outside `S` do not affect the test. -/
lemma witness_monochromatic_lower : ∀ i : Fin 7, ∀ C : Finset (Fin 11),
    C ⊆ witnessSet i → 0 ∉ C →
    startupBudget (witnessSet i).card ≤ (monoPairs (witnessSet i) C).card := by
  decide

end Research74GrotzschCertificate

open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74GrotzschCertificate
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if ns.isPrefixOf name then names.push name else names
  if declarations.isEmpty then
    throwError "No declarations found in namespace {ns}"
  for name in declarations do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Declaration {name} depends on disallowed axiom {axiomName}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations; permitted: propext, Classical.choice, Quot.sound."

#print axioms Research74GrotzschCertificate.witness_monochromatic_lower
