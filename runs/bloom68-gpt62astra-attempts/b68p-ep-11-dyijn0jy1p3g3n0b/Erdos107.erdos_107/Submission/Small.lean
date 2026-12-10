import Mathlib.Tactic.Sat.FromLRAT
import Submission.SmallPatterns

/-!
# Exact small Erdős–Szekeres upper bounds

The finite search excludes a counterexample by refuting the orientation cubes
in `SmallPatterns`. CaDiCaL (from the Lean distribution) is used only to *find*
a resolution proof. Mathlib's `fromLRATAux` constructs ordinary Lean proof
terms, and the resulting formula must be definitionally equal to `fmla` of the
geometric cubes. No solver result or native evaluation is used as a proof.
Both intermediate text files live in the system temporary directory.
-/

namespace Erdos107.Small

open Mathlib.Tactic

private def lit (l : Nat × Bool) : Sat.Literal := if l.2 then .neg l.1 else .pos l.1

private def fmla (cs : List Cube) : Sat.Fmla := cs.map (List.map lit)

private theorem sat_clause (v : Nat → Bool) (c : Cube) :
    Sat.Valuation.satisfies (fun i => v i = true) (c.map lit) ↔ ¬ Matches v c := by
  induction c with
  | nil => simp [Sat.Valuation.satisfies, Matches]
  | cons a c ih =>
    rcases a with ⟨i,b⟩
    have hmc : Matches v ((i,b)::c) ↔ v i = b ∧ Matches v c := List.forall_mem_cons
    change (Sat.Valuation.neg (fun i => v i = true) (lit (i,b)) →
      Sat.Valuation.satisfies _ (c.map lit)) ↔ _
    rw [hmc, ih]
    cases b <;> cases hi : v i <;> simp [lit, Sat.Valuation.neg, hi]

private theorem refute_of_sat {cs : List Cube} (h : Sat.Fmla.proof (fmla cs) []) (v : Nat → Bool) :
    ¬ Avoids v cs := by
  intro hv
  apply h (fun i => v i = true)
  constructor
  intro c hc
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
  exact (sat_clause v s).mpr (hv _ hs)

open Lean Elab Term

/-- Elaborate a refutation of the given orientation cubes. -/
local elab "sat_cover% " data:term : term => do
  let cs ← unsafe evalTerm (List Cube) (mkApp (mkConst ``List [.zero]) (mkConst ``Cube)) data
  let dimacsLit := fun (i,b) => (if b then "-" else "") ++ toString (i+1 : Nat)
  let rows := cs.map fun c => String.intercalate " " (c.map dimacsLit ++ ["0"])
  let m := cs.foldl (fun m c => c.foldl (fun m l => max m (l.1+1)) m) 0
  let dimacs := s!"p cnf {m} {cs.length}\n" ++ String.intercalate "\n" rows ++ "\n"
  let exe := (← IO.appDir) / "cadical"
  let lrat ← IO.FS.withTempFile fun h src => IO.FS.withTempFile fun _ dest => do
    h.putStr dimacs; h.flush
    -- Disable SAT preprocessing: the Mathlib replayer handles RUP steps.
    let proc ← IO.Process.output {
      cmd := exe.toString
      args := #["--plain", "--lrat", "--no-binary", src.toString, dest.toString] }
    unless proc.exitCode == 20 do
      throwError "orientation search did not return UNSAT (exit {proc.exitCode}): {proc.stderr}"
    IO.FS.readFile dest
  let (_, _, _, pr) ← Sat.fromLRATAux dimacs lrat (← mkAuxName `cover)
  return pr

section
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem triangle : ∀ v, ¬ Avoids v (cubes 2 3) :=
  refute_of_sat (sat_cover% (cubes 2 3))

private theorem quadrilateral : ∀ v, ¬ Avoids v (cubes 4 4) :=
  refute_of_sat (sat_cover% (cubes 4 4))

private theorem pentagon : ∀ v, ¬ Avoids v (cubes 8 5) :=
  refute_of_sat (sat_cover% (cubes 8 5))

end

end Erdos107.Small

open EuclideanGeometry
namespace Erdos107

/-- The sharp upper bounds for triangles, quadrilaterals and pentagons. -/
theorem small_good_card_le_five {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 5) :
    ∀ P : Finset ℝ², P.card = 2^(n-2)+1 → NonTrilinear (P : Set ℝ²) → HasConvexNGon n P := by
  interval_cases n
  · exact Small.of_refutation (by decide) Small.triangle
  · exact Small.of_refutation (by decide) Small.quadrilateral
  · exact Small.of_refutation (by decide) Small.pentagon

end Erdos107
