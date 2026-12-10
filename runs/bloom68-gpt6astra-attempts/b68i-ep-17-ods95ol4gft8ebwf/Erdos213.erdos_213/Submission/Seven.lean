import Submission.Support
import Submission.Arithmetic

/-!
# The seven-point arithmetic certificate, connected to Euclidean geometry

This optional companion to `Erdos213Support` instantiates the general bridge with
the supplied seven-point certificate. All distinct tuples are checked using
kernel reduction (`decide`), not `native_decide` or an added axiom. Only existence
for cardinalities at most seven is concluded; neither target theorem is imported.
-/

namespace Support.Seven

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev x : Fin 7 → ℤ := Erdos213Arithmetic.x
abbrev y : Fin 7 → ℤ := Erdos213Arithmetic.y
abbrev d : Fin 7 → Fin 7 → ℤ := Erdos213Arithmetic.d

theorem coordinates_injective : Function.Injective (fun i => (x i, y i)) := by
  intro i j h
  by_contra hij
  exact Erdos213Arithmetic.x_distinct i j hij (congrArg Prod.fst h)

/-- The supplied ordered-triple certificates also hold for every distinct triple. -/
theorem orientation_cert : ∀ i j k : Fin 7,
    i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0 := by decide

/-- The supplied ordered-quadruple certificates also hold for every distinct quadruple. -/
theorem circle_cert : ∀ i j k l : Fin 7,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → circle x y i j k l ≠ 0 := by
  decide

/-- A complete seven-point configuration, including the Euclidean geometry conditions. -/
theorem configuration : Configuration (latticeSet x y) 7 :=
  lattice_configuration x y d Erdos213Arithmetic.distance_squares
    Erdos213Arithmetic.distance_nonnegative coordinates_injective orientation_cert circle_cert

/-- The existential predicate holds for every size from zero through seven. -/
theorem exists_configuration_le_seven {n : ℕ} (hn : n ≤ 7) :
    ∃ S : Set Plane, Configuration S n :=
  exists_configuration_mono ⟨_, configuration⟩ hn


end Support.Seven
