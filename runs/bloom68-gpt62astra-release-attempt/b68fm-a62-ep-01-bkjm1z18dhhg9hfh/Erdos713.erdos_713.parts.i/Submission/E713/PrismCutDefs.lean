import Submission.E713.PrismUpperDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph
namespace Erdos713Partial.Prism

/-- A raw instance can prescribe colors for at most eight vertices. Equality is permitted
between witnesses; only inconsistent prescriptions are forbidden. -/
noncomputable abbrev MatchColor {V I : Type} (p : I → Fin 8 → V) (color : V → Fin 5) (i : I) : Prop :=
  ∀ j, color (p i j) = min j.val 4

def CutLemma : Prop := ∀ {V I : Type} [Fintype V] [Fintype I] (p : I → Fin 8 → V),
 (∀ i j k, p i j = p i k → min j.val 4 = min k.val 4) → ∃ color : V → Fin 5,
 Nat.card I ≤ 5^8 * num (MatchColor p color)
end Erdos713Partial.Prism
