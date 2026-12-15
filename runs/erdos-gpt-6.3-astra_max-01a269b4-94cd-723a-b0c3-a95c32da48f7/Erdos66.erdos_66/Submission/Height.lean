import Mathlib

/-! Integer coordinates and coordinate bounds in a number field. -/
namespace Erdos66
open NumberField
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

abbrev Idx (K : Type) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)
noncomputable abbrev zcoord (x : 𝓞 K) (i : Idx K) : ℤ :=
  (RingOfIntegers.basis K).repr x i

def Small (n : ℕ) (x : 𝓞 K) : Prop := ∀ i, (zcoord x i).natAbs ≤ n

end Erdos66
