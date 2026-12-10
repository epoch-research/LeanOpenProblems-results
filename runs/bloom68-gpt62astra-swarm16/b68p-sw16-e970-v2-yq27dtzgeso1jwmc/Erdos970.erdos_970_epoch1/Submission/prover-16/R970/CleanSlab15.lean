import Submission.R970.CleanSlabInputs15
import Submission.R970.CleanIncidence15

/-! # The clean part of the actual `ColumnPayoff12` dyad

Feed `eventually_quarter` the `Paid` field of f595 on the dictionary for the
canonical signed phase. The mass conclusion is verbatim the dirty inequality
of `Joint12.OnFamily`. Source economy uses the original fractional exponent
(literal f628 and definitionally f643 `rawEco`); f645 converts to decimal
for the inside of f598. Only populated tags survive.
-/
namespace Erdos970.CleanSlab15
open Filter Real MarkedBox12 Joint12 F185 DirtyDictionary6

/-- Fix only `s` before the height threshold. The dictionary and signed
origin may vary; for joint use choose `D` once at `H` and the common phase,
before the dyads, not one dictionary per tag/mode. -/
theorem eventually_quarter (s : ℕ) : ∀ᶠ H : ℕ in atTop,
    ∀ {A Cg Q : ℝ} {B : Config} {S : Finset (List ℕ)} {D : Finset ℚ},
    Slab12.Dims B s H Cg Q → (log H)^A ≤ Q → Q ≤ (log H)^(2*A) →
    B.Certified S (Q^(0.8 : ℝ)) (familyCoeff * log Q / (log H)^2) →
    Paid H D A familyCoeff (1/4) → ∀ a : ℤ,
      let r : ℕ → ℤ := fun d => shift (-a) d
      ∃ J ⊆ B.tags S,
        harmonic (((B.tags S) \ J).biUnion B.parents) ≤ (1/4 : ℝ) * harmonic (B.family S) ∧
        ∀ T ∈ J, let src := Dirty14.source? H D r T.m
          0 < T.m ∧ (B.terms T).Nonempty ∧ (grid B.η T.axes).Nonempty ∧
          (∀ x ∈ src, Dirty14.Economical H T.m (r T.m) x) ∧
          (∀ x ∈ D, Dirty14.Economical H T.m (r T.m) x → src = some x) := by
  filter_upwards [eventually_inputs s] with H inputs
  intro A Cg Q B S D dim loQ hiQ cert pay a r
  obtain ⟨before, lower, cofactor⟩ := inputs dim cert
  obtain ⟨J, sub, cost, good⟩ := CleanIncidence15.select (box B) (B.tags S) r pay
    loQ hiQ dim.axis (by norm_num) B.hX before lower cofactor
  exact ⟨J, sub, cost, good⟩

end Erdos970.CleanSlab15
