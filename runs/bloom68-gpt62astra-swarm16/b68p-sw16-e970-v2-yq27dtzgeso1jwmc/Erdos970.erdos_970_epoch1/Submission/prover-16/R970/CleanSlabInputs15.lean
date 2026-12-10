import Submission.R970.DirtyCofactor6Slab12
import Submission.R970.ColumnPayoff12

/-! The literal f631 family supplies every leaf premise of the paid purge.
Kept producer-only so this application can be checked on the actual slab
without importing any of the source geometry or decoder. -/
namespace Erdos970.CleanSlab15
open Filter Real Finset MarkedBox12 Joint12 F185

/-- `s` only is fixed before H, not the dyad/configuration or the labels. -/
theorem eventually_inputs (s : ℕ) : ∀ᶠ H : ℕ in atTop,
    ∀ {Cg Q w W : ℝ} {B : Config} {S : Finset (List ℕ)}, Slab12.Dims B s H Cg Q →
    B.Certified S w W →
      W ≤ mass (Family.parents (box B) (B.tags S)) ∧
      (∀ T ∈ B.tags S, ∀ P ∈ B.terms T, ∀ u ∈ grid B.η T.axes, B.X ≤ (T.parent P u : ℝ)) ∧
      ∀ T ∈ B.tags S, ∀ P ∈ B.terms T, ∀ u ∈ grid B.η T.axes,
        (P : ℝ) * (u.prod : ℝ) ≤ (H : ℝ)^(0.44 : ℝ) := by
  filter_upwards [DirtyCofactor6.eventually_slab44 s] with H co
  intro Cg Q w W B S dim cert
  refine ⟨cert.weight, ?_, ?_⟩
  · intro T ht P hp u hu
    have hd := (cert.actual _ (mem_biUnion.mpr ⟨T, ht, B.mem_parents.mpr ⟨P,hp,u,hu,rfl⟩⟩)).dyad.1
    linarith only [hd, B.hX]
  · simpa only [show (44/100 : ℝ) = 0.44 by norm_num] using co dim cert

end Erdos970.CleanSlab15
