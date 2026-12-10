import Submission.SeedCoords12
import Submission.RealField27
import Submission.RawOrbit27
import Submission.FieldGeo27

/-! Finite generation and a real embedding for the masked field of a retained incidence component. -/

namespace Erdos101.SeedMask27
open RankLaw27 StationaryLimit27 RankRows12 ShearedWeb12 SeedCoords12
variable {A D K E L : Type*}

/-- If a Boolean mask names the physical sites of `Q`, pulling it back to registers
is exactly the mask used by the seed field. No enumeration or choice of a site. -/
theorem physicalMask_eq (loc : E → Rank) (Q : Set E) (m : Rank → Bool)
    (hm : ∀ g, m g = true ↔ ∃ e ∈ Q, loc e = g) :
    (Prod.fst ⁻¹' (loc '' Q) : Set (Rank × K)) = {z | m z.1 = true} := by
  ext z; exact (hm z.1).symm

/-- A telescope on retained `E` suffices for a saturated `Q : Set E`. Keep every
raw register at precisely the physical sites of `Q`, not at all retained sites. -/
theorem finite_real (ax : Fin 4 → Fin 2 → K) (dir : Fin 4 → Bool → D) (ω : World A D K)
    (full : ∀ k, ∃ i j, ax i j = k) (hm : FieldGeo27.Matches ω) (ha : FieldGeo27.Admits ax ω)
    (leg : Codes.Legal Web.time (RawOrbit27.code ax dir ω) P P) (cov : Codes.Covered (RawOrbit27.code ax dir ω))
    (atSite : E ↪ Occ ax (dir · true) (dir · false) ω) {I : L → E → Prop}
    (label : E × Fin 4 → L) (onto : Function.Surjective label)
    (same : ∀ a b, label a = label b ↔ idOf (Codes.coherent_decode leg cov) atSite a =
      idOf (Codes.coherent_decode leg cov) atSite b) (listed : ∀ l e, I l e ↔ ∃ i, label (e,i) = l)
    (tel : Seed.Telescope I) (Q : Set E) (closed : ∀ a b, label a = label b → (a.1 ∈ Q ↔ b.1 ∈ Q)) :
    let T : Set (Rank × K) := Prod.fst ⁻¹' ((fun e => (atSite e).val) '' Q)
    let F := (MaskedField27.diag (RankField27.diag ω) T).CoordField
    Algebra.EssFiniteType ℚ F ∧ Nonempty (F →+* ℝ) := by
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  intro T F
  obtain ⟨s,hs,span⟩ := array_seed ax (dir · true) (dir · false) ω leg cov atSite
    (RankField27.coords ω) hm ha label onto same listed tel Q closed
  rw [mask_eq _ ax full Q] at hs span
  rw [show (DivisionRing.toRatAlgebra : Algebra ℚ (RankField27.F ω)) =
    OreLocalization.instAlgebra from Subsingleton.elim _ _] at span
  have fg : Algebra.EssFiniteType ℚ F := MaskedField27.finite_of_seed id (fun _ => T) ω s hs span
  exact ⟨fg, MaskedField27.real _ T fg⟩

end Erdos101.SeedMask27
