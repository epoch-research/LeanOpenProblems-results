import Submission.NoWords12
import Submission.StencilGoal12

/-! Application of the arithmetic exclusion to the genuine sampled families
of a chosen component. Only the masked field, never the full primary field,
is assumed finitely generated; that instance is taken from the family. -/
namespace Erdos101.WindowScene12.Core
open Board12 RankRows12 SeedCoords12 PrimaryGeo12 GainWords13
open scoped Classical
variable {E L F : Type} {A D K Y J : Type*} [Nonempty Y]
variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {ax : Fin 4 → Fin 2 → K} {go back : Fin 4 → D} {ω : World A D K} {t : Fin 4 → Rank → ℤ}
variable {leg : Codes.Legal t (rowCode ax go back ω) Y J} {cov : Codes.Covered (rowCode ax go back ω)}
variable {atSite : E ↪ Occ ax go back ω} {Q : Set E}

/-- Exactly the `terminal` of `StencilHits12.deny` (and therefore
`SceneDeny6.deny`) at a source-world core with small row and site types. -/
theorem no_words {c : Core L leg cov atSite Q} {v : Rank × K → F}
    (h : NoWords) (P : c.Family v) (emb : Core.masked atSite Q v →+* ℝ)
    [Nonempty (Subtype c.keep)] (m : ℕ) (roots : ℕ → Finset Rank) :
    ¬ Nonempty (Motifs P.scene.liftData (Fin (m+1)) (fun n => ↥(roots n))) := by
  rintro ⟨paths⟩
  let : Algebra.EssFiniteType ℚ (Core.masked atSite Q v) := P.fg
  exact h P.scene.liftData emb m roots paths

end Erdos101.WindowScene12.Core
