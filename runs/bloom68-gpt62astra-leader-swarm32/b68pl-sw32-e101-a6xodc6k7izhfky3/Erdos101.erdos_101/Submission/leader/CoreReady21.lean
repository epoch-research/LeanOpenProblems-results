import Submission.Components21
import Submission.MaxProvider15
import Submission.Central21

/-! The finite-generation, component and finite-window sources all live over
the same probability-one set of marked rank charts. -/
namespace Erdos101.Seed.Ordinal.Pointer
open MeasureTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (P : Pointer Ω (Fin 4) μ) {K : Set Ω}

theorem ae_prepared (U : P.Cut K) :
    ∀ᵐ x ∂μ, ∀ {E : Type*} {Row : Fin 4 → Type*} (O : OrbitBase P x E Row), Nonempty (P.Ready U O) :=
  P.ae_ready (maxBounds_of_run P.shift (funext P.zero) P.add P.station) U

namespace Ready
variable {P} {U : P.Cut K} {x : Ω} {E : Type*} {Row : Fin 4 → Type*} {O : OrbitBase P x E Row} (A : P.Ready U O)

/-- The concrete component in the source probabilities can be specified
on the original rank grid (including the unkept roots).  Only invariance
along true retained rows is required. -/
def piece (v : Set Rank) : Set ((orbitFrame O).mask K) := {e | O.site e.val∈v}

lemma piece_saturated (v : Set Rank) (share : ∀ e f, P.shift (O.site e) x∈K → P.shift (O.site f) x∈K →
    ∀i,O.row i e=O.row i f → (O.site e∈v ↔ O.site f∈v)) :
    A.data.web.Saturated (piece (O:=O) (K:=K) v) := by
  intro l e f hm he hf
  let M := orbitFrame O
  have h1 := (M.name_mem ..).mp ((A.data.web_rows ..).mp he)
  have h2 := (M.name_mem ..).mp ((A.data.web_rows ..).mp hf)
  exact (share e.val f.val e.property f.property l.val.1 (h1.symm.trans h2)).mp hm

end Ready
end Erdos101.Seed.Ordinal.Pointer
