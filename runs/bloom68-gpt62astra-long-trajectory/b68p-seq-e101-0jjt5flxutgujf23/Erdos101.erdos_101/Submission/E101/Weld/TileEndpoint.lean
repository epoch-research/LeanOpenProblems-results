import Submission.E101.Weld.TilePrime

/-! # Arithmetic client: one finite prime set works for every finite crop

The exceptional set is a function **only of the literal catalogue** and the
number field. All seeds can be compared to any one of them. The comparison
is by a rational projectivity and at every remaining prime is scalar times
an integral *invertible* matrix. -/
namespace E101.Weld
open Finset Matrix Local SubfieldTest IsDedekindDomain NumberField
open scoped Classical NumberField
noncomputable section
variable {K L I τ W P : Type*} [Field K] [NumberField K] [Field L] {m : ℕ}

private theorem Catalogue.clean_exists (C : Catalogue τ I K m) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ p ∉ S, ∀ t ∈ C.menu, Clean (p.valuation K) (C.slots t) (C.col t) :=
  menu_clean (fun p : HeightOneSpectrum (𝓞 K) => p.valuation K) (cofinite_unit (𝓞 K)) _ _ _

/-- Construct once, before even specifying the ambient overfield, placement,
physical wire names, good tiles, or crop radius. Enlarge later if desired. -/
def Catalogue.exceptions (C : Catalogue τ I K m) : Finset (HeightOneSpectrum (𝓞 K)) := C.clean_exists.choose

theorem Catalogue.clean_off (C : Catalogue τ I K m) {p} (hp : p ∉ C.exceptions) {t} (ht : t ∈ C.menu) :
    Clean (p.valuation K) (C.slots t) (C.col t) := C.clean_exists.choose_spec p hp t ht

variable [NeZero m] {φ : K →+* L} {D : Patch W P} {A η τ₀ : ℝ} {s r N e b d R : ℕ} {o : Tile}
  {G : Tile → Bool} {C : Catalogue τ I K m}

/-- Strong ordered-pair version. The *same rational lift* works at every
prime off `C.exceptions`; it is a lift of the given ambient transition. -/
theorem Atlas.all_places (J : Atlas D A s G C φ) (H : D.Run A s G r N e d R η) (broad : C.Broad b)
    (cost : m*b ≤ e) {w z} (hw : w ∈ D.kept s G o R d η) (hz : z ∈ D.kept s G o R d η) :
    (∃ c : L, c ≠ 0 ∧ (J.changeTo w z : Mat m L) = c • (J.relative w z : Mat m K).map φ) ∧
      ∀ p ∉ C.exceptions, Match (p.valuation K) (J.relative w z : Mat m K) :=
  ⟨matrixPart_spec φ (J.seed_native H broad cost hw hz),
    fun _ hp => J.seed_match (fun _ ht => C.clean_off hp ht) broad H cost hw hz⟩

/-- End-to-end deterministic finite weld. The retained finset `Z` is
color independent. Every site of every retained tile is available to the
arithmetic client, with the original wire names. No lifted unmarked contact,
class-group/primitive global section, or coefficient calibration is needed
by this theorem. -/
theorem finite_weld (J : Atlas D A s G C φ) (H : D.Run A s G r N e d R η) (broad : C.Broad b)
    (cost : m*b ≤ e) (loss : τ₀ < 1) (paid : D.Paid s G o R d η τ₀) :
    ∃ Z : Finset Tile, ∃ w ∈ Z, Z ⊆ square o R ∧ (1-τ₀)*(square o R).card ≤ Z.card ∧
      r * Z.card ≤ (Z.biUnion (D.rows s)).card ∧ ∀ z ∈ Z,
      G z = true ∧ (∃ c : L, c ≠ 0 ∧ (J.changeTo w z : Mat m L) = c • (J.relative w z : Mat m K).map φ) ∧
        ∀ p ∉ C.exceptions, ∃ a : K, a ≠ 0 ∧ ∃ U : Mat m (O (p.valuation K)), IsUnit U ∧
          U.map (inc (p.valuation K)) = a • (J.relative w z : Mat m K) := by
  obtain ⟨w,hw⟩ := H.reference loss paid
  exact ⟨_,w,hw,filter_subset ..,H.population paid,H.kept_rows,fun z hz => ⟨H.good hz,J.all_places H broad cost hw hz⟩⟩

end
end E101.Weld
