import Submission.Scratch.KRoster6
import Submission.Scratch.TagEvent6

/-! # The unary angular spectrum of a genuine slot

No angular law is assigned to a dummy record. The support test uses only integer vertical
observer changes, even for a full real translation action, and does not require ergodicity.
-/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Erdos101.Ordinary29.OrdinaryModel
open KRoster

variable {Ω Γ A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω] {v : Γ →+ Plane}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : OrdinaryModel v P)
  [MeasurableSpace A] {g : Ω → ℕ → A}

/-- Old-to-new transport needed only on active names of this slot. -/
def SlotCovAt (j : Fin 4) (g : Ω → ℕ → A) (t : Γ) (x : Ω) : Prop :=
  ∀ i ∈ D.layout.line x, D.layout.slot x i = j → g (t +ᵥ x) (D.lineMove.perm t x i) = g x i

/-- The literal single lane from the ordinary registry. Nothing is assumed about the tag
map on the other three slots (the target can have a different compact descriptor per lane). -/
def slotRows (j : Fin 4) (g : Ω → ℕ → A) (hg : ∀ i, Measurable (g · i)) : Rows Ω A where
  active x i := i ∈ D.layout.line x ∧ D.layout.slot x i = j
  active_meas i := (D.layout.hline i).inter (measurableSet_eq_fun (D.layout.hslot i) measurable_const)
  tag := g
  tag_meas := hg
  b := D.layout.b
  b_meas := D.layout.hb

variable (j : Fin 4) (hg : ∀ i, Measurable (g · i))

/-- `ν_j`, the expected sum of tags in the half-open unit intercept strip of this slot. -/
abbrev slotSpectrum := (D.slotRows j g hg).spectrum P

theorem slotRows_finite : (D.slotRows j g hg).LocFinite :=
  fun x r ↦ (D.layout.finiteLines x r).subset (fun _ h ↦ ⟨h.1.1,h.2⟩)

theorem slotRows_unit_le (x : Ω) : (D.slotRows j g hg).slabCount x univ 0 1 ≤ (D.layout.slab x 1).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (D.layout.slab x 1).finite_toSet
  rintro i ⟨⟨hi,_⟩,_,hl,hu⟩
  change 0 ≤ D.layout.b x i at hl
  change D.layout.b x i < 1 at hu
  exact D.layout.mem_slab.mpr ⟨hi, (abs_of_nonneg hl).trans_le hu.le⟩

theorem slotRows_first : (D.slotRows j g hg).UnitFirst P := by
  have h := (hasFiniteIntegral_iff_enorm.mp (D.finite_first 1).hasFiniteIntegral).ne
  apply ne_top_of_le_ne_top (b := ∫⁻ x, ((D.layout.slab x 1).card : ℝ≥0∞) ∂P)
  · simpa only [Real.enorm_natCast, Nat.cast_one] using h
  · exact lintegral_mono fun x ↦ Nat.cast_le.mpr (D.slotRows_unit_le j hg x)

theorem slotSpectrum_finite : IsFiniteMeasure (D.slotSpectrum j hg) := by
  constructor
  rw [Rows.spectrum_apply _ _ (D.slotRows_finite j hg) MeasurableSet.univ]
  exact lt_top_iff_ne_top.mpr (D.slotRows_first j hg)

theorem slotSpectrum_null_iff_local {B : Set A} (hB : MeasurableSet B) :
    D.slotSpectrum j hg B = 0 ↔ ∀ᵐ x ∂P, ∀ i ∈ D.layout.line x, D.layout.slot x i = j →
      D.layout.b x i ∈ Ico 0 1 → g x i ∉ B := by
  let R := D.slotRows j g hg
  have hl : R.LocFinite := D.slotRows_finite j hg
  have hm : Measurable fun x ↦ (R.slabCount x B 0 1 : ℝ≥0∞) :=
    (measurable_of_countable (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp (R.measurable_slabCount hl hB 0 1)
  rw [Rows.spectrum_apply _ _ hl hB, lintegral_eq_zero_iff hm]
  apply Filter.eventually_congr
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change ((R.slabCount x B 0 1 : ℝ≥0∞) = 0) ↔ _
  rw [Nat.cast_eq_zero, Rows.slabCount, Set.ncard_eq_zero (R.finite_ids_strip hl x B 0 1), Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi hs hb htag
    exact h i ⟨⟨hi,hs⟩,htag,hb⟩
  · rintro h i ⟨⟨hi,hs⟩,htag,hb⟩
    exact h i hi hs hb htag

/-- Every true name can be seen in a unit intercept slab, by changing only the integer
height. Origin-boundary labels use the half-open convention. No stationarity of the mark
under a *sample-dependent* move or uncountable intersection is invoked. -/
theorem slotSpectrum_null_iff_all {B : Set A} (hB : MeasurableSet B)
    (ι : ℤ → Γ) (hι : ∀ n, v (ι n) = (0,(n:ℝ)))
    (hc : ∀ n, ∀ᵐ x ∂P, D.SlotCovAt j g (ι n) x) :
    D.slotSpectrum j hg B = 0 ↔ ∀ᵐ x ∂P, ∀ i ∈ D.layout.line x, D.layout.slot x i = j → g x i ∉ B := by
  rw [D.slotSpectrum_null_iff_local j hg hB]
  constructor
  · intro hl
    have moved (n : ℤ) := (D.preserving (ι n)).quasiMeasurePreserving.ae hl
    filter_upwards [ae_all_iff.2 moved, ae_all_iff.2 hc] with x hx hcx
    intro i hi hj
    let n : ℤ := ⌊D.layout.b x i⌋
    have hat : D.layout.b (ι n +ᵥ x) (D.lineMove.perm (ι n) x i) ∈ Ico 0 1 := by
      rw [D.b_cov _ x i hi, hι]
      simp only [mul_zero, add_zero]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [← hcx n i hi hj]
    exact hx n _ ((D.lineMove.live _ x i).2 hi) ((D.slot_cov _ x i hi).trans hj) hat
  · exact fun h ↦ h.mono fun x hx i hi hj _ ↦ hx i hi hj

/-- Ready-to-use AE support readout for the same ambient lifts as `ae_eventLaw_iff_all`. -/
theorem ae_slotSpectrum_iff_all (hlift : ∃ ι : Site → Γ, ∀ s, v (ι s) = lattice s)
    (hc : ∀ t, ∀ᵐ x ∂P, D.SlotCovAt j g t x) {q : A → Prop} (hq : MeasurableSet {a | q a}) :
    (∀ᵐ a ∂(D.slotSpectrum j hg), q a) ↔ ∀ᵐ x ∂P, ∀ i ∈ D.layout.line x, D.layout.slot x i = j → q (g x i) := by
  obtain ⟨ι,hι⟩ := hlift
  have hn (n : ℤ) : v (ι (0,n)) = (0,(n:ℝ)) := by rw [hι]; simp [lattice]
  apply ae_iff.trans
  simpa only [compl_ofPred, mem_ofPred_eq, not_not] using
    D.slotSpectrum_null_iff_all j hg hq.compl (fun n ↦ ι (0,n)) hn (fun n ↦ hc (ι (0,n)))

end Erdos101.Ordinary29.OrdinaryModel
