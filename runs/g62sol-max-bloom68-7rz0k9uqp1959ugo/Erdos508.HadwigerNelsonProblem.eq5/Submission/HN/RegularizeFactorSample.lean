import Submission.HN.RegularizeFactorOrbit
import Submission.HN.RegularizeFactorMeasurable
import Submission.HN.OpenNormalizeAngular
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# From the real factor to an exact closed-list palette

Select the first label with positive weight in any band. The weight constraints
hold almost surely for each fixed site or exact edge. Joint measurability is
what permits Fubini in the ordinary site and angle variables before sampling
one frame. Density representatives and the checked small-translation completion
then keep the same closed lists at every site.
-/

namespace HN.Regularize

open Set Filter Function MeasureTheory Topology
open OpenNormalize (AngularPalette Palettes colorClass turn)
open scoped BigOperators

noncomputable section

namespace Factor

variable {T : Type*}

private def labelTests (E : Label → Set T) (n : ℕ) : Set T :=
  if n < 5 then E (Fin.ofNat 5 n) else univ

private theorem labelTests_cover (E : Label → Set T) (t : T) : ∃ n, t ∈ labelTests E n :=
  ⟨5, by simp [labelTests]⟩

/-- Pick the least allowed label; the fallback is zero if no label is allowed. -/
private def pickLabel (E : Label → Set T) (t : T) : Label :=
  Fin.ofNat 5 (firstTest (labelTests_cover E) t)

private theorem pickLabel_mem (E : Label → Set T) (t : T) (h : ∃ i, t ∈ E i) :
    t ∈ E (pickLabel E t) := by
  classical
  obtain ⟨i, hi⟩ := h
  have hi' : Fin.ofNat 5 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hs : t ∈ labelTests E i.val := by simpa only [labelTests, if_pos i.isLt, hi'] using hi
  have hle : firstTest (labelTests_cover E) t ≤ i.val := Nat.find_min' (labelTests_cover E t) hs
  have ht : t ∈ labelTests E (firstTest (labelTests_cover E) t) := Nat.find_spec (labelTests_cover E t)
  simpa only [labelTests, if_pos (hle.trans_lt i.isLt), pickLabel] using ht

private theorem measurable_pickLabel [MeasurableSpace T] (E : Label → Set T)
    (hE : ∀ i, MeasurableSet (E i)) : Measurable (pickLabel E) := by
  have h (n : ℕ) : MeasurableSet (labelTests E n) := by
    by_cases hn : n < 5 <;> simp [labelTests, hn, hE]
  exact (measurable_of_countable (Fin.ofNat 5)).comp (measurable_natFind h (labelTests_cover E))

end Factor

namespace InvariantLift

variable {c : AlgebraicPattern Label}
variable (L : InvariantLift (algPatternAction Label) algebraicFrames.subtype c frameHaar)

local notation "Z" => AlgebraicPattern Label × Frames

/-- Simultaneous measurability of the sampled palette as a function of the real site
and the lifted configuration, with constraints a.e. for each fixed site or edge. -/
theorem exists_jointPalette (hcoef : Factor.UnitCoefficientIdentity L.frameRep)
    {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    (hlist : ∀ᵐ z ∂L.measure, ∀ a : AlgPlane, frameApply z.2 (a : ℂ) ∈ F (z.1.label a)) :
    ∃ C : ℂ × Z → Label, Measurable C ∧
      (∀ x : ℂ, ∀ᵐ z ∂L.measure, frameApply z.2 x ∈ F (C (x, z))) ∧
      ∀ x y : ℂ, dist x y = 1 → ∀ᵐ z ∂L.measure, C (x, z) ≠ C (y, z) := by
  classical
  choose W hWm hW using fun (n : ℕ) (i : Label) =>
    Factor.exists_jointRepresentative (L.uniformContinuous_realWeight (n : ℝ) i).continuous
  let E (i : Label) : Set (ℂ × Z) := {p | ∃ n : ℕ, 0 < W n i p}
  let C := Factor.pickLabel E
  have hE (i : Label) : MeasurableSet (E i) := by
    have he : E i = ⋃ n : ℕ, {p | 0 < W n i p} := by ext; simp [E]
    rw [he]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (hWm n i)
  have hrep (x : ℂ) : ∀ᵐ z ∂L.measure, ∀ (n : ℕ) (i : Label),
      W n i (x, z) = L.realWeight (n : ℝ) i x z :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => hW n i x
  have hpos (x : ℂ) : ∀ᵐ z ∂L.measure, ∃ n : ℕ, 0 < W n (C (x, z)) (x, z) := by
    have hs : ∀ᵐ z ∂L.measure, ∀ n : ℕ,
        z.2 ∈ siteBand n x → ∑ i : Label, L.realWeight (n : ℝ) i x z = 1 :=
      ae_all_iff.mpr fun n => L.sum_realWeight_ae n x
    filter_upwards [hrep x, hs] with z hz hsum
    apply Factor.pickLabel_mem E (x, z)
    obtain ⟨n, hn⟩ := exists_nat_ge ‖frameApply z.2 x‖
    have hsum' : ∑ i : Label, W n i (x, z) = 1 := by
      simpa only [hz] using hsum n hn
    by_contra! hnopos
    have hle : ∑ i : Label, W n i (x, z) ≤ 0 :=
      Finset.sum_nonpos fun i _ => le_of_not_gt (fun hp => hnopos i ⟨n, hp⟩)
    linarith
  refine ⟨C, Factor.measurable_pickLabel E hE, fun x => ?_, fun x y hxy => ?_⟩
  · have hkeep : ∀ᵐ z ∂L.measure, ∀ (n : ℕ) (i : Label),
        frameApply z.2 x ∉ F i → L.realWeight (n : ℝ) i x z = 0 :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => L.realWeight_ae_list hF hlist n i x
    filter_upwards [hrep x, hpos x, hkeep] with z hz hpos' hk
    obtain ⟨n, hn⟩ := hpos'
    by_contra hnot
    rw [hz, hk _ _ hnot] at hn
    exact lt_irrefl 0 hn
  · have hd : ∀ᵐ z ∂L.measure, ∀ (n m : ℕ) (i : Label),
        L.realWeight (m : ℝ) i y z * L.realWeight (n : ℝ) i x z = 0 :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => ae_all_iff.mpr fun i =>
        L.realWeight_ae_disjoint hcoef n m i x y hxy
    filter_upwards [hrep x, hrep y, hpos x, hpos y, hd] with z hx hy hxpos hypos hdisj he
    obtain ⟨n, hn⟩ := hxpos
    obtain ⟨m, hm⟩ := hypos
    rw [hx] at hn
    rw [hy, ← he] at hm
    exact (mul_pos hm hn).ne' (hdisj n m (C (x, z)))

/-- Fubini is applied to the ordinary real sample, never to the original palette
or to its orbit on the pattern lift. -/
theorem exists_angularSample (hcoef : Factor.UnitCoefficientIdentity L.frameRep)
    {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    (hlist : ∀ᵐ z ∂L.measure, ∀ a : AlgPlane, frameApply z.2 (a : ℂ) ∈ F (z.1.label a)) :
    ∃ g : Frames, ∃ d : ℂ → Label, AngularPalette (fun i => frameApply g ⁻¹' F i) d := by
  let : SigmaFinite L.measure := L.sigmaFinite
  let : NeZero L.measure := ⟨L.measure_ne_zero (NeZero.ne frameHaar)⟩
  obtain ⟨C, hC, hsub, hproper⟩ := L.exists_jointPalette hcoef hF hlist
  have hf : Measurable (fun p : ℂ × Z => frameApply p.2.2 p.1) :=
    ((continuous_translation.measurable.comp (measurable_snd.comp measurable_snd)).add
      ((continuous_multiplier.measurable.comp (measurable_snd.comp measurable_snd)).mul measurable_fst))
  have hsubm : MeasurableSet {p : ℂ × Z | frameApply p.2.2 p.1 ∈ F (C p)} := by
    have he : {p : ℂ × Z | frameApply p.2.2 p.1 ∈ F (C p)} =
        ⋃ i : Label, C ⁻¹' {i} ∩ (fun p => frameApply p.2.2 p.1) ⁻¹' F i := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun hp => ⟨C p, rfl, hp⟩, fun ⟨i, hi, hp⟩ => hi.symm ▸ hp⟩
    rw [he]
    exact MeasurableSet.iUnion fun i => (hC (measurableSet_singleton i)).inter (hf (hF i).measurableSet)
  have hs : ∀ᵐ z ∂L.measure, ∀ᵐ x ∂(volume : Measure ℂ), frameApply z.2 x ∈ F (C (x, z)) :=
    (Measure.ae_ae_comm (μ := volume) (ν := L.measure) hsubm).mp (ae_of_all _ hsub)
  let A := (volume : Measure ℝ).prod (volume : Measure ℂ)
  let shift (p : ℝ × ℂ) := p.2 + turn p.1 1
  have hshift : Measurable shift := by
    have ht : Continuous (fun θ : ℝ => turn θ 1) := by fun_prop [turn]
    exact measurable_snd.add (ht.measurable.comp measurable_fst)
  have hedgem : MeasurableSet {p : (ℝ × ℂ) × Z | C (p.1.2, p.2) ≠ C (shift p.1, p.2)} :=
    (measurableSet_eq_fun (hC.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (hC.comp ((hshift.comp measurable_fst).prodMk measurable_snd))).compl
  have hedge : ∀ᵐ z ∂L.measure, ∀ᵐ p ∂A, C (p.2, z) ≠ C (shift p, z) := by
    apply (Measure.ae_ae_comm (μ := A) (ν := L.measure) hedgem).mp
    refine ae_of_all _ fun p => hproper p.2 (shift p) ?_
    rw [dist_comm, dist_eq_norm]
    simp only [shift, add_sub_cancel_left, OpenNormalize.turn_norm, norm_one]
  obtain ⟨z, hz₁, hz₂⟩ := (hs.and hedge).exists
  refine ⟨z.2, fun x => C (x, z), hC.comp measurable_prodMk_right, hz₁, fun i => ?_⟩
  have hz := Measure.ae_ae_of_ae_prod hz₂
  filter_upwards [hz] with θ hθ
  filter_upwards [hθ] with x hx hbad
  exact hx (hbad.1.trans hbad.2.symm)

end InvariantLift

/-- Density fill retains the original closed lists; minimality is not required. -/
theorem exactPalette_of_angular {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    {c : ℂ → Label} (hc : AngularPalette F c) :
    ∃ d ∈ Palettes F, AEMeasurable d volume := by
  classical
  choose D hm hsub he hden using fun i =>
    OpenNormalize.exists_density_rep (OpenNormalize.measurableSet_colorClass hc.measurable i)
  have hcon : ∀ᵐ x ∂volume, x ∈ D (c x) := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact (Iff.of_eq (hx (c x))).mpr rfl
  have hlist (i : Label) : D i ⊆ F i := by
    intro x hx
    refine (hden i x hx).mem_closed (hF i) ?_
    filter_upwards [hc.subordinate] with y hy hyD
    have heq : c y = i := hsub i hyD
    change y ∈ F i
    simpa only [heq] using hy
  have hind (i : Label) : UnitIndependent (D i) :=
    OpenNormalize.density_independent (hc.independent i)
      (fun x hx => (hden i x hx).congr (he i))
  obtain ⟨d, hd, hdm, _⟩ := OpenNormalize.extend_density_palette hF hc.measurable
    hsub hlist hcon hden hind
  exact ⟨d, hd, hdm⟩

/-- A Euclidean frame preserves ordinary planar volume. -/
theorem measurePreserving_frameApply (g : Frames) : MeasurePreserving (frameApply g) volume volume := by
  let u : ℂ := g.right
  have hu : u ≠ 0 := by
    intro h
    have hn : ‖u‖ = 1 := Circle.norm_coe g.right
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ u hu).restrictScalars ℝ
      norm_map' := fun x => by
        change ‖u * x‖ = ‖x‖
        rw [norm_mul, show ‖u‖ = 1 from Circle.norm_coe g.right, one_mul] }
  exact (measurePreserving_add_left (volume : Measure ℂ) g.left.toAdd).comp e.measurePreserving

/-- An invariant lift satisfying the coefficient identity yields an exact palette in
its original closed lists, with ordinary Lebesgue measurability. -/
theorem InvariantLift.exists_exactPalette {c : AlgebraicPattern Label}
    (L : InvariantLift (algPatternAction Label) algebraicFrames.subtype c frameHaar)
    (hcoef : Factor.UnitCoefficientIdentity L.frameRep) {F : Label → Set ℂ}
    (hF : ∀ i, IsClosed (F i))
    (hlist : ∀ᵐ z ∂L.measure, ∀ a : AlgPlane, frameApply z.2 (a : ℂ) ∈ F (z.1.label a)) :
    ∃ e ∈ Palettes F, AEMeasurable e volume := by
  obtain ⟨g, d, hd⟩ := L.exists_angularSample hcoef hF hlist
  obtain ⟨e, he, hm⟩ := exactPalette_of_angular
    (fun i => (hF i).preimage ((continuous_const.add (continuous_const.mul continuous_id)) :
      Continuous (frameApply g))) hd
  let e' := e ∘ frameApply g⁻¹
  refine ⟨e', ⟨fun x => ?_, fun x y hxy => he.2 _ _ ?_⟩,
    hm.comp_quasiMeasurePreserving (measurePreserving_frameApply g⁻¹).quasiMeasurePreserving⟩
  · have hx := he.1 (frameApply g⁻¹ x)
    change frameApply g (frameApply g⁻¹ x) ∈ F (e' x) at hx
    simpa only [← frameApply_mul, mul_inv_cancel, frameApply_one] using hx
  · exact (frameApply_dist g⁻¹ x y).trans hxy

/-- Closed transfer with the unit coefficient identity as its only additional input. -/
theorem closedTransfer_of_unitCoefficient
    (hcoef : ∀ (c : AlgebraicPattern Label)
      (L : InvariantLift (algPatternAction Label) algebraicFrames.subtype c frameHaar),
      Factor.UnitCoefficientIdentity L.frameRep) : OpenNormalize.ClosedTransfer := by
  intro F hF h
  obtain ⟨c, hc⟩ := h
  obtain ⟨L, hL⟩ := exists_planarClosedListLift F hF c hc.1 hc.2
  exact L.exists_exactPalette (hcoef _ L) hF hL

end

end HN.Regularize
