import Submission.OrdinaryMacro1
import Submission.BoundedFrame3

/-! # Shared coefficients in an ordinary macroscopic row limit

`Erdos101.Cam2.MacroCoeff.law` constructs an invariant coefficient from the actual
extended arrays. `Law.fiber` disintegrates the product over the compact passive pair.
`Law.gated` is the decoded planar, success-restricted form for a pair-count comparison.
The auxiliary lemmas below are a source-only, local dependency slice of the frame,
ergodicity, product-disintegration, and passive-gate lemmas, to avoid requiring these
unrelated modules in their entirety at proof assembly.
-/
set_option autoImplicit false

namespace Erdos101.Cam2.MacroCoeffGlue.Ergodic
open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {I B C D Ω : Type*}

section Family

variable [MeasurableSpace B] {P : Measure B} {τ : I → B → B}

def ErgodicFamily (P : Measure B) (τ : I → B → B) : Prop :=
  ∀ s : Set B, MeasurableSet s → (∀ i, (τ i) ⁻¹' s =ᵐ[P] s) → P s = 0 ∨ P sᶜ = 0

theorem ergodicFamily_vadd (G : Type*) [VAdd G B] [ErgodicVAdd G B P] :
    ErgodicFamily P (fun g : G ↦ (g +ᵥ ·)) := by
  intro s hs hi
  simpa only [eventuallyConst_set', ae_eq_empty, ae_eq_univ] using
    (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq hs hi)

theorem ErgodicFamily.ae_eq_const [MeasurableSpace D] [MeasurableSpace.CountablySeparated D]
    [Nonempty D] (h : ErgodicFamily P τ) {f : B → D} (hf : Measurable f)
    (hi : ∀ i, f ∘ τ i =ᵐ[P] f) : ∃ d, f =ᵐ[P] const B d := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro u hu
  have hinv (i : I) : (τ i) ⁻¹' (f ⁻¹' u) =ᵐ[P] f ⁻¹' u := by
    filter_upwards [hi i] with b hb
    change (f (τ i b) ∈ u) = (f b ∈ u)
    rw [show f (τ i b) = f b from hb]
  rcases h _ (hf hu) hinv with hz | hz
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp hz)
  · exact Or.inl (mem_ae_iff.mpr hz)

theorem ErgodicFamily.eq_mass_smul [IsProbabilityMeasure P] (h : ErgodicFamily P τ)
    (hP : ∀ i, MeasurePreserving (τ i) P P) {ν : Measure B} [IsFiniteMeasure ν]
    (hν : ∀ i, MeasurePreserving (τ i) ν ν) (hac : ν ≪ P) : ν = ν univ • P := by
  obtain ⟨a, ha⟩ := h.ae_eq_const (Measure.measurable_rnDeriv ν P) fun i ↦
    (hν i).rnDeriv_comp_aeEq (hP i)
  have hscale : ν = a • P := calc
    ν = P.withDensity (ν.rnDeriv P) := (Measure.withDensity_rnDeriv_eq ν P hac).symm
    _ = P.withDensity (const B a) := withDensity_congr_ae ha
    _ = a • P := withDensity_const a
  have hmass : ν univ = a := by simp [hscale]
  rwa [hmass]

end Family

section Joining

variable [MeasurableSpace B] [MeasurableSpace C]
variable {P : Measure B} {τ : I → B → B}

theorem joining_eq_prod (μ : Measure (B × C)) [IsProbabilityMeasure μ]
    (hfst : μ.fst = P) (h : ErgodicFamily P τ) (hm : ∀ i, Measurable (τ i))
    (hi : ∀ i, μ.map (Prod.map (τ i) id) = μ) : μ = P.prod μ.snd := by
  subst P
  have hμ (i : I) : MeasurePreserving (Prod.map (τ i) id) μ μ :=
    ⟨(hm i).prodMap measurable_id, hi i⟩
  have hP (i : I) : MeasurePreserving (τ i) μ.fst μ.fst :=
    (measurable_fst.measurePreserving μ).of_semiconj (hμ i) (fun _ ↦ rfl) (hm i)
  refine (Measure.prod_eq ?_).symm
  intro s t hs ht
  -- Slice on a coefficient event. Its first marginal is dominated by the base.
  let ρ := μ.restrict (Prod.snd ⁻¹' t)
  have hle : ρ.fst ≤ μ.fst := Measure.fst_mono Measure.restrict_le_self
  have hρ (i : I) : MeasurePreserving (Prod.map (τ i) id) ρ ρ :=
    (hμ i).restrict_preimage (measurable_snd ht)
  have hinv (i : I) : MeasurePreserving (τ i) ρ.fst ρ.fst :=
    (measurable_fst.measurePreserving ρ).of_semiconj (hρ i) (fun _ ↦ rfl) (hm i)
  have hscale := h.eq_mass_smul hP hinv hle.absolutelyContinuous
  have hmass : ρ.fst univ = μ.snd t := by
    rw [Measure.fst_univ, Measure.snd_apply ht, Measure.restrict_apply_univ]
  calc
    μ (s ×ˢ t) = ρ.fst s := by
      rw [Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs)]
      rfl
    _ = ρ.fst univ * μ.fst s := congrArg (fun m : Measure B ↦ m s) hscale
    _ = μ.fst s * μ.snd t := by rw [hmass, mul_comm]

theorem map_pair_eq_prod [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {σ : I → Ω → Ω} (hσ : ∀ i, MeasurePreserving (σ i) ρ ρ)
    {π : Ω → B} (hπ : MeasurePreserving π ρ P) {c : Ω → C} (hc : Measurable c)
    (h : ErgodicFamily P τ) (hm : ∀ i, Measurable (τ i))
    (hbase : ∀ i, π ∘ σ i =ᵐ[ρ] τ i ∘ π) (hfixed : ∀ i, c ∘ σ i =ᵐ[ρ] c) :
    ρ.map (fun x ↦ (π x, c x)) = P.prod (ρ.map c) := by
  let F (x : Ω) := (π x, c x)
  have hF : Measurable F := hπ.measurable.prodMk hc
  have : IsProbabilityMeasure (ρ.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hI (i : I) : (ρ.map F).map (Prod.map (τ i) id) = ρ.map F := calc
    _ = ρ.map (Prod.map (τ i) id ∘ F) := Measure.map_map ((hm i).prodMap measurable_id) hF
    _ = ρ.map (F ∘ σ i) := by
      apply Measure.map_congr
      filter_upwards [hbase i, hfixed i] with x hx hy
      exact Prod.ext hx.symm hy.symm
    _ = ρ.map F := by rw [← Measure.map_map hF (hσ i).measurable, (hσ i).map_eq]
  have hfst : (ρ.map F).fst = P := (Measure.fst_map_prodMk hc).trans hπ.map_eq
  exact (joining_eq_prod _ hfst h hm hI).trans
    (congrArg P.prod (Measure.snd_map_prodMk hπ.measurable))

end Joining

end Erdos101.Cam2.MacroCoeffGlue.Ergodic

namespace Erdos101.Cam2.MacroCoeffGlue
open MeasureTheory Filter Set
open Erdos101.Ordinary29 BoundedFrame3

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {L : Layout Ω} {P : Measure Ω} {μ : Measure Z} {k : ℕ}

def frameCoeff (F : Frame L P k) (π : Z → Ω) (w : Z → ℕ → ℝ) (z : Z) : Fin k → ℝ :=
  F.read (π z, w z)

theorem measurable_frameCoeff (F : Frame L P k) {π : Z → Ω} (hπ : Measurable π)
    {w : Z → ℕ → ℝ} (hw : Measurable w) : Measurable (frameCoeff F π w) :=
  F.read_meas.comp (hπ.prodMk hw)

theorem measurable_frameCoeff_affine (F : Frame L P k) {π : Z → Ω} (hπ : Measurable π)
    {X : Z → ℝ} (hX : Measurable X) {u v : Z → ℕ → ℝ}
    (hu : ∀ i, Measurable (u · i)) (hv : ∀ i, Measurable (v · i)) :
    Measurable (frameCoeff F π fun z i => X z * u z i + v z i) :=
  measurable_frameCoeff F hπ <| measurable_pi_lambda _ fun i => (hX.mul (hu i)).add (hv i)

theorem ae_all_frame_reads (F : Frame L P k) {π : Z → Ω} (hπ : MeasurePreserving π μ P) :
    ∀ᵐ z ∂μ, ∀ (v : ℕ → ℝ) (B : ℝ), 0 ≤ B → Admissible L (π z) v B →
      FitsAt L (π z) (F.rows (π z)) v (F.read (π z, v)) ∧
      (∀ j, |F.read (π z, v) j| ≤ 2 * B) ∧
      ∀ c, FitsAt L (π z) (F.rows (π z)) v c → c = F.read (π z, v) := by
  filter_upwards [hπ.quasiMeasurePreserving.ae F.good] with z hz
  intro v B hB hv
  obtain ⟨hf, hb⟩ := hz.solve v B hB hv
  exact ⟨hf, hb, fun _ hc => hz.unique v hc hf⟩

theorem ae_frameCoeff (F : Frame L P k) {π : Z → Ω} (hπ : MeasurePreserving π μ P)
    {w : Z → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ z ∂μ, Admissible L (π z) (w z) B) :
    ∀ᵐ z ∂μ, FitsAt L (π z) (F.rows (π z)) (w z) (frameCoeff F π w z) ∧
      (∀ j, |frameCoeff F π w z j| ≤ 2 * B) ∧
      ∀ c, FitsAt L (π z) (F.rows (π z)) (w z) c → c = frameCoeff F π w z := by
  filter_upwards [ae_all_frame_reads F hπ, h] with z hz hw
  exact hz (w z) B hB hw

theorem fitsAt_of_forward {x y : Ω} {g g' : ℕ → Fin k → ℝ} {w w' : ℕ → ℝ}
    {c : Fin k → ℝ} (p : ℕ → ℕ)
    (hp : ∀ i ∈ L.line x, p i ∈ L.line y ∧ g' (p i) = g i ∧ w' (p i) = w i)
    (hf : FitsAt L y g' w' c) : FitsAt L x g w c := by
  intro i hi
  obtain ⟨hl, hg, hw⟩ := hp i hi
  rw [← hw, ← hg]
  exact hf _ hl

theorem frameCoeff_comp_ae_eq (F : Frame L P k) {π : Z → Ω} (hπ : MeasurePreserving π μ P)
    {w : Z → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ z ∂μ, Admissible L (π z) (w z) B)
    {T : Z → Z} (hT : MeasurePreserving T μ μ) (p : Z → ℕ → ℕ)
    (hmove : ∀ᵐ z ∂μ, ∀ i ∈ L.line (π z), p z i ∈ L.line (π (T z)) ∧
      F.rows (π (T z)) (p z i) = F.rows (π z) i ∧ w (T z) (p z i) = w z i) :
    frameCoeff F π w ∘ T =ᵐ[μ] frameCoeff F π w := by
  have hh := ae_frameCoeff F hπ hB h
  filter_upwards [hh, hT.quasiMeasurePreserving.ae hh, hmove] with z hx hy hm
  exact hx.2.2 _ (fitsAt_of_forward (p z) hm hy.1)

end Erdos101.Cam2.MacroCoeffGlue

namespace Erdos101.Cam2.MacroCoeffGlue
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {Z X S B : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace S] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  {π : Z → X} {y : Z → S} {ξ : Z → B} {μ : Measure Z} {P : Measure X}

private theorem joint_eq_compProd_const_prod [IsFiniteMeasure μ] [IsFiniteMeasure P]
    (hπ : Measurable π) (hy : Measurable y) (hξ : Measurable ξ)
    (hjoint : μ.map (fun z ↦ (π z, y z, ξ z)) = P.prod (μ.map fun z ↦ (y z, ξ z))) :
    μ.map (fun z ↦ (y z, π z, ξ z)) =
      μ.map y ⊗ₘ (Kernel.const S P ×ₖ condDistrib ξ y μ) := by
  apply Measure.ext_prod₃
  intro A C D hA hC hD
  have hswap : (μ.map fun z ↦ (y z, π z, ξ z)) (A ×ˢ C ×ˢ D) =
      (μ.map fun z ↦ (π z, y z, ξ z)) (C ×ˢ A ×ˢ D) := by
    rw [Measure.map_apply (hy.prodMk (hπ.prodMk hξ)) (hA.prod (hC.prod hD)),
      Measure.map_apply (hπ.prodMk (hy.prodMk hξ)) (hC.prod (hA.prod hD))]
    simp only [mk_preimage_prod, inter_left_comm]
  rw [hswap, hjoint, Measure.prod_prod, Measure.compProd_apply_prod hA (hC.prod hD)]
  simp_rw [Kernel.prod_apply_prod, Kernel.const_apply]
  rw [lintegral_const_mul _ (Kernel.measurable_coe _ hD), ← Measure.compProd_apply_prod hA hD,
    compProd_map_condDistrib hξ.aemeasurable]

variable [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace.CountablyGenerated X]
  [IsProbabilityMeasure μ]

theorem ae_condProduct (hπ : Measurable π) (hy : Measurable y) (hξ : Measurable ξ)
    (hjoint : μ.map (fun z ↦ (π z, y z, ξ z)) = P.prod (μ.map fun z ↦ (y z, ξ z))) :
    ∀ᵐ s ∂μ.map y,
      (condDistrib id y μ s).map (fun z ↦ (π z, ξ z)) = P.prod (condDistrib ξ y μ s) ∧
      (condDistrib id y μ s).map ξ = condDistrib ξ y μ s ∧
      (condDistrib id y μ s).map π = P := by
  -- The first marginal of the hypothesis makes `P` a probability, without an extra input.
  have : IsProbabilityMeasure (μ.map fun z ↦ (y z, ξ z)) :=
    Measure.isProbabilityMeasure_map (hy.prodMk hξ).aemeasurable
  have hbase : μ.map π = P := by
    simpa only [Measure.fst_map_prodMk (hy.prodMk hξ), Measure.fst_prod] using
      congrArg Measure.fst hjoint
  have : IsProbabilityMeasure P := hbase ▸ Measure.isProbabilityMeasure_map hπ.aemeasurable
  -- Uniqueness compares kernels, hence gives an equality of measures (not a.e. per test set).
  have hk : (condDistrib id y μ).map (fun z ↦ (π z, ξ z)) =ᵐ[μ.map y]
      Kernel.const S P ×ₖ condDistrib ξ y μ := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [Measure.compProd_map (hπ.prodMk hξ), compProd_map_condDistrib aemeasurable_id,
      Measure.map_map (measurable_id.prodMap (hπ.prodMk hξ)) (hy.prodMk measurable_id)]
    exact joint_eq_compProd_const_prod hπ hy hξ hjoint
  filter_upwards [hk] with s hs
  have hpair : (condDistrib id y μ s).map (fun z ↦ (π z, ξ z)) = P.prod (condDistrib ξ y μ s) := by
    simpa only [Kernel.map_apply _ (hπ.prodMk hξ), Kernel.prod_apply, Kernel.const_apply] using hs
  refine ⟨hpair, ?_, ?_⟩
  · simpa only [Measure.snd_map_prodMk hπ, Measure.snd_prod] using congrArg Measure.snd hpair
  · simpa only [Measure.fst_map_prodMk hξ, Measure.fst_prod] using congrArg Measure.fst hpair

end Erdos101.Cam2.MacroCoeffGlue

namespace Erdos101.Cam2.MacroCoeffGlue
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {Z X Y C D : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace C] [MeasurableSpace D] {μ : Measure Z} {P : Measure X}
  {π : Z → X} {d p : Z → Y} {c : Z → C} {T : Set Y}

private theorem restrict_prod_snd {Q : Measure Y} [SFinite Q] (hT : MeasurableSet T) :
    (P.prod Q).restrict (Prod.snd ⁻¹' T) = P.prod (Q.restrict T) := by
  ext U hU
  rw [Measure.restrict_apply hU, Measure.prod_apply (hU.inter (measurable_snd hT)),
    Measure.prod_apply hU]
  apply lintegral_congr
  intro x
  rw [Measure.restrict_apply (measurable_prodMk_left hU)]
  rfl

theorem restrict_joint_prod [SFinite (μ.map d)] (hπ : AEMeasurable π μ) (hd : AEMeasurable d μ)
    (hj : μ.map (fun z ↦ (π z, d z)) = P.prod (μ.map d)) (hT : MeasurableSet T) :
    (μ.restrict (d ⁻¹' T)).map (fun z ↦ (π z, d z)) = P.prod ((μ.restrict (d ⁻¹' T)).map d) := by
  calc
    _ = (μ.map (fun z ↦ (π z, d z))).restrict (Prod.snd ⁻¹' T) :=
      (Measure.restrict_map_of_aemeasurable (hπ.prodMk hd) (measurable_snd hT)).symm
    _ = _ := by rw [hj, restrict_prod_snd hT, Measure.restrict_map_of_aemeasurable hd hT]

private theorem map_prod_right {Q : Measure Y} [SFinite Q] {e : Y → D} (he : Measurable e) :
    (P.prod Q).map (Prod.map id e) = P.prod (Q.map e) := by
  ext U hU
  rw [Measure.map_apply (measurable_id.prodMap he) hU,
    Measure.prod_apply ((measurable_id.prodMap he) hU), Measure.prod_apply hU]
  apply lintegral_congr
  intro x
  exact (Measure.map_apply he (measurable_prodMk_left hU)).symm

theorem encode_joint_prod [SFinite (μ.map d)] (hπ : AEMeasurable π μ) (hd : AEMeasurable d μ)
    (hj : μ.map (fun z ↦ (π z, d z)) = P.prod (μ.map d)) {e : Y → D} (he : Measurable e) :
    μ.map (fun z ↦ (π z, e (d z))) = P.prod (μ.map (e ∘ d)) := by
  calc
    _ = (μ.map (fun z ↦ (π z, d z))).map (Prod.map id e) :=
      ((measurable_id.prodMap he).aemeasurable.map_map_of_aemeasurable (hπ.prodMk hd)).symm
    _ = _ := by rw [hj, map_prod_right he, he.aemeasurable.map_map_of_aemeasurable hd]

variable {H S : Type*} [MeasurableSpace H] [MeasurableSpace S]
  {p₂ : Z → H × S} {τ : Measure H} {s : Measure S} {E : Set H}

private theorem restrict_prod_fst [SFinite s] (hE : MeasurableSet E) :
    (τ.prod s).restrict (Prod.fst ⁻¹' E) = (τ.restrict E).prod s := by
  rw [← withDensity_indicator_one hE, prod_withDensity_left (measurable_one.indicator hE),
    ← withDensity_indicator_one (measurable_fst hE)]
  rfl

theorem restrict_spectator_marginal [SFinite s] (hp : AEMeasurable p₂ μ)
    (h : μ.map p₂ = τ.prod s) (hE : MeasurableSet E) :
    (μ.restrict ((fun z ↦ (p₂ z).1) ⁻¹' E)).map p₂ = (τ.restrict E).prod s :=
  (Measure.restrict_map_of_aemeasurable hp (measurable_fst hE)).symm.trans
    (by rw [h, restrict_prod_fst hE])

theorem encode_site_marginal [SFinite s] (hp : AEMeasurable p₂ μ) (h : μ.map p₂ = τ.prod s)
    {e : S → D} (he : Measurable e) : μ.map (fun z ↦ ((p₂ z).1, e (p₂ z).2)) = τ.prod (s.map e) :=
  ((measurable_id.prodMap he).aemeasurable.map_map_of_aemeasurable hp).symm.trans
    (by rw [h, map_prod_right he])

variable {θ : Measure Y} [IsFiniteMeasure μ] [StandardBorelSpace C] [Nonempty C]

theorem coeff_disintegration (hc : AEMeasurable c μ) (h : μ.map p = θ) :
    μ.map (fun z ↦ (p z, c z)) = θ ⊗ₘ condDistrib c p μ := by
  rw [← h, compProd_map_condDistrib hc]

end Erdos101.Cam2.MacroCoeffGlue

open Erdos101.Cam2.MacroCoeffGlue
open Erdos101.Cam2 MeasureTheory Filter Set TopologicalSpace E101MacroReroot1
open E101OrdinaryMacro1
open E101RosterSelect1 (Mark read continuous_read read_bounded)
open Erdos101.Ordinary29 (OrdinaryModel)
open ProbabilityTheory
open scoped ProbabilityTheory
namespace Erdos101.Cam2.MacroCoeff

variable {Ω H : Type*} [MeasurableSpace Ω] [AddAction Plane Ω]
  [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω] {P : ProbabilityMeasure Ω}
  (O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω))
  [MeasurableSpace H] [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H]
  {D : ℝ} {W : Window} {S : ℕ → Source Ω H (Mark ℕ D)} {R : ℕ → ℝ} {φ : ℕ → ℕ}
  {μ : ProbabilityMeasure (State W Ω H (Mark ℕ D))} (h : E101OrdinaryMacro1.IsRowLimit O W S R φ μ)
  {k : ℕ} (F : BoundedFrame3.Frame O.layout (P : Measure Ω) k)

local notation "Z" => State W Ω H (Mark ℕ D)

def rowCoeff (z : Z) : Fin k → ℝ :=
  frameCoeff F (Prod.fst : Z → Ω)
    (fun y i => (W.decode y.2.2.1).1 * (read y.2.2.2 i).1 + (read y.2.2.2 i).2) z

def Fits (z : Z) (c : Fin k → ℝ) : Prop :=
  (∀ i ∈ O.layout.line z.1,
    (W.decode z.2.2.1).1 * (read z.2.2.2 i).1 + (read z.2.2.2 i).2 =
      ∑ j, F.rows z.1 i j * c j) ∧ ∀ j, |c j| ≤ 2 * ((W.radius : ℝ)*D + D)

abbrev Covariant := ∀ g : Plane, ∀ᵐ x ∂(P : Measure Ω), ∀ i ∈ O.layout.line x,
    F.rows (g +ᵥ x) (O.lineMove.perm g x i) = F.rows x i

structure Law (μ : ProbabilityMeasure Z) : Prop where
  measurable : Measurable (rowCoeff O F : Z → Fin k → ℝ)
  fit : ∀ᵐ z ∂(μ : Measure Z), Fits O F z (rowCoeff O F z)
  inv : ∀ g : Plane, (rowCoeff O F : Z → Fin k → ℝ) ∘ move W (skew O D) g =ᵐ[(μ : Measure Z)] rowCoeff O F
  joint : (μ : Measure Z).map (fun z => (z.1, passive W z, rowCoeff O F z)) =
    (P : Measure Ω).prod ((μ : Measure Z).map fun z => (passive W z, rowCoeff O F z))

include h in

theorem law [ErgodicVAdd Plane Ω (P : Measure Ω)] (hc : Covariant O F) : Law O F μ := by
  let w (z : Z) (i : ℕ) := (W.decode z.2.2.1).1 * (read z.2.2.2 i).1 + (read z.2.2.2 i).2
  have hπ : MeasurePreserving (Prod.fst : Z → Ω) (μ : Measure Z) (P : Measure Ω) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure h.base⟩
  have hx : Measurable (fun z : Z => (W.decode z.2.2.1).1) :=
    (W.continuous_decode.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).fst
  have hv i : Measurable (fun z : Z => read z.2.2.2 i) :=
    (continuous_read i).measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  let ξ := rowCoeff O F (W := W) (H := H) (D := D)
  have mξ : Measurable ξ := measurable_frameCoeff_affine F hπ.measurable hx
    (fun i => (hv i).fst) (fun i => (hv i).snd)
  have hD : 0 ≤ D := by
    obtain ⟨z, _⟩ := h.rows.exists
    exact (abs_nonneg _).trans (read_bounded z.2.2.2 0).1
  let B := (W.radius : ℝ)*D + D
  have hB : 0 ≤ B := add_nonneg (mul_nonneg W.radius.2 hD) hD
  have hadm : ∀ᵐ z ∂(μ : Measure Z), BoundedFrame3.Admissible O.layout z.1 (w z) B := by
    filter_upwards [h.rows] with z hz
    refine ⟨fun i _ => ?_, hz⟩
    obtain ⟨hu,hv'⟩ := read_bounded z.2.2.2 i
    have ht : |(W.decode z.2.2.1).1| ≤ W.radius := abs_le.mpr z.2.2.1.1.property
    exact (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul ht hu (abs_nonneg _) W.radius.2) hv')
  have hfit := ae_frameCoeff F hπ hB hadm
  have hinv (g : Plane) : ξ ∘ move W (E101OrdinaryMacro1.skew O D) g =ᵐ[(μ : Measure Z)] ξ := by
    apply frameCoeff_comp_ae_eq F hπ hB hadm (h.stationary g) (fun z i => O.lineMove.perm g z.1 i)
    filter_upwards [hπ.quasiMeasurePreserving.ae (hc g)] with z hg
    intro i hi
    refine ⟨(O.lineMove.live ..).2 hi, hg i hi, ?_⟩
    simp only [w, move, E101OrdinaryMacro1.skew, E101RosterSelect1.read, E101OrdinaryMacro1.reindex_forward]
  refine ⟨mξ, hfit.mono (fun _ hz => ⟨hz.1, hz.2.1⟩), hinv, ?_⟩
  exact Ergodic.map_pair_eq_prod (μ : Measure Z) h.stationary hπ
    ((measurable_passive W).prodMk mξ) (Ergodic.ergodicFamily_vadd Plane)
    (fun g => (O.preserving g).measurable) (fun _ => .rfl)
    (fun g => (hinv g).mono fun _ hz => Prod.ext rfl hz)

private theorem sb_compact (H : Type*) [MeasurableSpace H] [TopologicalSpace H]
    [MetrizableSpace H] [CompactSpace H] [BorelSpace H] : StandardBorelSpace H := by
  let : MetricSpace H := metrizableSpaceMetric H
  infer_instance

attribute [local instance] sb_compact

omit [AddAction Plane Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
  [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H] in

theorem state_nonempty (μ : ProbabilityMeasure Z) : Nonempty Z := by
  obtain ⟨z, _⟩ := (ae_of_all (μ := (μ : Measure Z)) (fun _ => True.intro)).exists
  exact ⟨z⟩

theorem Law.fiber (l : Law O F μ) :
    letI := state_nonempty μ
    let p := (passive W : Z → H × W.Site)
    let c := (rowCoeff O F : Z → Fin k → ℝ)
    let m := (μ : Measure Z)
    ∀ᵐ s ∂m.map p,
      let fiber := condDistrib id p m s
      let qs := condDistrib c p m s
      (∀ᵐ z ∂fiber, Fits O F z (c z)) ∧
      fiber.map (fun z => (z.1, c z)) = (P : Measure Ω).prod qs ∧ fiber.map c = qs ∧ fiber.map Prod.fst = P := by
  dsimp only
  have := state_nonempty μ
  have hh := ae_condProduct measurable_fst (measurable_passive W) l.measurable l.joint
  have ha : ∀ᵐ s ∂(μ : Measure Z).map (passive W),
      ∀ᵐ z ∂condDistrib id (passive W) (μ : Measure Z) s, Fits O F z (rowCoeff O F z) := by
    apply Measure.ae_ae_of_ae_comp
    rw [condDistrib_comp_map (measurable_passive W).aemeasurable aemeasurable_id, Measure.map_id]
    exact l.fit
  filter_upwards [ha, hh] with s h₁ h₂ using ⟨h₁,h₂⟩

end Erdos101.Cam2.MacroCoeff

open Erdos101.Cam2 MeasureTheory Filter Set TopologicalSpace E101MacroReroot1
open E101OrdinaryMacro1
open E101RosterSelect1 (Mark read continuous_read read_bounded)
open Erdos101.Ordinary29 (OrdinaryModel)
open ProbabilityTheory
open scoped ProbabilityTheory
namespace Erdos101.Cam2.MacroCoeff

variable {Ω H : Type*} [MeasurableSpace Ω] [AddAction Plane Ω]
  [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω] {P : ProbabilityMeasure Ω}
  (O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω))
  [MeasurableSpace H] [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H]
  {D : ℝ} {W : Window} {S : ℕ → Source Ω H (Mark ℕ D)} {R : ℕ → ℝ} {φ : ℕ → ℕ}
  {μ : ProbabilityMeasure (State W Ω H (Mark ℕ D))} (h : E101OrdinaryMacro1.IsRowLimit O W S R φ μ)
  {k : ℕ} (F : BoundedFrame3.Frame O.layout (P : Measure Ω) k)

local notation "Z" => State W Ω H (Mark ℕ D)

def planar (W : Window) (z : State W Ω H (Mark ℕ D)) : H × Plane := (z.2.1, W.decode z.2.2.1)

omit [AddAction Plane Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
  [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H] in
@[fun_prop] theorem measurable_planar : Measurable (planar W : Z → H × Plane) :=
  (measurable_id.prodMap W.continuous_decode.measurable).comp (measurable_passive W)

omit [AddAction Plane Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
  [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H] in

noncomputable abbrev success (μ : ProbabilityMeasure Z) (T : Set H) := (μ : Measure Z).restrict {z | z.2.1 ∈ T}

noncomputable abbrev successSites (μ : ProbabilityMeasure Z) (T : Set H) :=
  (((μ : Measure Z).map fun z => z.2.1).restrict T).prod (W.siteLaw : Measure Plane)

structure GatedLaw (μ : ProbabilityMeasure Z) (T : Set H) : Prop where
  fit : ∀ᵐ z ∂success μ T, Fits O F z (rowCoeff O F z)
  passive : (success μ T).map (planar W) = successSites μ T
  joint : (success μ T).map (fun z => (z.1, planar W z, rowCoeff O F z)) =
    (P : Measure Ω).prod ((success μ T).map fun z => (planar W z, rowCoeff O F z))
  dis : (success μ T).map (fun z => (planar W z, rowCoeff O F z)) =
    successSites μ T ⊗ₘ condDistrib (rowCoeff O F) (planar W) (success μ T)
  moments : ∀ᵐ s ∂successSites μ T,
    ∀ j : Fin k, MemLp (fun v : Fin k → ℝ => v j) 2 (condDistrib (rowCoeff O F) (planar W) (success μ T) s)

include h in

theorem Law.gated (l : Law O F μ) (T : Set H) (hT : MeasurableSet T) : GatedLaw O F μ T := by
  let m := (μ : Measure Z)
  let τ : Measure H := m.map fun z ↦ z.2.1
  let p := (planar W : Z → H × Plane)
  let c := (rowCoeff O F : Z → Fin k → ℝ)
  let ν := success μ T
  have hp : AEMeasurable p m := measurable_planar.aemeasurable
  have hy : AEMeasurable (E101MacroReroot1.passive W : Z → H × W.Site) m := (measurable_passive W).aemeasurable
  have hm : m.map (E101MacroReroot1.passive W) = τ.prod (W.compactSiteLaw : Measure W.Site) :=
    congrArg ProbabilityMeasure.toMeasure h.passiveLaw
  have hdecode := W.continuous_decode.measurable
  have hpd : m.map p = τ.prod (W.siteLaw : Measure Plane) :=
    (encode_site_marginal hy hm hdecode).trans
      (congrArg τ.prod (congrArg ProbabilityMeasure.toMeasure W.decode_compactSiteLaw))
  let enc (d : (H × W.Site) × (Fin k → ℝ)) := ((d.1.1, W.decode d.1.2), d.2)
  have he : Measurable enc := ((measurable_id.prodMap hdecode).comp measurable_fst).prodMk measurable_snd
  have hJ : m.map (fun z ↦ (z.1, p z, c z)) = (P : Measure Ω).prod (m.map fun z ↦ (p z, c z)) :=
    encode_joint_prod measurable_fst.aemeasurable (hy.prodMk l.measurable.aemeasurable) l.joint he
  have hs : ν.map p = successSites μ T := restrict_spectator_marginal hp hpd hT
  have hf : ∀ᵐ z ∂ν, Fits O F z (c z) := ae_restrict_of_ae l.fit
  refine ⟨hf, hs, restrict_joint_prod measurable_fst.aemeasurable (hp.prodMk l.measurable.aemeasurable) hJ
    (measurable_fst (measurable_fst hT)), coeff_disintegration l.measurable.aemeasurable.restrict hs, ?_⟩
  let C := 2 * ((W.radius : ℝ)*D+D)
  have hb : ∀ᵐ s ∂ν.map p, ∀ᵐ v ∂condDistrib c p ν s, ∀ j, |v j| ≤ C := by
    apply Measure.ae_ae_of_ae_comp
    rw [condDistrib_comp_map hp.restrict l.measurable.aemeasurable.restrict]
    have hset : MeasurableSet {v : Fin k → ℝ | ∀ j : Fin k, |v j| ≤ C} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j).abs measurable_const
    exact (ae_map_iff l.measurable.aemeasurable.restrict hset).2 (hf.mono (fun _ hz => hz.2))
  rw [← hs]
  filter_upwards [hb] with s hs j
  exact MemLp.of_bound (measurable_pi_apply j).aestronglyMeasurable C (hs.mono fun _ hz => hz j)

end Erdos101.Cam2.MacroCoeff
