import Submission.PhysicalInput26
import Submission.PhysicalStage26
import Submission.TrueIDComparison29

/-! The physical join on the unchanged row-limit scene. The raw input is the
unnormalized all-name count, *not* a conditional pair comparison. Both the
frozen unaries and the coefficient disintegration are read on the same scene. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal ProbabilityTheory
namespace Erdos101.ScreenPhysical26
open FW16 FW16.LaneCov ScreenEnd26 PhysicalStage26 TrueIDComparison29
open PairAperture.Ordinary (Lane unitCount names_borel)
open PhysicalInput26 (Raw law gated counted)

set_option maxRecDepth 12000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

abbrev Scene (Ω X : Type*) (k : ℕ) (lo hi : Fin 4 → ℝ) (D : ℝ) (cap : ℝ≥0) :=
  ObsPort29.Root29 Ω (H k lo hi D cap) X (Box D)

variable {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction E Ω] [MeasurableSpace X]
  {P₀ : ProbabilityMeasure Ω} {O : Ordinary29.OrdinaryModel (AddMonoidHom.id E) P₀.toMeasure}
  {k : ℕ} {lo hi : Fin 4 → ℝ} {D M : ℝ} {cap : ℝ≥0}
  (L : ∀ j, Lane O j (tagSlope (lo:=lo) (hi:=hi) (k:=k) j))

/-- The base-only selector in StablePair20: ordered names hitting the closed unit cell. -/
abbrev hit (i j : Fin 4) (q : ℕ × ℕ) : Set Ω := {x | q ∈ PairAperture.hits
  ((L i).names x (fun _ => ())) ((L j).names x (fun _ => ())) (tagSlope i) (tagSlope j) 0}

theorem hit_meas (i j : Fin 4) (q : ℕ × ℕ) : MeasurableSet (hit L i j q) :=
  PairAperture.measurableSet_hit (names_borel (L i) (fun _ => measurable_const))
    (names_borel (L j) (fun _ => measurable_const)) (tagSlope i).continuous.measurable
    (tagSlope j).continuous.measurable q

theorem mean_ids (i j : Fin 4) : (∫⁻ x, unitCount (L i) (L j) x ∂P₀.toMeasure) =
    ∑' q, P₀.toMeasure (hit L i j q) := by
  change (∫⁻ x, ∑' q : ℕ × ℕ, (hit L i j q).indicator (1 : Ω → ℝ≥0∞) x ∂P₀.toMeasure) = _
  rw [lintegral_tsum (fun q => (measurable_one.indicator (hit_meas L i j q)).aemeasurable)]
  exact tsum_congr fun q => lintegral_indicator_one (hit_meas L i j q)

variable (y : X → E) (ρ : ProbabilityMeasure (Scene Ω X k lo hi D cap))

/-- Definitional identification of f975's ordered-ID sum with the one in f673:
no reindexing by distinct positions or labels, even when two crossings coincide. -/
theorem counted_ids (i j : Fin 4) : ObsPort29.actual (E:=hit L i j) (L i).lab (L j).lab ρ.toMeasure okSet (y:=y) =
    counted L y ρ i j := rfl

variable (g : Ω → ℕ → Vec k) (ξ : Scene Ω X k lo hi D cap → Vec k)

/-- f993's live scalar fit on the uncounted row-limit law. -/
abbrev Fits := ∀ᵐ z ∂gated ρ okSet, ∀ i ∈ O.layout.line z.1,
  (y z.2.2.1).1 * (z.2.2.2 i).1.val + (z.2.2.2 i).2.val = ∑ n, g z.1 i n * ξ z n

theorem fits_ids (hr : ∀ j x i, i ∈ O.layout.line x → O.layout.slot x i = j → tagRow j ((L j).lab x i) = g x i)
    (hf : Fits (O:=O) y ρ g ξ) (i j : Fin 4) : FitsOnIDs (E:=hit L i j) (L i).lab (L j).lab
      ρ.toMeasure okSet (y:=y) (ξ:=ξ) (fun b => b.1.val) (fun b => b.2.val) (tagRow i) (tagRow j) := by
  intro q
  filter_upwards [hf] with z hz hq
  have hi := hq.1
  have hj := hq.2.1
  exact ⟨by rw [hr i _ q.1 hi.1 hi.2]; exact hz q.1 hi.1, by rw [hr j _ q.2 hj.1 hj.2]; exact hz q.2 hj.1⟩

/-- The law fixed BEFORE choosing lanes, on the uncounted success scene only. -/
abbrev coeff := coeffKernel ρ.toMeasure okSet y ξ

variable [Nonempty (Box D)] [∀ j, Nonempty (Tag (Fin k) lo hi j)]
  (s : ProbabilityMeasure E) {dom : Set E} (β : ∀ j, FiniteMeasure (Tag (Fin k) lo hi j))
  (r : Raw L y s.toMeasure dom ρ β (FrozenIdent.scoreNorm (u lo hi k D) (v lo hi k D))
    (FrozenIdent.scoreDot (u lo hi k D) (v lo hi k D) (U lo hi k D) (V lo hi k D)))

include r in
theorem tests : ∀ᵐ h ∂(law ρ).toMeasure, h.1 = true → TestsAt β h := r.tests

variable (hy : Measurable y) (hξ : Measurable ξ)
  (hr : ∀ j x i, i ∈ O.layout.line x → O.layout.slot x i = j → tagRow j ((L j).lab x i) = g x i)
  (hf : Fits (O:=O) y ρ g ξ)
  (hj : ρ.toMeasure.map (fun z => (z.1,ObsPort29.state y ξ z)) = P₀.toMeasure.prod (ρ.toMeasure.map (ObsPort29.state y ξ)))
  (hd : dom = webDiamond M) (hfin : volume dom ≠ ∞) (scale : volume dom • s.toMeasure = volume.restrict dom)
  (hM : 0 ≤ M) (hband : ∀ j, -M ≤ lo j ∧ hi j ≤ M) (gap : ∀ i j, i < j → hi i < lo j)
  [∀ j, NeZero (β j).toMeasure]

include r hy hξ hr hf hj hd hfin scale in
/-- From the base joint, the live fits and one *raw* counted-law identity,
obtain a fixed-spectator tagged score comparison with the canonical native kernels. -/
theorem opposite (i j : Fin 2)
    (hmean : (∫⁻ x, unitCount (L (i.castAdd 2)) (L (j.natAdd 2)) x ∂P₀.toMeasure) ≠ ∞) :
    ∀ᵐ h ∂successBase (law ρ), ∀ᵐ z ∂s.toMeasure,
      pairAt (lanes hM hband gap β) (coeff y ρ ξ) (i.castAdd 2) (j.natAdd 2) (h,z) := by
  let a := i.castAdd 2
  let b := j.natAdd 2
  have sep : ∀ (x : Tag (Fin k) lo hi a) (y : Tag (Fin k) lo hi b), tagSlope a x ≠ tagSlope b y :=
    (lanes hM hband gap β).sep i j
  have hJ := finite_jac β hband a b
  have : IsFiniteMeasure (volume.restrict dom) := isFiniteMeasure_restrict.mpr hfin
  have hp : volume dom ≠ 0 := by rw [hd]; exact FrozenPair.diamond_pos M
  have ac : s.toMeasure ≪ volume.restrict dom := by rw [← scale]; exact Measure.absolutelyContinuous_smul hp
  have hsum := (mean_ids L a b) ▸ hmean
  have hcloud := r.pairs a b sep hmean
  have sh := shared_of_trueIDs (hit_meas L a b) (L a).lab (L b).lab (L a).meas (L b).meas
    ρ.toMeasure okSet hy hξ (fun (w : Box D) => w.1.val) (fun w => w.2.val) (by fun_prop) (by fun_prop)
    (tagRow a) (tagRow b) (by unfold tagRow; fun_prop) (by unfold tagRow; fun_prop)
    P₀.toMeasure measurableSet_okSet hsum hj (successBase (law ρ)) s.toMeasure r.passive.map_eq
    (fits_ids L y ρ g ξ hr hf a b) (fun _ => (β a).toMeasure) (fun _ => (β b).toMeasure)
    (tagSlope a).continuous.measurable (tagSlope b).continuous.measurable
    (fun h => readK h a) (fun h => readK h b) scale ac (cloud (law ρ) dom a b sep) hcloud
    (macro_at (law ρ) β hd hband r.tests a b sep)
  exact sh.mono fun _ h => h.mono fun _ hh => hh.2

variable {B : ℝ} (hb : ∀ᵐ z ∂gated ρ okSet, ∀ n, |ξ z n| ≤ B)
  (means : ∀ i j : Fin 2, (∫⁻ x, unitCount (L (i.castAdd 2)) (L (j.natAdd 2)) x ∂P₀.toMeasure) ≠ ∞)

omit [∀ j, NeZero (β j).toMeasure] in
include hd scale r hξ in
/-- The uncounted coefficient disintegration is bound to the *product* of the
original restricted spectator with unnormalized diamond area. The only factor
is the observer area, not a pair mass or a successful-flag probability. -/
theorem product_coeff : volume dom • ((gated ρ okSet).map (ObsPort29.state y ξ)) =
    (siteBase (law ρ) M) ⊗ₘ coeff y ρ ξ := by
  have he := disintegrate ρ.toMeasure okSet hξ (successBase (law ρ)) s.toMeasure r.passive.map_eq
  change _ = ((successBase (law ρ)).prod (volume.restrict (webDiamond M))) ⊗ₘ coeff y ρ ξ
  rw [← hd, ← scale, Measure.prod_smul_right, Measure.compProd_smul_left, he]

omit [∀ j, NeZero (β j).toMeasure] in
include r hd scale hy hξ hb in
theorem coeff_on_product : ∀ᵐ w ∂siteBase (law ρ) M, CoeffOK (coeff y ρ ξ w) := by
  have hq := coeff_ok ρ.toMeasure okSet hy hξ (successBase (law ρ)) s.toMeasure r.passive.map_eq hb
  apply (siteBase_ac (law ρ) (M:=M) (s:=s.toMeasure) .rfl ?_).ae_le hq
  change volume.restrict (webDiamond M) ≪ s.toMeasure
  rw [← hd, ← scale]
  exact Measure.smul_absolutelyContinuous

include r hy hξ hr hf hj hd hfin scale hb means in
/-- Four opposite-lane equations at almost every *fixed* successful spectator,
then for area-almost every point in the same diamond. No reverse-Fubini claim
for unspecified, possibly non-jointly-measurable conditional-kernel versions. -/
theorem joined : Joined (law ρ) M (lanes hM hband gap β) (coeff y ρ ξ) := by
  have hq := coeff_ok ρ.toMeasure okSet hy hξ (successBase (law ρ)) s.toMeasure r.passive.map_eq hb
  apply join_sections (law ρ) (lanes hM hband gap β) (coeff y ρ ξ) .rfl ?_
    (Measure.ae_ae_of_ae_prod hq) (fun i j => opposite L y ρ g ξ s β r hy hξ hr hf hj hd hfin scale
      hM hband gap i j (means i j))
  change volume.restrict (webDiamond M) ≪ s.toMeasure
  rw [← hd, ← scale]
  exact Measure.smul_absolutelyContinuous

include r hy hξ hr hf hj hd hfin scale hb means in
/-- Conditional end of the physical branch on f854's *real* positive mass. No
conditional law, pair equation, velocity product or per-site L² is an input. -/
theorem false_of_raw
    (hl : FlexCollapse.AESpans ((lanes hM hband gap β).groupLaw (Fin.castAdd 2)) Prod.snd)
    (ht : FlexCollapse.AESpans ((lanes hM hband gap β).groupLaw (Fin.natAdd 2)) Prod.snd)
    {Λ : Measure (Fin 4 → ℝ × Vec k)} [SFinite Λ]
    (frame : E101FlexProfile.IntrinsicFrame (lanes hM hband gap β).unary Λ Prod.fst Prod.snd)
    (haf : ∀ᵐ e ∂Λ, ∃ x y : Vec k, ∀ i, (e i).2 = x + (e i).1 • y)
    (hslot : ∀ i, Λ.map (fun e => e i) ≪ (lanes hM hband gap β).unary)
    (hcover : (lanes hM hband gap β).unary ≪ Measure.sum fun i : Fin 4 => Λ.map (fun e => e i))
    (hinj : ∀ᵐ e ∂Λ, Injective fun i => (e i).1)
    (hpos : 0 < (law ρ).toMeasure.real okSet) : False :=
  false_of_joined hM hband gap β hl ht frame haf hslot hcover hinj (law ρ) r.tests (coeff y ρ ξ)
    (joined L y ρ g ξ s β r hy hξ hr hf hj hd hfin scale hM hband gap hb means) (positive_flag (law ρ) hpos)

end Erdos101.ScreenPhysical26
