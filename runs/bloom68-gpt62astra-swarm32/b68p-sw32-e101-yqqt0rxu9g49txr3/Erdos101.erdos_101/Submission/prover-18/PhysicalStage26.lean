import Submission.Scratch.StageScreen20
import Submission.ScreenEnd26

/-! Native scalar tests and pair-cloud disintegration on the one successful StageScreen20
spectator. `sites` is the law of the decoded observer, not an extra random offset. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory
namespace Erdos101.PhysicalStage26
open FW16 FW16.LaneCov ScreenEnd26 PairCross FrozenPair

set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 200000

variable {k : ℕ} {lo hi : Fin 4 → ℝ} {D M : ℝ} {cap : ℝ≥0}

/-- Projection of the actual compact lane descriptor used for crossings. -/
def tagSlope (j : Fin 4) : C(Tag (Fin k) lo hi j, ℝ) := ⟨fun a => a.1.val, by fun_prop⟩

def tagRow (j : Fin 4) (a : Tag (Fin k) lo hi j) : Vec k := fun i => (a.2 i).val

variable [Nonempty (Box D)] [∀ j, Nonempty (Tag (Fin k) lo hi j)]

section Moving
open PairAperture.Ordinary
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction E Ω]
  {P₀ : ProbabilityMeasure Ω} {O : Ordinary29.OrdinaryModel (AddMonoidHom.id E) P₀.toMeasure}
  {L : ∀ j, Lane O j (tagSlope (lo:=lo) (hi:=hi) (k:=k) j)}

/-- Optional direct finite-stage entry at physical real radii q^(φ n). Consume the
full unary LLN at the original q^n, the *selected* kept-name tests, and the given
spectator weak limit. Neither the finite source nor the limit is reselected. -/
theorem pinned_pow {q : ℝ} (hq : 1 < q) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (d : StageScreen20.Data (V:=(Box D)) L (fun n => q ^ φ n) cap) (τ : ProbabilityMeasure (ScreenEnd26.H k lo hi D cap))
    (hw : Tendsto (fun n => P₀.map (d.meas_v n).aemeasurable) atTop (𝓝 τ))
    (t : ∀ j, FiniteMeasure (Tag (Fin k) lo hi j × StageScreen20.B))
    (hf : ∀ᵐ x ∂P₀.toMeasure, ∀ j, Tendsto (fun n : ℕ => StageScreen20.Data.fullLaw (L:=L)
      (R:=fun n => q ^ n) j n x) atTop (𝓝 (t j)))
    (ν : ∀ j, FiniteMeasure (Tag (Fin k) lo hi j))
    (ht : ∀ j, (t j).toMeasure.map (StageScreen20.forgetBox j) = (ν j).toMeasure.prod closedBand.toMeasure)
    (hs : ∀ n, ∀ᵐ x ∂P₀.toMeasure, x ∈ d.gate n → d.Scores
      (FrozenIdent.scoreNorm (u lo hi k D) (v lo hi k D))
      (FrozenIdent.scoreDot (u lo hi k D) (v lo hi k D) (U lo hi k D) (V lo hi k D)) n x) :
    ∀ᵐ h ∂τ.toMeasure, h.1 = true → TestsAt ν h := by
  have hr (n : ℕ) : 0 < q ^ φ n := pow_pos (zero_lt_one.trans hq) _
  have h := d.pinned hr hw t (hf.mono fun _x hx j => (hx j).comp hφ.tendsto_atTop) ν ht _ _ hs
  filter_upwards [h] with h hh hok
  obtain ⟨hm,he,ho,_⟩ := hh hok
  exact ⟨hm,he,ho⟩
end Moving

variable (τ : ProbabilityMeasure (ScreenEnd26.H k lo hi D cap)) (ν : ∀ j, FiniteMeasure (Tag (Fin k) lo hi j))

omit [∀ j, Nonempty (Tag (Fin k) lo hi j)] [Nonempty (Box D)] in
/-- StageScreen's ambient marginal is obtained by *one* map on the true capped measure.
It is needed at τ|success, not at the (generally different) counted spectator law. -/
theorem ambient_fst (htest : ∀ᵐ h ∂τ.toMeasure, h.1 = true → TestsAt ν h) (j : Fin 4) :
    ∀ᵐ h ∂successBase τ, (StageScreen20.ambient j h).toMeasure.fst = (ν j).toMeasure.prod closedBand.toMeasure := by
  apply (ae_restrict_iff' measurableSet_okSet).2
  filter_upwards [htest] with h hh hs
  change (((N h j).toMeasure.map (liftRead (Fin k) j)).map Prod.fst) = _
  rw [Measure.map_map measurable_fst (by fun_prop)]
  exact congrArg FiniteMeasure.toMeasure ((hh hs).1 j)

omit [∀ j, Nonempty (Tag (Fin k) lo hi j)] in
/-- At *every* h these are the exact same chosen conditional kernel, not just
versions agreeing marginal-a.e. The offset cast happens before `condKernel`. -/
theorem ambient_kernel (h : (ScreenEnd26.H k lo hi D cap)) (j : Fin 4) :
    (StageScreen20.ambient j h).toMeasure.condKernel = readK h j := rfl

/-- The physical right hand side of the unnormalized counted-law identity. -/
abbrev cloud (dom : Set E) (i j : Fin 4) (sep : ∀ (a : Tag (Fin k) lo hi i) (b : Tag (Fin k) lo hi j), tagSlope i a ≠ tagSlope j b) :=
  (joint (τ.toFiniteMeasure.restrict StageScreen20.success) (crossings
    (StageScreen20.ambient (V:=(Box D)) i) (StageScreen20.ambient j) (tagSlope i) (tagSlope j) sep)).toMeasure.restrict (aperture dom)

variable {dom : Set E} (hd : dom = webDiamond M)
variable (hband : ∀ j, -M ≤ lo j ∧ hi j ≤ M)

omit [∀ j, Nonempty (Tag (Fin k) lo hi j)] in
include hband in
theorem slope_abs (j : Fin 4) (a : Tag (Fin k) lo hi j) : |tagSlope j a| ≤ M :=
  abs_le.mpr ⟨(hband j).1.trans a.1.2.1,a.1.2.2.trans (hband j).2⟩

omit [∀ j, Nonempty (Tag (Fin k) lo hi j)] in
include hband in
theorem finite_jac (i j : Fin 4) : IsFiniteMeasure (jacLaw (ν i).toMeasure (ν j).toMeasure (tagSlope i) (tagSlope j)) :=
  isFinite_jacLaw _ _ _ _ (C:=M+M) fun a b =>
    (abs_sub _ _).trans (add_le_add (slope_abs hband i a) (slope_abs hband j b))

include hd hband in
/-- Actual f483 against the finite, still marked physical lane measures. Signature
is the final four arguments of f975, ready to pass without positing `PairTest`. -/
theorem macro_at (htest : ∀ᵐ h ∂τ.toMeasure, h.1 = true → TestsAt ν h)
    [IsFiniteMeasure (volume.restrict dom)] (i j : Fin 4)
    (sep : ∀ (a : Tag (Fin k) lo hi i) (b : Tag (Fin k) lo hi j), tagSlope i a ≠ tagSlope j b)
    (L : Kernel (ScreenEnd26.H k lo hi D cap) (E × (Tag (Fin k) lo hi i × Tag (Fin k) lo hi j) × (Box D) × (Box D))) [IsFiniteKernel L]
    (hL : (successBase τ) ⊗ₘ L = cloud τ dom i j sep)
    (K : (ScreenEnd26.H k lo hi D cap) → Kernel E ((Tag (Fin k) lo hi i × Tag (Fin k) lo hi j) × (Box D) × (Box D))) [∀ h, IsFiniteKernel (K h)]
    (hK : ∀ᵐ h ∂successBase τ, (volume.restrict dom) ⊗ₘ K h = L h) :
    ∀ᵐ h ∂successBase τ, ∀ᵐ x ∂volume.restrict dom, K h x =
      crossKernel (ν i).toMeasure (ν j).toMeasure (tagSlope i) (tagSlope j)
        (tagSlope i).continuous.measurable (tagSlope j).continuous.measurable (readK h i) (readK h j) x := by
  have hjac := finite_jac ν hband i j
  have hoff (r : Fin 4) (x : E) (hx : x ∈ dom) (a : Tag (Fin k) lo hi r) := diamond_offset (slope_abs hband r a)
    (subset_closure (show x ∈ webDiamond M by rwa [← hd]))
  exact ae_site_crossKernel (τ.toFiniteMeasure.restrict StageScreen20.success)
    (StageScreen20.ambient i) (StageScreen20.ambient j) (tagSlope i) (tagSlope j) sep
    (fun _ => (ν i).toMeasure) (fun _ => (ν j).toMeasure) measurableSet_Icc measurableSet_Icc
    (ambient_fst τ ν htest i) (ambient_fst τ ν htest j) (by rw [hd]; exact (diamond_open M).measurableSet)
    (hoff i) (hoff j) L hL K hK

/-- The decoded window sampling law, before multiplying back its area. -/
abbrev sites (dom : Set E) := (volume dom)⁻¹ • volume.restrict dom

theorem scale_sites (hp : volume dom ≠ 0) (hf : volume dom ≠ ∞) :
    volume dom • sites dom = volume.restrict dom := by
  rw [sites,smul_smul,ENNReal.mul_inv_cancel hp hf,one_smul]

omit [∀ j, Nonempty (Tag (Fin k) lo hi j)] [Nonempty (Box D)] in
/-- f854's positivity test uses real mass, whereas f971's flag is NNReal-valued. -/
theorem positive_flag (h : 0 < τ.toMeasure.real okSet) : 0 < τ okSet := by
  exact_mod_cast (show (0:ℝ) < (τ okSet : ℝ) by simpa only [ProbabilityMeasure.measureReal_eq_coe_coeFn] using h)

end Erdos101.PhysicalStage26
