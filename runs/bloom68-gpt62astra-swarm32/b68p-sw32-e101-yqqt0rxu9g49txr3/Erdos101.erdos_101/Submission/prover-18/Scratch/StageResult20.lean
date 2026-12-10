import Submission.Scratch.StageScreen20
import Submission.Scratch.StablePair20
/-!
# One successful four-lane experiment on the actual ordinary row-limit state
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.StageResult20
open StageScreen20 PairAperture PairAperture.Ordinary FrozenPair SitePalm PairCross StablePair20
open E101RosterSelect1 (Mark)
open E101MacroReroot1 (Window Source State)
open E101OrdinaryMacro1 (IsRowLimit)
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000
private instance nonemptyB : Nonempty B := ⟨⟨0, by norm_num, by norm_num⟩⟩
variable {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
  [AddAction Plane Ω] {P : ProbabilityMeasure Ω} {O : Ordinary29.OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω)}
  {A : Fin 4 → Type*} [∀ j, TopologicalSpace (A j)] [∀ j, MeasurableSpace (A j)] [∀ j,BorelSpace (A j)]
  [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)]
  {m : ∀ j, C(A j,ℝ)} (L : ∀ j, Lane O j (m j))
  {R : ℕ → ℝ} {D : ℝ} [Nonempty (Vel D)] {c : ℝ≥0}
  (S : ℕ → Source Ω (H A (Vel D) c) (Mark ℕ D)) (keep : ℕ → Ω → Finset ℕ)
structure Raw where
  hr : ∀ n, 0 < R n
  hm : ∀ n, Measurable (keep n)
  cap : ∀ n, ∀ᵐ x ∂(P : Measure Ω), ((S n).h x).1 = true → ((O.layout.slab x (R n)).card : ℝ) ≤ c * R n
  lost : ∀ᵐ x ∂(P : Measure Ω), Tendsto (fun n ↦ if ((S n).h x).1 = true then
    (((O.layout.slab x (R n)) \ keep n x).card : ℝ) / R n else 0) atTop (𝓝 0)
  reads : ∀ n, ∀ᵐ x ∂(P : Measure Ω), ((S n).h x).1 = true → ∀ j, unary j ((S n).h x) =
    pointLaw (kept (O:=O) (R n) x (keep n x) j) (lineWeight (R n)) (payload L (R n) x ((S n).w x) j)
variable {S keep L} (q : Raw (R:=R) L S keep)
namespace Raw
omit [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)] [Nonempty (Vel D)] in
theorem gated (hr : ∀ n, 0 < R n) (h : ∀ᵐ x ∂(P : Measure Ω), Tendsto (fun n ↦
    (((O.layout.slab x (R n)) \ keep n x).card : ℝ) / R n) atTop (𝓝 0)) :
    ∀ᵐ x ∂(P : Measure Ω), Tendsto (fun n ↦ if ((S n).h x).1 = true then
      (((O.layout.slab x (R n)) \ keep n x).card : ℝ) / R n else 0) atTop (𝓝 0) := by
  filter_upwards [h] with x hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx <;> refine .of_forall (fun n ↦ ?_)
  all_goals split <;> first | exact le_rfl | exact div_nonneg (Nat.cast_nonneg _) (hr n).le
def select {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Data (V:=Vel D) L (R ∘ φ) c where
  keep n := keep (φ n)
  meas_keep n := q.hm (φ n)
  w n := (S (φ n)).w
  v n := (S (φ n)).h
  meas_v n := (S (φ n)).measurable_h
  cap n := q.cap (φ n)
  lost := q.lost.mono fun _x hx ↦ hx.comp hφ
  reads n := q.reads (φ n)
def sourceScores (energy : ∀ j, Z (A j) (Vel D) →ᵇ ℝ) (test : Θ → ∀ j, Z (A j) (Vel D) →ᵇ ℝ)
    (n : ℕ) (x : Ω) : Prop := (q.select tendsto_id).Scores energy test n x
end Raw
abbrev law {W : Window} (μ : ProbabilityMeasure (State W Ω (H A (Vel D) c) (Mark ℕ D))) :=
  μ.map (measurable_fst.comp measurable_snd).aemeasurable
abbrev okLaw {W : Window} (μ : ProbabilityMeasure (State W Ω (H A (Vel D) c) (Mark ℕ D))) : FiniteMeasure (H A (Vel D) c) :=
  (law μ).toFiniteMeasure.restrict success
structure Certified {W : Window} (μ : ProbabilityMeasure (Root W Ω (H A (Vel D) c) D))
    (ν : ∀ j, FiniteMeasure (A j)) (energy : ∀ j, Z (A j) (Vel D) →ᵇ ℝ)
    (test : Θ → ∀ j, Z (A j) (Vel D) →ᵇ ℝ) : Prop where
  tests : ∀ᵐ h ∂((law μ : ProbabilityMeasure _) : Measure (H A (Vel D) c)), h.1 = true →
    (∀ j, (unary j h).map (unmark j) = (ν j).prod (⟨volume.restrict (Icc (-1:ℝ) 1), inferInstance⟩ : FiniteMeasure ℝ)) ∧
      FrozenIdent.total unary energy h = 1 ∧ ∀ θ, FrozenIdent.total unary (test θ) h = 0
  pairs : ∀ j l (sep : ∀ a b, m j a ≠ m l b), (∫⁻ x, unitCount (L j) (L l) x ∂(P : Measure Ω)) ≠ ∞ →
    volume W.domain • counted (L j) (L l) μ success =
      (joint (okLaw μ) (crossings (ambient j) (ambient l) (m j) (m l) sep)).toMeasure.restrict (aperture W.domain)
  passive : MeasurePreserving (fun z : Root W Ω (H A (Vel D) c) D ↦ (z.2.1,W.decode z.2.2.1))
    ((μ : Measure (Root W Ω (H A (Vel D) c) D)).restrict (accepted success)) ((okLaw μ : Measure _).prod W.siteLaw)
variable {W : Window} {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Root W Ω (H A (Vel D) c) D)}
theorem passive_of_row (row : IsRowLimit O W S R φ μ) :
    MeasurePreserving (fun z : Root W Ω (H A (Vel D) c) D ↦ (z.2.1,W.decode z.2.2.1))
    ((μ : Measure (Root W Ω (H A (Vel D) c) D)).restrict (accepted success)) ((okLaw μ : Measure _).prod W.siteLaw) := by
  let η := law μ
  have h₁ : MeasurePreserving (E101MacroReroot1.passive W) (μ : Measure (Root W Ω (H A (Vel D) c) D))
      ((η : Measure (H A (Vel D) c)).prod (W.compactSiteLaw : Measure W.Site)) :=
    ⟨E101MacroReroot1.measurable_passive W,congrArg ProbabilityMeasure.toMeasure row.passiveLaw⟩
  have hd : MeasurePreserving W.decode (W.compactSiteLaw : Measure W.Site) (W.siteLaw : Measure Plane) :=
    ⟨W.continuous_decode.measurable,congrArg ProbabilityMeasure.toMeasure W.decode_compactSiteLaw⟩
  have h₂ := ((MeasurePreserving.id (η : Measure (H A (Vel D) c))).prod hd).comp h₁
  have h₃ := h₂.restrict_preimage ((success_clopen.isClosed.measurableSet).preimage (measurable_fst (β:=Plane)))
  change MeasurePreserving _ _ (((η : Measure (H A (Vel D) c)).restrict success).prod (W.siteLaw : Measure Plane))
  rw [Measure.restrict_prod_eq_prod_univ, Set.prod_univ]; exact h₃
theorem ofRow (row : IsRowLimit O W S R φ μ) (hR : Tendsto R atTop atTop)
    (hin : W.domain ⊆ FrozenPair.diamond O.M) (hb : volume (frontier W.domain) = 0)
    (target : ∀ j, FiniteMeasure (A j × B))
    (hf : ∀ᵐ x ∂(P : Measure Ω), ∀ j, Tendsto (fun n ↦ Data.fullLaw (L:=L) (R:=R) j n x) atTop (𝓝 (target j)))
    (ν : ∀ j, FiniteMeasure (A j)) (ht : ∀ j, (target j).toMeasure.map (forgetBox j) =
      (ν j).toMeasure.prod (volume.restrict (Icc (-1:ℝ) 1)))
    (energy : ∀ j, Z (A j) (Vel D) →ᵇ ℝ) (test : Θ → ∀ j, Z (A j) (Vel D) →ᵇ ℝ)
    (hs : ∀ n, ∀ᵐ x ∂(P : Measure Ω), ((S n).h x).1 = true → q.sourceScores energy test n x) :
    Certified (L:=L) μ ν energy test := by
  let d := q.select row.strict.tendsto_atTop
  have hr (n) := q.hr (φ n)
  have hw : Tendsto (fun n ↦ P.map (S (φ n)).measurable_h.aemeasurable) atTop (𝓝 (law μ)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ row.weak
      (continuous_fst.comp continuous_snd : Continuous (fun z : Root W Ω (H A (Vel D) c) D => z.2.1))
    simpa only [E101MacroReroot1.law_spectator] using h
  have hp := d.pinned hr hw target (hf.mono fun _x H j ↦ (H j).comp row.strict.tendsto_atTop)
    ν ht energy test (fun n ↦ hs (φ n))
  refine ⟨hp.mono (fun _h H hh ↦ ⟨(H hh).1,(H hh).2.1,(H hh).2.2.1⟩),?_,passive_of_row row⟩
  intro j l sep hmean
  let sc := d.pairScreen hr hb j l sep hmean hw (fun i ↦ (ν i).toMeasure) (hp.mono (fun _h H hh ↦ (H hh).2.2.2))
  have hv (n : ℕ) : sc.v n =ᵐ[(P : Measure Ω).restrict ((S (φ n)).h ⁻¹' success)] (S (φ n)).h := .rfl
  exact unnormalize sc W.pos.ne' W.finite_volume
    (identified_rowLimit (L j) (L l) success_clopen hmean sc row hv hR hin)
end Erdos101.StageResult20
