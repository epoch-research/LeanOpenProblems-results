import Submission.SameLawDust21
import Submission.MaskedCut24

/-! Keeping original names through a *particular* final ordinary model with a
location in the selected quotient. Even a.s. equivariance of `loc` suffices. No
pre-existing stationary/dust law on the new ordinary extension, no comparison
of component measures, and no new chosen chart on the extension are required. -/
noncomputable section
namespace E101OrdinaryDust21
open Set Function Filter MeasureTheory Erdos101.Ordinary29 E101QuotChart24 E101Minimal24
open E101MaxFlat24 E101Kernel24 E101DustAdapter24 E101MaskedCut24
open scoped MatrixGroups E101Minimal24 Topology E101Ord24
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [AddAction Site Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  (O : OrdinaryModel lattice μ) (N : OrdinaryModel lattice ν)
variable {K : Type*} [Field K] [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] {r d : ℕ}
  (C : Site → X → PGL(r,K)) (q : X → ℕ → Fin r → K) (loc : Y → X × Flat K (Fin r) d)

def atLoc (y : Y) (i : ℕ) := proj (loc y).2 (q (loc y).1 i)

omit [StandardBorelSpace X] [AddAction Site X] [StandardBorelSpace Y] [AddAction Site Y] in
theorem measurable_atLoc (hq : ∀ i, Measurable (q · i)) (hloc : Measurable loc) (i : ℕ) :
    Measurable (atLoc q loc · i) := by
  let F (z : Flat K (Fin r) d × (Fin r → K)) := proj z.1 z.2
  change Measurable (F ∘ fun y => ((loc y).2, q (loc y).1 i))
  exact (measurable_of_countable F).comp (hloc.snd.prodMk ((hq i).comp hloc.fst))

omit [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- Old-to-new projective transport through actual named quotient coordinates.
The same ordinary name permutations may be read definitionally on pullbacks,
and are only needed on live names. This theorem does not demand a strict PGL
cocycle at points where an a.e. intertwining map misses equivariance. -/
theorem movesAt_atLoc (hmove : ∀ᵐ x ∂μ, MovesAt O C q x)
    (hπ : MeasurePreserving (Prod.fst ∘ loc) ν μ)
    (ht : ∀ g, loc ∘ (fun y => g +ᵥ y) =ᵐ[ν] qStep (source O).T C d g ∘ loc)
    (hline : ∀ᵐ y ∂ν, N.layout.line y ⊆ O.layout.line (loc y).1)
    (hp : ∀ g, ∀ᵐ y ∂ν, ∀ i ∈ N.layout.line y, N.lineMove.perm g y i = O.lineMove.perm g (loc y).1 i) :
    ∀ᵐ y ∂ν, MovesAt N (fun g y => quotientChange C g (loc y)) (atLoc q loc) y := by
  filter_upwards [hπ.quasiMeasurePreserving.ae hmove,hline,ae_all_iff.mpr ht,ae_all_iff.mpr hp] with y hm hl hv hp'
  intro g i hi
  have hz : loc (g +ᵥ y) = qStep (source O).T C d g (loc y) := hv g
  simpa only [comp_apply, atLoc,hz,hp' g i hi, qStep, source, quotientChange] using (hm g i (hl hi)).project (loc y).2

/-- The all-proper-flat dust required on the final model. Its reads are exactly
`proj (loc y).2 (q (loc y).1 i)` on the actual finite `N.layout.slab y R`.
It is enough that all slabs match the original numbered physical model a.e. -/
theorem dust_atLoc (hC : ∀ g, Measurable (C g))
    (mulC : ∀ g h x, C (g+h) x = C g (h +ᵥ x) * C h x)
    (hq : ∀ i, Measurable (q · i)) (hmove : ∀ᵐ x ∂μ, MovesAt O C q x)
    (hd : 0 < d) (hN : NoFlat (source O).T C μ d) (hloc : Measurable loc)
    (hπ : MeasurePreserving (Prod.fst ∘ loc) ν μ)
    (ht : ∀ g, loc ∘ (fun y => g +ᵥ y) =ᵐ[ν] qStep (source O).T C d g ∘ loc)
    (hs : ∀ᵐ y ∂ν, ∀ R : ℝ, N.layout.slab y R = O.layout.slab (loc y).1 R)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun R : ℝ => ν.real (slabBad N (atLoc q loc) ε R)) atTop (𝓝 0) := by
  classical
  obtain ⟨D,hDC,hDq,hslab,-⟩ := exists_strict_chart O C q hC mulC hq hmove
  let η := ν.map loc
  have : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map hloc.aemeasurable
  have hp : MeasurePreserving loc ν η := ⟨hloc,rfl⟩
  have hfst : η.map Prod.fst = μ := (Measure.map_map measurable_fst hloc).trans hπ.map_eq
  have hi (g : Site) : MeasurePreserving (qStep (source O).T D.C d g) η η := by
    rw [hDC]
    exact push_preserving (N.preserving g) hloc (qStep_measurable _ _ _ _ (O.preserving g).measurable (hC g)) (ht g).symm
  have hInt : Integrable (fun z : X × Flat K (Fin r) d => (((D.quotient d).clip (1+(D.B+1)) z).card : ℝ)) η := by
    have H : Integrable (fun x => ((D.clip (1+(D.B+1)) x).card : ℝ)) μ := by
      simpa only [hslab] using integrable_slab O (1+(D.B+1))
    exact (show MeasurePreserving (fun z : X × Flat K (Fin r) d => z.1) η μ from ⟨measurable_fst,hfst⟩).integrable_comp_of_integrable H
  have hn := D.quotient_trivialFlats (hDC.symm ▸ hN) hfst
  apply ((D.quotient d).lattice_dust hd hi hInt hn hε).congr
  intro R
  rw [← hp.measureReal_preimage ((D.quotient d).measurableSet_latticeBad ε R).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [hs,hπ.quasiMeasurePreserving.ae hDq] with y hy hyq
  apply propext
  have he : D.q (loc y).1 = q (loc y).1 := hyq
  change (∃ W : Submodule K (Fin d → K), W ≠ ⊤ ∧ ε*R ≤
    (((D.clip R (loc y).1).filter (fun i => proj (loc y).2 (D.q (loc y).1 i) ≠ 0 ∧ proj (loc y).2 (D.q (loc y).1 i) ∈ W)).card : ℝ)) ↔ _
  simp only [hslab,he,← hy R]
  rfl

/-- Lattice mask for a surviving quotient column: genuine name restrictions are
imposed separately by the physical slab in every count. -/
def outside (u : Y → ℕ → Fin d → K) (y : Y) (i : ℕ) : Prop := u y i ≠ 0

omit [StandardBorelSpace Y] [AddAction Site Y] [Countable K] in
theorem measurableSet_outside {u : Y → ℕ → Fin d → K} (hu : ∀ i, Measurable (u · i)) (i : ℕ) :
    MeasurableSet {y | outside u y i} := ((hu i) (measurableSet_singleton 0)).compl

omit [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem cov_outside {G : Site → Y → PGL(d,K)} {u : Y → ℕ → Fin d → K}
    (hm : ∀ᵐ y ∂ν, MovesAt N G u y) : Cov N (outside u) := by
  intro g; filter_upwards [hm] with y hy i hi
  obtain ⟨M,_,c,hc,h⟩ := hy g i hi
  change u (g +ᵥ y) (N.lineMove.perm g y i) ≠ 0 ↔ u y i ≠ 0
  rw [h,← linIso_apply]
  exact not_congr <| (smul_eq_zero_iff_right hc).trans (linIso M).map_eq_zero_iff

end E101OrdinaryDust21
