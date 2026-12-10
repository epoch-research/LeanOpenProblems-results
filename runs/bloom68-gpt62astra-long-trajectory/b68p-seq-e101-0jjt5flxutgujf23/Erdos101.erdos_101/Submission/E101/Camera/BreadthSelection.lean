import Submission.E101.Camera.BreadthBase

/-! # Compactness of incidence tests for moving linear spaces

Mark a row for a specified set of ports. Every finite list of marked rows
fits in one space of bounded rank; this is a base predicate times a clopen
keep cylinder. In the limit take the span of the *marked readings*, not a
putative limiting basis. This equivalent compactification avoids choosing
versions of a cocycle on the full subspace fiber. -/
namespace E101.Camera.Breadth
set_option maxHeartbeats 1200000
open Process Stationary MeasureTheory Module Submodule Filter Function
open scoped Classical Topology
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m d : ℕ} {J : Finset Role} (M : Model k m μ gap X)

def Fits (q : Flag → V k m) (J : Finset Role) (d : ℕ) (l : List Cell) : Prop :=
  ∃ S : Flat k m, finrank k S ≤ d ∧ ∀ p ∈ l, ∀ a ∈ J, q (p,a) ∈ S

theorem measurable_fits (l : List Cell) : Measurable fun z => Fits (M.q z) J d l :=
  .exists fun S => measurable_const.and (.forall fun p => measurable_const.imp (.forall fun a => measurable_const.imp
    ((measurable_of_countable (fun v : V k m => v ∈ S)).comp (M.read (p,a)))))

omit [Countable k] in
theorem bound_of_fits {q : Flag → V k m} {b : Keep.Bits} (h : ∀ l : List Cell, (∀ p ∈ l, b p = true) → Fits q J d l) :
    finrank k (rowSpan q b J) ≤ d := by
  obtain ⟨v,hv,he,_⟩ := exists_fun_fin_finrank_span_eq k {v | ∃ p, b p = true ∧ ∃ a ∈ J, q (p,a) = v}
  choose p hp a ha eqn using hv
  obtain ⟨S,hr,hs⟩ := h (List.ofFn p) ((List.forall_mem_ofFn_iff ..).mpr hp)
  apply le_trans _ hr; apply Submodule.finrank_mono
  rw [rowSpan,← he]; apply span_le.mpr; rintro _ ⟨i,rfl⟩
  rw [← eqn i]; exact hs _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (ha i)

/-- Over precisely the given base, with positive root retention. -/
structure Selection (J : Finset Role) (d : ℕ) (ν : Measure (Ω × Keep.Bits)) : Prop where
  projection : MeasurePreserving Prod.fst ν μ
  erg : Bundle.ErgodicLaw ν
  active : 0 < ν.real {z | z.2 0 = true}
  live : ∀ᵐ z ∂ν, ∀ p, z.2 p = true → (X z.1).live p = true
  bound : ∀ᵐ z ∂ν, finrank k (rowSpan (M.q z.1) z.2 J) ≤ d

variable {M}
abbrev Selection.space {ν : Measure (Ω × Keep.Bits)} (_ : Selection M J d ν) (z : Ω × Keep.Bits) := rowSpan (M.q z.1) z.2 J

theorem Selection.measurable_space {ν : Measure (Ω × Keep.Bits)} (H : Selection M J d ν) : Measurable H.space :=
  measurable_rowSpan (fun i => (M.read i).comp measurable_fst) measurable_snd _

omit [Countable k] in
theorem Selection.space_move {ν : Measure (Ω × Keep.Bits)} (H : Selection M J d ν) (g : Cell) :
    ∀ᵐ z ∂ν, H.space (g +ᵥ z) = (H.space z).map (M.move g z.1).toLinearMap := by
  filter_upwards [H.projection.quasiMeasurePreserving.tendsto_ae (M.transport g)] with z hz
  exact rowSpan_move (q := M.q z.1) (q' := M.q (g +ᵥ z.1)) (g := g) (M.move g z.1) hz z.2 J

/-- Deterministic rank on the returned component. -/
theorem Selection.rank {ν : Measure (Ω × Keep.Bits)} [IsProbabilityMeasure ν] (H : Selection M J d ν) :
    ∃ r ≤ d, ∀ᵐ z ∂ν, finrank k (H.space z) = r := by
  let f (z : Ω × Keep.Bits) := finrank k (H.space z)
  have mf : Measurable f := (measurable_of_countable (fun S : Flat k m => finrank k S)).comp H.measurable_space
  have inv (g : Cell) : f ∘ (g +ᵥ ·) =ᵐ[ν] f := (H.space_move g).mono fun z h => by
    change finrank k (H.space (g +ᵥ z)) = finrank k (H.space z); rw [h,LinearEquiv.finrank_map_eq]
  obtain ⟨r,hr⟩ := H.erg.ae_eq_const mf (inv _) (inv _)
  obtain ⟨z,hz,hd⟩ := (hr.and H.bound).exists
  change finrank k (H.space z) = r at hz; exact ⟨r,hz ▸ hd,hr⟩

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

/-- Single theorem for whole-row and single-port selections. A positive stable
observation vanishing on the empty mark suffices; it can count unit-strip
names at representatives arbitrarily far from the root. -/

theorem select_of_observation {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {b : ℕ → Ω → Keep.Bits}
    (mb : ∀ n, Measurable (b n)) (live : ∀ n, ∀ᵐ z ∂μ, ∀ p, b n z p = true → (X z).live p = true)
    (fit : ∀ n, ∀ᵐ z ∂μ, ∃ S : Flat k m, finrank k S ≤ d ∧ ∀ p, b n z p = true → ∀ a ∈ J, M.q z (p,a) ∈ S)
    {F : Ω → C(Keep.Bits,ℝ)} (hF : Integrable F μ) (empty : ∀ z, F z (fun _ => false) = 0)
    {δ : ℝ} (pos : 0 < δ) (obs : ∀ᶠ n in atTop, δ ≤ stableIntegral (Keep.windowLaw μ (rootWindow (r n)) (b n)) F) :
    ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), Selection M J d ν := by
  let := (pairInvariant_iff_z2 μ).mp M.drawing.erg.toPairInvariant
  obtain ⟨s,hs,q,lim,inv⟩ := Keep.exists_invariant_limit (μ := μ) hr b mb
  let ρ := (q : Measure (Ω × Keep.Bits))
  have H : PairInvariant (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) ρ := ⟨inv _,inv _⟩
  let W n := rootWindow (r n)
  have retained : ∀ᵐ z ∂ρ, ∀ p, z.2 p = true → (X z.1).live p = true := by
    apply ae_all_iff.mpr; intro p
    have mA : MeasurableSet {z | (X z).live p = true} := measurableSet_eq_fun ((Code.continuous_live p).measurable.comp M.drawing.measurable) measurable_const
    have eqv (g : Cell) : ∀ᵐ z ∂μ, (X (g +ᵥ z)).live = Keep.shift g (X z).live :=
      (M.drawing.equivariant g).mono fun z h => by rw [h]; rfl
    have fail := Keep.tendsto_live_defect (W := W) eqv live p
    simpa only [List.forall_mem_singleton,Set.mem_ofPred_eq] using Keep.ae_rule_of_defect (W := W) hs lim mb [p] mA fail
  have good (l : List Cell) : ∀ᵐ z ∂ρ, (∀ p ∈ l, z.2 p = true) → Fits (M.q z.1) J d l := by
    apply Keep.ae_rule_of_defect (W := W) hs lim mb l (measurable_fits M (J := J) (d := d) l).setOf
    apply Keep.tendsto_defect_of_ae; intro n g _; filter_upwards [fit n,M.transport g] with z hfit ht
    obtain ⟨S,hS,h⟩ := hfit
    intro hb; refine ⟨S.map (M.move g z).toLinearMap,by rwa [LinearEquiv.finrank_map_eq],fun p hp a ha => ?_⟩
    exact (ray_mem_iff (ht (p,a)) _).2 ⟨_,h _ (hb _ hp) _ ha,rfl⟩
  have seen : 0 < stableIntegral ρ F := pos.trans_le (ge_of_tendsto (lim.tendsto_integral F hF) (hs.tendsto_atTop.eventually obs))
  have active : 0 < ∫ z, Keep.score z.2 ∂ρ := by
    rw [Keep.integral_score_eq_real measurable_snd]; by_contra! hn
    have hz : ρ {z | z.2 0 = true} = 0 := (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm hn measureReal_nonneg)
    have off (g : Cell) : ∀ᵐ z ∂ρ, z.2 g = false := by
      have ha : ∀ᵐ z ∂ρ, z.2 0 ≠ true := by simpa only [ae_iff,not_not] using hz
      filter_upwards [(inv g).quasiMeasurePreserving.tendsto_ae ha] with z h
      apply Bool.eq_false_iff.mpr; simpa [Keep.vadd_bits_apply] using h
    apply seen.ne'; unfold stableIntegral
    apply integral_eq_zero_of_ae; filter_upwards [ae_all_iff.mpr off] with z hz
    rw [show z.2 = fun _ => false from funext hz,empty]; rfl
  obtain ⟨c,h⟩ := Keep.exists_component_extension (live := fun z => (X z).live) (P := id) (Good := fun l => {z | Fits (M.q z) J d l})
    M.drawing.erg H ⟨measurable_fst,lim.fst_limit⟩ retained (ae_all_iff.mpr good) le_rfl
  exact ⟨⟨_,inferInstance⟩,h.projection,h.ergodic,active.trans_le h.retention_ge,h.retained,
    h.good.mono fun z hz => bound_of_fits hz⟩

/-- Convenient finite-crop test: many selected true rows per rooting area,
with all tested ports in a single rank-bounded flat in each crop. -/
theorem select_of_density {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {b : ℕ → Ω → Keep.Bits}
    (mb : ∀ n, Measurable (b n)) (live : ∀ n, ∀ᵐ z ∂μ, ∀ p, b n z p = true → (X z).live p = true)
    (fit : ∀ n, ∀ᵐ z ∂μ, ∃ S : Flat k m, finrank k S ≤ d ∧ ∀ p, b n z p = true → ∀ a ∈ J, M.q z (p,a) ∈ S)
    {δ : ℝ} (pos : 0 < δ) (den : ∀ᶠ n in atTop, δ ≤ ∫ z, Keep.density (rootWindow (r n)) (b n z) ∂μ) :
    ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), Selection M J d ν := by
  let f : C(Keep.Bits,ℝ) := ⟨Keep.score,Keep.continuous_score⟩
  apply select_of_observation hr mb live fit (integrable_const f) (fun _ => rfl) pos
  simpa only [stableIntegral, f,ContinuousMap.coe_mk,Keep.integral_score_windowLaw _ (mb _)] using den

end
end E101.Camera.Breadth
