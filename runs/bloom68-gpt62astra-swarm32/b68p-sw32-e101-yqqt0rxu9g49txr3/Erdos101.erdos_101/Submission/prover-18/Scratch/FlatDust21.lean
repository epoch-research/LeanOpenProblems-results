import Submission.Scratch.Roster21
import Submission.Scratch.FlatMarks21
import Submission.Scratch.FlatGeometry21

/-!
# Positive proper-flat loads force a genuinely stationary marked extension

The only regularity needed of the random countable ray array is Borel membership in
field-linear subspaces. Its chart cocycle may even be semilinear: it suffices to
transport the inclusion lattice of subspaces. Null projective vectors may be used
as dummy/inactive label indices.
-/
noncomputable section
open Filter MeasureTheory Set Function TopologicalSpace
open E101Strip E101Folner E101Relative
open scoped ENNReal Topology
namespace E101Flat

variable {X k V : Type*} [MeasurableSpace X] [Field k] [AddCommGroup V] [Module k V]

structure Roster (X k V : Type*) [MeasurableSpace X] [Field k] [AddCommGroup V] [Module k V] where
  base : Plane → X → X
  idx : Plane → X → Equiv.Perm ℕ
  hbase : Measurable (uncurry base)
  hidx : ∀ i, Measurable (fun y : Plane × X => idx y.1 y.2 i)
  base_add : ∀ g t x, base g (base t x) = base (g+t) x
  idx_add : ∀ g t x i, idx t x (idx g (base t x) i) = idx (g+t) x i
  q : X → ℕ → V
  hq : ∀ i (W : Submodule k V), MeasurableSet {x | q x i ∈ W}
  trans : Plane → X → Submodule k V ≃o Submodule k V
  cov : ∀ t x i W, q (base t x) i ∈ trans t x W ↔ q x (idx t x i) ∈ W
  m : X → ℕ → ℝ
  b : X → ℕ → ℝ
  intercept : ∀ t x i, b (base t x) i = b x (idx t x i) + m x (idx t x i)*t.1-t.2
  M : ℝ
  Mnonneg : 0 ≤ M
  mbound : ∀ x i, q x i ≠ 0 → |m x i| ≤ M
  ids : ℝ → X → Finset ℕ
  hids : ∀ R, Measurable (ids R)
  mem_ids : ∀ R x i, i ∈ ids R x ↔ q x i ≠ 0 ∧ |b x i| ≤ R

namespace Roster

variable (L : Roster X k V)

def step (t : Plane) := bitSkew (L.base t) (L.idx t)

theorem step_meas : Measurable (uncurry L.step) := by
  let A : Plane × (X × Bits) → Plane × X := fun y => (y.1,y.2.1)
  have hA : Measurable A := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hEval : Measurable (fun w : Bits × ℕ => w.1 w.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact (L.hbase.comp hA).prodMk <| measurable_pi_lambda _ fun i =>
    hEval.comp ((measurable_snd.comp measurable_snd).prodMk ((L.hidx i).comp hA))

theorem step_add (g t : Plane) (z : X × Bits) : L.step g (L.step t z) = L.step (g+t) z := by
  exact Prod.ext (L.base_add ..) <| funext fun i => congrArg z.2 (L.idx_add g t z.1 i)

variable [TopologicalSpace X]

theorem step_fiber (g : Plane) (x : X) : Continuous (fun c : Bits => L.step g (x,c)) :=
  (continuous_const (y := L.base g x)).prodMk <| continuous_pi fun i => continuous_apply (L.idx g x i)

omit [TopologicalSpace X] in
theorem span_step (g : Plane) (z : X × Bits) : markedSpan L.q (L.step g z) = L.trans g z.1 (markedSpan L.q z) :=
  markedSpan_transport (L.trans g) (L.cov g) z

omit [TopologicalSpace X] in
theorem active_shift (t : Plane) (x : X) (i : ℕ) : L.q (L.base t x) i ≠ 0 ↔ L.q x (L.idx t x i) ≠ 0 := by
  simpa using not_congr (L.cov t x i ⊥)

end Roster

variable {ι : Type*}

/-- Actual count, not a fraction; unbounded at the random origin is allowed. -/
def loadNat (I : X → Finset ℕ) (z : X × Bits) : ℕ := (I z.1 |>.filter (fun i => z.2 i = true)).card

def load (I : X → Finset ℕ) (z : X × Bits) : ℝ := loadNat I z

omit [MeasurableSpace X] in
theorem integral_load_dom (I : X → Finset ℕ) (z : X × Bits) : ‖load I z‖ ≤ (I z.1).card := by
  simp only [load, Real.norm_natCast, Nat.cast_le]; exact Finset.card_filter_le ..

theorem measurable_loadNat {I : X → Finset ℕ} (hI : Measurable I) : Measurable (loadNat I) := by
  let C (k : Bits) (s : Finset ℕ) := (s.filter (fun i => k i = true)).card
  have hC (s : Finset ℕ) : Measurable (fun c : Bits => C c s) := by
    simp only [C, Finset.card_filter]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite ((measurable_pi_apply i) (measurableSet_singleton _))
      measurable_const measurable_const
  exact (measurable_from_prod_countable_left (f := uncurry C) hC).comp (measurable_snd.prodMk (hI.comp measurable_fst))

theorem measurable_load {I : X → Finset ℕ} (hI : Measurable I) : Measurable (load I) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_loadNat hI)

omit [MeasurableSpace X] in
theorem fiber_load (I : X → Finset ℕ) (x : X) : Continuous (fun c : Bits => load I (x,c)) := by
  change Continuous (fun c : Bits => (((I x).filter (fun i => c i = true)).card : ℝ))
  have h (i : ℕ) : Continuous (fun c : Bits => (if c i = true then (1 : ℕ) else 0)) :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b = true then (1 : ℕ) else 0)).comp (continuous_apply i)
  simpa only [Finset.card_filter, comp_def] using (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).comp (continuous_finsetSum (I x) fun i _ => h i)

/-- Deterministic graph law of the selected initial finite set. -/
def encode (S : X → Finset ℕ) (x : X) : X × Bits := (x, fun i => decide (i ∈ S x))

theorem measurable_encode {S : X → Finset ℕ} (hS : Measurable S) : Measurable (encode S) :=
  measurable_id.prodMk <| measurable_pi_lambda _ fun i =>
    (measurable_of_countable (fun s : Finset ℕ => decide (i ∈ s))).comp hS

omit [MeasurableSpace X] in
@[simp] theorem span_encode (q : X → ℕ → V) (S : X → Finset ℕ) (x : X) :
    markedSpan (k:=k) q (encode S x) = spanOf k (q x) (S x) := by
  change spanOf k (q x) _ = _
  refine congrArg (spanOf k (q x)) (Set.ext fun i => ?_)
  exact decide_eq_true_iff

def graphLaw (P : ProbabilityMeasure X) {S : X → Finset ℕ} (hS : Measurable S) : ProbabilityMeasure (X × Bits) :=
  P.map (measurable_encode hS).aemeasurable

theorem fst_graph (P : ProbabilityMeasure X) {S : X → Finset ℕ} (hS : Measurable S) :
    (graphLaw P hS).map measurable_fst.aemeasurable = P := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (Measure.map _ (P : Measure X)) = _
  rw [Measure.map_map measurable_fst (measurable_encode hS)]; exact Measure.map_id

/-- The slab count is bounded by the actual visible marks after the line reindex;
no stationarity assumption on the selected subset. -/
theorem chosen_slab_count (L : Roster X k V) {x : X} {R : ℝ} {S : X → Finset ℕ} (hS : S x ⊆ L.ids R x)
    (t : Plane) :
    ∑ i ∈ S x, (slab R (L.m x i) (L.b x i)).indicator (1 : Plane → ℝ≥0∞) t ≤
      (loadNat (L.ids 1) (L.step t (encode S x)) : ℝ≥0∞) := by
  classical
  let I := (S x).filter (fun i => t ∈ slab R (L.m x i) (L.b x i))
  have heq : ∑ i ∈ S x, (slab R (L.m x i) (L.b x i)).indicator (1 : Plane → ℝ≥0∞) t = I.card := by
    exact Finset.sum_boole _ _
  rw [heq, Nat.cast_le, loadNat]
  apply Finset.card_le_card_of_injOn (fun i => (L.idx t x).symm i)
  · intro i hi
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    have hq := ((L.mem_ids ..).1 (hS hi)).1
    refine ⟨(L.mem_ids ..).2 ⟨(L.active_shift t x _).2 (by simpa using hq), ?_⟩, ?_⟩
    · change |L.b (L.base t x) _| ≤ 1
      simpa only [L.intercept, Equiv.apply_symm_apply] using ht.2
    · simpa only [Roster.step, bitSkew, encode, Equiv.apply_symm_apply, decide_eq_true_eq] using hi
  · exact (L.idx t x).symm.injective.injOn

/-- Normalized mean occupancy of the chosen marks in the unit strip. The choice can
depend on the entire configuration at radius `R`, and need not itself be covariant. -/
theorem mean_load_ge (L : Roster X k V) {P : ProbabilityMeasure X}
    (hpmp : ∀ t, MeasurePreserving (L.base t) (P : Measure X) P)
    (hi : Integrable (fun x => ((L.ids 1 x).card : ℝ)) (P : Measure X))
    {R δ η : ℝ} (hR : 1 ≤ R) (hd : 0 < δ) (hη : 0 < η)
    {S : X → Finset ℕ} (hSm : Measurable S) (hS : ∀ x, S x ⊆ L.ids R x)
    {H : Set X} (hm : MeasurableSet H) (hM : η ≤ (P : Measure X).real H)
    (hcard : ∀ x ∈ H, δ*R ≤ (S x).card) :
    δ*η/(L.M+2)^2 ≤ ∫ z, load (L.ids 1) z ∂(average L.step L.step_meas
      (boxLaw ((L.M+2)*R) (by have := L.Mnonneg; positivity)) (graphLaw P hSm) : Measure (X × Bits)) := by
  classical
  let B := box ((L.M+2)*R)
  let f := load (L.ids 1)
  let fE (z : X × Bits) : ℝ≥0∞ := ENNReal.ofReal (f z)
  have hfn (z) : 0 ≤ f z := Nat.cast_nonneg _
  have hfm : Measurable f := measurable_load (L.hids 1)
  have hfE : Measurable fE := hfm.ennreal_ofReal
  have hr : 0 < (L.M+2)*R := mul_pos (by linarith [L.Mnonneg]) (by linarith)
  let ν := average L.step L.step_meas (boxLaw ((L.M+2)*R) hr) (graphLaw P hSm)
  have hν := map_fst_average_of_projects L.step_meas (boxLaw ((L.M+2)*R) hr) (fst_graph P hSm) hpmp
    (fun _ _ => rfl)
  have hπ : MeasurePreserving Prod.fst (ν : Measure (X × Bits)) (P : Measure X) :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure hν⟩
  have hfi : Integrable f (ν : Measure (X × Bits)) := (hπ.integrable_comp_of_integrable hi).mono'
    hfm.aestronglyMeasurable (ae_of_all _ (integral_load_dom (L.ids 1)))
  have hLL : ∫⁻ z, fE z ∂(ν : Measure (X × Bits)) = (volume B)⁻¹ * ∫⁻ x : X,
      ∫⁻ t in B, fE (L.step t (encode S x)) ∂volume ∂(P : Measure X) := by
    rw [show (∫⁻ z, fE z ∂(ν : Measure (X × Bits))) = _ from
      lintegral_window_swap L.step_meas _ (volume_box_ne_zero hr) (volume_box_ne_top _) hfE]
    congr 1
    change (∫⁻ z : X × Bits, _ ∂Measure.map (encode S) (P : Measure X)) = _
    exact lintegral_map (hfE.comp L.step_meas).lintegral_prod_left' (measurable_encode hSm)
  have ha : ENNReal.ofReal (4*R*(δ*R)) * (P : Measure X) H ≤ ∫⁻ x : X,
      ∫⁻ t in B, fE (L.step t (encode S x)) ∂volume ∂(P : Measure X) := by
    rw [← lintegral_indicator_const hm]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ H
    · rw [indicator_of_mem hx, ENNReal.ofReal_mul (by positivity)]
      calc
        _ ≤ ENNReal.ofReal (4*R) * ↑(S x).card := by
          gcongr; exact (ENNReal.ofReal_le_ofReal (hcard x hx)).trans (by simp)
        _ ≤ _ := occupation_area (S x) hR L.Mnonneg
          (fun i hi => L.mbound x i ((L.mem_ids ..).mp (hS x hi)).1)
          (fun i hi => ((L.mem_ids ..).mp (hS x hi)).2)
          _ (fun t _ => by simpa [fE,f,load] using chosen_slab_count L (hS x) t)
    · simp [indicator_of_notMem hx]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hfn)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfn), hLL]
  have hcalc : ENNReal.ofReal (δ*η/(L.M+2)^2) = (volume B)⁻¹ *
      (ENNReal.ofReal (4*R*(δ*R)) * ENNReal.ofReal η) := by
    rw [show volume B = _ from volume_box_of_nonneg hr.le, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (by linarith)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hne : L.M+2 ≠ 0 := by linarith [L.Mnonneg]
    have hnr : R ≠ 0 := by linarith
    field_simp; ring
  rw [hcalc]
  apply mul_le_mul_right
  refine le_trans ?_ ha
  apply mul_le_mul_right
  exact (ENNReal.ofReal_le_ofReal hM).trans (by rw [ofReal_measureReal])

variable [FiniteDimensional k V] [Countable V]

theorem measurable_markedSpan (L : Roster X k V) [MeasurableSpace (Submodule k V)] :
    Measurable (markedSpan L.q : X × Bits → Submodule k V) :=
  measurable_spanOf (q := fun z : X × Bits => L.q z.1) (fun i W => measurable_fst (L.hq i W)) _ fun i =>
    (measurable_pi_apply i |>.comp measurable_snd) (measurableSet_singleton true)

/-- Relative closedness: if every approximate marked span is proper, so is the
limit. Finite-dimensionality is used precisely for the finite rank witness. -/
theorem ae_proper_limit [TopologicalSpace X] [MetrizableSpace X] [BorelSpace X] (L : Roster X k V)
    {p : ℕ → ProbabilityMeasure (X × Bits)} {P : ProbabilityMeasure X} {μ : ProbabilityMeasure (X × Bits)}
    (h : Tendsto p atTop (𝓝 μ)) (hp : ∀ n, (p n).map measurable_fst.aemeasurable = P)
    (hpr : ∀ n, ∀ᵐ z ∂(p n : Measure (X × Bits)), markedSpan (k:=k) L.q z ≠ ⊤) :
    ∀ᵐ z ∂(μ : Measure (X × Bits)), markedSpan (k:=k) L.q z ≠ ⊤ := by
  classical
  let B (F : Finset ℕ) := {x | spanOf k (L.q x) F = ⊤}
  have hB (F : Finset ℕ) : MeasurableSet (B F) := by
    let : MeasurableSpace (Submodule k V) := ⊤
    exact measurable_spanOf L.hq (fun _ => (F : Set ℕ)) (fun _ => MeasurableSet.const _)
      (t := {⊤}) MeasurableSet.of_discrete
  have hz (F : Finset ℕ) (n : ℕ) : (p n : Measure (X × Bits)) ((B F) ×ˢ RelativeStableRoster.allOn F) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr <| (hpr n).mono fun z hz hs => hz ?_
    have sub : ↑F ⊆ {i | z.2 i = true} := by
      change ∀ i ∈ F, z.2 i = true
      simpa [RelativeStableRoster.allOn] using hs.2
    exact top_unique <| (show spanOf k (L.q z.1) F = ⊤ from hs.1) ▸ spanOf_mono _ sub
  filter_upwards [RelativeStableRoster.ae_no_bad_tuple h hp id hB
    (fun F => (Eventually.of_forall (hz F)).frequently)] with z hz
  intro ht
  obtain ⟨F,hF,eq⟩ := finite_span_witness (k:=k) (L.q z.1) {i | z.2 i = true}
  exact hz F (eq.trans ht) hF

/-- For the original graph law, a proper chosen flat remains proper at all
action times; no assumption of continuity on the charts. -/
theorem proper_average (L : Roster X k V) (P : ProbabilityMeasure X) {S : X → Finset ℕ}
    (hSm : Measurable S) (hs : ∀ x, spanOf k (L.q x) (S x) ≠ ⊤) (u : ProbabilityMeasure Plane) :
    ∀ᵐ z ∂(average L.step L.step_meas u (graphLaw P hSm) : Measure (X × Bits)),
      markedSpan (k:=k) L.q z ≠ ⊤ := by
  let : MeasurableSpace (Submodule k V) := ⊤
  let A := {z | markedSpan (k:=k) L.q z ≠ ⊤}
  have hm : MeasurableSet A := measurable_markedSpan L (t := {U | U ≠ ⊤}) MeasurableSet.of_discrete
  refine (ae_average_iff L.step_meas u _ hm).mpr <| ae_of_all _ fun t => ?_
  change ∀ᵐ z ∂Measure.map (encode S) (P : Measure X), L.step t z ∈ A
  refine (ae_map_iff (measurable_encode hSm).aemeasurable
    ((L.step_meas.comp measurable_prodMk_left) hm)).mpr <| ae_of_all _ fun x => ?_
  change markedSpan L.q (L.step t (encode S x)) ≠ ⊤
  rw [L.span_step, span_encode]
  change (L.trans t x) _ ≠ ⊤
  rw [ne_eq, ← (L.trans t x).map_top, (L.trans t x).injective.eq_iff]
  exact hs x

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

/-- If a positive-probability fraction of roots at arbitrarily large scales has
`δ R` active lines in one proper flat, there is a stationary extension of exactly
the given law with positive-intensity marks lying in a proper flat a.s. -/
theorem dust_extension [Nontrivial V] (L : Roster X k V) (P : ProbabilityMeasure X)
    (hpmp : ∀ t, MeasurePreserving (L.base t) (P : Measure X) P)
    (hi : Integrable (fun x => ((L.ids 1 x).card : ℝ)) (P : Measure X))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hR1 : ∀ n, 1 ≤ R n)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (h : ∀ n, η ≤ (P : Measure X).real (heavy (k:=k) L.q (L.ids (R n)) (δ*R n))) :
    ∃ μ : ProbabilityMeasure (X × Bits), μ.map measurable_fst.aemeasurable = P ∧
      (∀ t, MeasurePreserving (L.step t) (μ : Measure (X × Bits)) μ) ∧
      (∀ᵐ z ∂(μ : Measure (X × Bits)), markedSpan (k:=k) L.q z ≠ ⊤) ∧
      δ*η/(L.M+2)^2 ≤ ∫ z, load (L.ids 1) z ∂(μ : Measure (X × Bits)) := by
  classical
  choose S hm hS hcard using fun n : ℕ => exists_roster_choice (τ := δ*R n) L.hq (L.hids (R n))
  let p n := graphLaw P (hm n)
  let C := L.M+2
  have hC : 0 < C := by dsimp [C]; linarith [L.Mnonneg]
  have hr n : 0 < R n := lt_of_lt_of_le zero_lt_one (hR1 n)
  let ν n := average L.step L.step_meas (boxLaw (C*R n) (mul_pos hC (hr n))) (p n)
  have hπ n : (ν n).map measurable_fst.aemeasurable = P := map_fst_average_of_projects L.step_meas _
    (fst_graph P (hm n)) hpmp (fun _ _ => rfl)
  obtain ⟨μ,s,-,ht,hμ,hact⟩ := exists_box_subseq_invariant L.step_meas L.step_add P
    (fun g => ae_of_all _ (L.step_fiber g)) p (fun n => fst_graph P (hm n)) hpmp
    (fun _ _ => rfl) hC hR hr
  have hl := tendsto_integral_of_fiber_continuous ht (fun n => hπ (s n)) (f := load (L.ids 1))
    (fun c => ((measurable_load (L.hids 1)).comp measurable_prodMk_right).aemeasurable)
    (ae_of_all _ (fiber_load (L.ids 1))) hi (ae_of_all _ fun x c => integral_load_dom (L.ids 1) (x,c))
  refine ⟨μ,hμ,hact,ae_proper_limit L ht (fun n => hπ (s n)) (fun n =>
    proper_average L P (hm (s n)) (fun x => (hS _ x).2) _), ge_of_tendsto hl ?_⟩
  exact Eventually.of_forall fun n => mean_load_ge L hpmp hi (hR1 _) hδ hη (hm _) (fun x => (hS _ x).1)
    (measurableSet_heavy L.hq (L.hids _)) (h _) (hcard _)

omit [FiniteDimensional k V] [Countable V] [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
/-- Inactive dummy rays are excluded from the intensity count. -/
theorem positive_nz (L : Roster X k V) (μ : ProbabilityMeasure (X × Bits))
    (hpos : 0 < ∫ z, load (L.ids 1) z ∂(μ : Measure (X × Bits))) :
    0 < (μ : Measure (X × Bits)) {z | markedSpan (k:=k) L.q z ≠ ⊥} := by
  by_contra! hn
  replace hn := measure_eq_zero_iff_ae_notMem.mp (bot_unique hn)
  have hz : load (L.ids 1) =ᵐ[(μ : Measure (X × Bits))] 0 := by
    filter_upwards [hn] with z hz
    have heq : markedSpan (k:=k) L.q z = ⊥ := by simpa using hz
    have hno : ((L.ids 1 z.1).filter (fun i => z.2 i = true)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      have hh : L.q z.1 i ∈ markedSpan (k:=k) L.q z := mem_spanOf _ hi'
      rw [heq, Submodule.mem_bot] at hh
      exact ((L.mem_ids ..).mp hi).1 hh
    simp [load, loadNat, hno]
  rw [integral_congr_ae hz] at hpos
  simp at hpos

variable [MeasurableSpace (Submodule k V)] [MeasurableSingletonClass (Submodule k V)]

/-- Transport of a candidate quotient-kernel in the original chart bundle. -/
def flatStep (L : Roster X k V) (t : Plane) (z : X × Submodule k V) : X × Submodule k V :=
  (L.base t z.1, L.trans t z.1 z.2)

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
theorem measurable_flatStep (L : Roster X k V) (t : Plane)
    (hT : ∀ W, Measurable (fun x => L.trans t x W)) : Measurable (flatStep L t) := by
  let : Countable (Submodule k V) := countable_flat
  exact ((L.hbase.comp measurable_prodMk_left).comp measurable_fst).prodMk
    (measurable_from_prod_countable_left hT)

/-- The extension can be reported directly as an invariant probability on the
space of actual field-linear subspaces, not merely on auxiliary bits. This makes
the minimal-quotient hypothesis independent of choices of extension universes. -/
theorem flat_extension [Nontrivial V] (L : Roster X k V) (P : ProbabilityMeasure X)
    (hpmp : ∀ t, MeasurePreserving (L.base t) (P : Measure X) P)
    (hi : Integrable (fun x => ((L.ids 1 x).card : ℝ)) (P : Measure X))
    (hT : ∀ t W, Measurable (fun x => L.trans t x W))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hR1 : ∀ n, 1 ≤ R n)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (h : ∀ n, η ≤ (P : Measure X).real (heavy (k:=k) L.q (L.ids (R n)) (δ*R n))) :
    ∃ ν : ProbabilityMeasure (X × Submodule k V), ν.map measurable_fst.aemeasurable = P ∧
      (∀ t, MeasurePreserving (flatStep L t) (ν : Measure (X × Submodule k V)) ν) ∧
      (∀ᵐ z ∂(ν : Measure (X × Submodule k V)), z.2 ≠ ⊤) ∧
      0 < (ν : Measure (X × Submodule k V)) {z | z.2 ≠ ⊥} := by
  obtain ⟨μ,hP,hact,hpr,hpos⟩ := dust_extension L P hpmp hi hR hR1 hδ hη h
  let f (z : X × Bits) := (z.1, markedSpan (k:=k) L.q z)
  have hf : Measurable f := measurable_fst.prodMk (measurable_markedSpan L)
  let ν := μ.map hf.aemeasurable
  have hmp : MeasurePreserving f (μ : Measure (X × Bits)) (ν : Measure (X × Submodule k V)) := ⟨hf, rfl⟩
  refine ⟨ν, ?_, fun t => hmp.of_semiconj (hact t) (fun z => Prod.ext rfl (L.span_step t z))
    (measurable_flatStep L t (hT t)), ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    change Measure.map _ (Measure.map f (μ : Measure (X × Bits))) = _
    rw [Measure.map_map measurable_fst hf]
    exact congrArg ProbabilityMeasure.toMeasure hP
  · exact (ae_map_iff hf.aemeasurable ((measurable_snd (measurableSet_singleton _)).compl)).mpr hpr
  · change 0 < Measure.map f _ _
    rw [Measure.map_apply hf (s := {z | z.2 ≠ ⊥}) ((measurable_snd (measurableSet_singleton _)).compl)]
    exact positive_nz L μ ((by have := L.Mnonneg; positivity : 0 < δ*η/(L.M+2)^2).trans_le hpos)

/-- Proper-flat dust vanishes in probability, at every real radius tending to
infinity, on a chart admitting no stationary nonzero proper quotient kernel.
Only finite mean at width one is needed; no UI or ergodicity in the base assumed. -/
theorem proper_dust [Nontrivial V] (L : Roster X k V) (P : ProbabilityMeasure X)
    (hpmp : ∀ t, MeasurePreserving (L.base t) (P : Measure X) P)
    (hi : Integrable (fun x => ((L.ids 1 x).card : ℝ)) (P : Measure X))
    (hT : ∀ t W, Measurable (fun x => L.trans t x W))
    (hmin : ∀ ν : ProbabilityMeasure (X × Submodule k V), ν.map measurable_fst.aemeasurable = P →
      (∀ t, MeasurePreserving (flatStep L t) (ν : Measure (X × Submodule k V)) ν) →
      (∀ᵐ z ∂(ν : Measure (X × Submodule k V)), z.2 ≠ ⊤) →
      (ν : Measure (X × Submodule k V)) {z | z.2 ≠ ⊥} = 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => (P : Measure X).real (heavy (k:=k) L.q (L.ids R) (δ*R))) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (by positivity), ?_⟩
  intro η hη
  by_contra! hb
  rw [frequently_atTop] at hb
  choose R hR h using fun n : ℕ => hb (n+1)
  have hg : Tendsto R atTop atTop := tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ n + 1 by linarith).trans (hR n))
    tendsto_natCast_atTop_atTop
  obtain ⟨ν,hν,hact,hpr,hpos⟩ := flat_extension L P hpmp hi hT hg (fun n => by linarith [Nat.cast_nonneg (α:=ℝ) n, hR n]) hδ hη h
  rw [hmin ν hν hact hpr] at hpos; exact hpos.false

end E101Flat
