import Submission.Bridge.Defs
import Submission.Bridge.Paint

/-!
# Reversing a random unit edge and painting an open set

Lebesgue translation invariance and symmetry of the step law let us transfer
an a.e. statement about a directed edge to the reversed edge. On the halo of
an open set, the chance of stepping into the set is strictly positive. Together
these facts transfer zeros to halos, protect conull pins, and verify the
missing-color tests at **both** endpoints of an edge before applying `BPmin.paint_edge`.
-/

namespace HNBridge

open MeasureTheory Set Filter
open scoped Topology

variable {μ : Measure ℂ} {W P : Set ℂ} {c alt : ℂ → Fin 5} {i : Fin 5}

/-- Reverse the orientation without changing the product law on (base, step). -/
theorem measurePreserving_reverseStep (L : StepLaw μ) :
    MeasurePreserving (fun p : ℂ × ℂ ↦ (p.1 + p.2, -p.2))
      ((volume : Measure ℂ).prod μ) ((volume : Measure ℂ).prod μ) := by
  have := L.prob
  exact ((MeasurePreserving.id volume).prod L.negpres).comp (measurePreserving_add_prod volume μ)

/-- A measurable relation which holds a.e. on ordered endpoints also holds
in the opposite orientation, with the same nested a.e. quantifiers. -/
theorem ae_step_reverse (L : StepLaw μ) {R : ℂ → ℂ → Prop}
    (hR : MeasurableSet {p : ℂ × ℂ | R p.1 p.2})
    (h : ∀ᵐ x ∂volume, ∀ᵐ d ∂μ, R x (x + d)) :
    ∀ᵐ x ∂volume, ∀ᵐ d ∂μ, R (x + d) x := by
  have := L.prob
  have hm : MeasurableSet {p : ℂ × ℂ | R p.1 (p.1 + p.2)} :=
    (measurable_fst.prodMk (measurable_fst.add measurable_snd)) hR
  have hp : ∀ᵐ p ∂(volume : Measure ℂ).prod μ, R p.1 (p.1 + p.2) :=
    (Measure.ae_prod_iff_ae_ae hm).2 h
  have hr : ∀ᵐ p ∂(volume : Measure ℂ).prod μ, R (p.1 + p.2) ((p.1 + p.2) + -p.2) :=
    (measurePreserving_reverseStep L).quasiMeasurePreserving.ae hp
  exact Measure.ae_ae_of_ae_prod (by simpa using hr :
    ∀ᵐ p ∂(volume : Measure ℂ).prod μ, R (p.1 + p.2) p.1)

/-- Halo membership, phrased in base/step coordinates. -/
theorem mem_halo_iff_exists_step {x : ℂ} :
    x ∈ halo W ↔ ∃ d : ℂ, ‖d‖ = 1 ∧ x + d ∈ W := by
  constructor
  · rintro ⟨y, hy, hn⟩
    exact ⟨y - x, hn, by simpa using hy⟩
  · rintro ⟨d, hn, hy⟩
    exact ⟨x + d, hy, by simpa using hn⟩

theorem isOpen_halo (hW : IsOpen W) : IsOpen (halo W) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨d, hd, hxd⟩ := mem_halo_iff_exists_step.1 hx
  have hU : IsOpen ((fun y : ℂ ↦ y + d) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  exact mem_of_superset (hU.mem_nhds hxd) fun y hy ↦ mem_halo_iff_exists_step.2 ⟨d, hd, hy⟩

/-- A unit direction into an open set has an open neighborhood of good steps,
of positive step measure by full unit-circle support. -/
theorem measure_step_into_open_pos (L : StepLaw μ) (hW : IsOpen W) {x : ℂ} (hx : x ∈ halo W) :
    0 < μ {d : ℂ | x + d ∈ W} := by
  obtain ⟨d, hd, hxd⟩ := mem_halo_iff_exists_step.1 hx
  have hU : IsOpen ((fun u : ℂ ↦ x + u) ⁻¹' W) := hW.preimage (continuous_const.add continuous_id)
  exact (Measure.mem_support_iff_forall d).1 (L.support_unit d hd) _ (hU.mem_nhds hxd)

/-- An a.e. constraint on the endpoints reached from `W` holds volume-a.e.
on the whole halo. No exceptional point or direction is asserted to be good. -/
theorem ae_on_halo_of_ae_step (L : StepLaw μ) (hW : IsOpen W) {q : ℂ → Prop}
    (hq : MeasurableSet {x | q x})
    (h : ∀ᵐ x ∂volume, x ∈ W → ∀ᵐ d ∂μ, q (x + d)) :
    ∀ᵐ x ∂volume, x ∈ halo W → q x := by
  have hm : MeasurableSet {p : ℂ × ℂ | p.1 ∈ W → q p.2} :=
    (measurable_fst hW.measurableSet).imp (measurable_snd hq)
  have hr := ae_step_reverse (R := fun x y ↦ x ∈ W → q y) L hm
    (h.mono fun _ hx ↦ eventually_imp_distrib_left.2 hx)
  filter_upwards [hr] with x hx hN
  have hf : ∃ᵐ d ∂μ, x + d ∈ W := frequently_ae_iff.2 (measure_step_into_open_pos L hW hN).ne'
  obtain ⟨d, hd, hq'⟩ := (hf.and_eventually hx).exists
  exact hq' hd

/-- Zero average of a Borel `[0,1]`-valued function is equivalent to zero
at almost every translated step. The bound is used for Bochner integrability. -/
theorem avg_eq_zero_iff (L : StepLaw μ) {g : ℂ → ℝ} (hg : Measurable g)
    (hg₀ : ∀ z, 0 ≤ g z) (hg₁ : ∀ z, g z ≤ 1) (x : ℂ) :
    avg μ g x = 0 ↔ ∀ᵐ d ∂μ, g (x + d) = 0 := by
  have := L.prob
  have hm : Measurable (fun d ↦ g (x + d)) := hg.comp (measurable_const.add measurable_id)
  have hi : Integrable (fun d ↦ g (x + d)) μ :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun d ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hg₀ _)] using hg₁ (x + d))
  exact integral_eq_zero_iff_of_nonneg (fun d ↦ hg₀ (x + d)) hi

/-- Vanishing of `Tg` a.e. on an open set transfers to vanishing of `g`
a.e. on its halo. -/
theorem ae_zero_on_halo_of_ae (L : StepLaw μ) (hW : IsOpen W) {g : ℂ → ℝ} (hg : Measurable g)
    (hg₀ : ∀ z, 0 ≤ g z) (hg₁ : ∀ z, g z ≤ 1)
    (hzero : ∀ᵐ x ∂volume, x ∈ W → avg μ g x = 0) :
    ∀ᵐ x ∂volume, x ∈ halo W → g x = 0 :=
  ae_on_halo_of_ae_step L hW (measurableSet_eq_fun hg measurable_const) <|
    hzero.mono fun x hx hW' ↦ (avg_eq_zero_iff L hg hg₀ hg₁ x).1 (hx hW')

/-- Pointwise-on-`W` form, for instance when `g` is the minimum alternative degree. -/
theorem ae_zero_on_halo (L : StepLaw μ) (hW : IsOpen W) {g : ℂ → ℝ} (hg : Measurable g)
    (hg₀ : ∀ z, 0 ≤ g z) (hg₁ : ∀ z, g z ≤ 1) (hzero : ∀ x ∈ W, avg μ g x = 0) :
    ∀ᵐ x ∂volume, x ∈ halo W → g x = 0 :=
  ae_zero_on_halo_of_ae L hW hg hg₀ hg₁ (.of_forall hzero)

/-- If `g` is attained by an alternative degree at each point (e.g. the least
such degree), choose a single **Borel** alternative. Its old degree is zero
a.e. on the halo as soon as `Tg = 0` on `W`. -/
theorem exists_alt_on_halo_of_avg_zero (L : StepLaw μ) (hW : IsOpen W) (hc : Measurable c)
    (i : Fin 5) {g : ℂ → ℝ} (hg : Measurable g) (hg₀ : ∀ z, 0 ≤ g z) (hg₁ : ∀ z, g z ≤ 1)
    (hatt : ∀ x, ∃ j : Fin 5, j ≠ i ∧ avg μ (fun z ↦ if c z = j then (1 : ℝ) else 0) x = g x)
    (hzero : ∀ x ∈ W, avg μ g x = 0) :
    ∃ alt : ℂ → Fin 5, Measurable alt ∧ (∀ x, alt x ≠ i) ∧
      ∀ᵐ x ∂volume, x ∈ halo W → avg μ (fun z ↦ if c z = alt x then (1 : ℝ) else 0) x = 0 := by
  classical
  have := L.prob
  let D (j : Fin 5) := avg μ (fun z ↦ if c z = j then (1 : ℝ) else 0)
  have hD (j : Fin 5) : Measurable (D j) := by
    have hm : Measurable (fun z ↦ if c z = j then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const measurable_const
    exact (hm.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  let label := Fin.ofNat 5
  let Q (x : ℂ) (k : ℕ) := label k ≠ i ∧ D (label k) x = g x
  have hQ (k : ℕ) : MeasurableSet {x | Q x k} :=
    (MeasurableSet.const (label k ≠ i)).inter (measurableSet_eq_fun (hD (label k)) hg)
  have hex (x : ℂ) : ∃ k, Q x k := by
    obtain ⟨j, hji, hj⟩ := hatt x
    exact ⟨j.val, by simpa [Q, D, label] using And.intro hji hj⟩
  let alt (x : ℂ) := label (Nat.find (hex x))
  have hspec (x : ℂ) : alt x ≠ i ∧ D (alt x) x = g x := Nat.find_spec (hex x)
  refine ⟨alt, (measurable_of_countable label).comp (measurable_find hex hQ),
    fun x ↦ (hspec x).1, ?_⟩
  filter_upwards [ae_zero_on_halo L hW hg hg₀ hg₁ hzero] with x hx hN
  exact (hspec x).2.trans (hx hN)

/-- A conull monochromatic open pin excludes that color a.e. on its halo. -/
theorem ae_ne_on_halo_pin (L : StepLaw μ) (hP : IsOpen P) (hc : Measurable c)
    (hleg : AELegal μ c) (hpin : ∀ᵐ x ∂volume, x ∈ P → c x = i) :
    ∀ᵐ x ∂volume, x ∈ halo P → c x ≠ i := by
  apply ae_on_halo_of_ae_step L hP (measurableSet_eq_fun hc measurable_const).compl
  filter_upwards [hleg, hpin] with x hx hpin' hP'
  exact hx.mono fun d hd he ↦ hd ((hpin' hP').trans he.symm)

/-- The essential support of the pinned color is literally disjoint from
the halo, not just disjoint modulo null sets. -/
theorem disjoint_halo_pin_support (L : StepLaw μ) (hP : IsOpen P) (hc : Measurable c)
    (hleg : AELegal μ c) (hpin : ∀ᵐ x ∂volume, x ∈ P → c x = i) :
    Disjoint (halo P) ((volume.restrict {z | c z = i}).support) := by
  have hz : (volume.restrict {z | c z = i}) (halo P) = 0 := by
    rw [Measure.restrict_apply (isOpen_halo hP).measurableSet, measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_ne_on_halo_pin L hP hc hleg hpin] with x hx h
    exact hx h.1 h.2
  exact Set.disjoint_left.2 (Measure.subset_compl_support_of_isOpen (isOpen_halo hP) hz)

/-- An open conull pin is pointwise unit-independent. -/
theorem pin_independent (L : StepLaw μ) (hP : IsOpen P) (hc : Measurable c)
    (hleg : AELegal μ c) (hpin : ∀ᵐ x ∂volume, x ∈ P → c x = i)
    {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) : dist x y ≠ 1 := by
  intro hxy
  have hN : x ∈ halo P := ⟨y, hy, (dist_eq_norm y x) ▸ (dist_comm y x).trans hxy⟩
  have hz : volume (P ∩ halo P) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hpin, ae_ne_on_halo_pin L hP hc hleg hpin] with z hcol hne h
    exact hne h.2 (hcol h.1)
  exact (hP.inter (isOpen_halo hP)).measure_ne_zero volume ⟨x, hx, hN⟩ hz

/-- A patch inside the essential support cannot reach the old same-color pin. -/
theorem disjoint_pin_halo_of_subset_support (L : StepLaw μ) (hP : IsOpen P) (hc : Measurable c)
    (hleg : AELegal μ c) (hpin : ∀ᵐ x ∂volume, x ∈ P → c x = i)
    (hsub : W ⊆ (volume.restrict {z | c z = i}).support) : Disjoint P (halo W) := by
  refine Set.disjoint_left.2 ?_
  rintro x hx ⟨y, hy, hxy⟩
  have hyN : y ∈ halo P := ⟨x, hx, (norm_sub_rev x y).trans hxy⟩
  exact Set.disjoint_left.1 (disjoint_halo_pin_support L hP hc hleg hpin) hyN (hsub hy)

/-- The degree of an old color is zero iff almost no step reaches that color. -/
theorem avg_color_eq_zero_iff (L : StepLaw μ) (hc : Measurable c) (j : Fin 5) (x : ℂ) :
    avg μ (fun z ↦ if c z = j then (1 : ℝ) else 0) x = 0 ↔ ∀ᵐ d ∂μ, j ≠ c (x + d) := by
  have hm : Measurable (fun z ↦ if c z = j then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const measurable_const
  rw [avg_eq_zero_iff L hm (fun z ↦ by split_ifs <;> simp) (fun z ↦ by split_ifs <;> simp)]
  exact eventually_congr (.of_forall fun d ↦ by
    by_cases h : c (x + d) = j <;> simp [h, Ne.symm])

/-- The simultaneous paint, including the conditional change on the halo, is Borel. -/
theorem measurable_paint (i : Fin 5) (hW : IsOpen W) (hc : Measurable c) (halt : Measurable alt) :
    Measurable (BPmin.paint W (halo W) i c alt) := by
  classical
  unfold BPmin.paint
  exact Measurable.ite hW.measurableSet measurable_const
    (Measurable.ite ((isOpen_halo hW).measurableSet.inter (measurableSet_eq_fun hc measurable_const))
      halt hc)

/-- Repainting only old `i` sites on the halo with an absent alternative
preserves almost-everywhere legality. The missing-color test is assumed for
just one orientation and only on the sites that can actually change. -/
theorem aeLegal_paint (L : StepLaw μ) (hW : IsOpen W) (hsep : Disjoint W (halo W))
    (hc : Measurable c) (hleg : AELegal μ c) (halt : Measurable alt) (hne : ∀ x, alt x ≠ i)
    (hmiss : ∀ᵐ x ∂volume, x ∈ halo W → c x = i →
      avg μ (fun z ↦ if c z = alt x then (1 : ℝ) else 0) x = 0) :
    AELegal μ (BPmin.paint W (halo W) i c alt) := by
  let S := halo W ∩ {x | c x = i}
  have hS : MeasurableSet S :=
    (isOpen_halo hW).measurableSet.inter (measurableSet_eq_fun hc measurable_const)
  have hforward : ∀ᵐ x ∂volume, ∀ᵐ d ∂μ, x ∈ S → alt x ≠ c (x + d) := by
    filter_upwards [hmiss] with x hx
    exact eventually_imp_distrib_left.2 fun h ↦ (avg_color_eq_zero_iff L hc (alt x) x).1 (hx h.1 h.2)
  have hm : MeasurableSet {p : ℂ × ℂ | p.1 ∈ S → alt p.1 ≠ c p.2} :=
    (measurable_fst hS).imp (measurableSet_eq_fun (halt.comp measurable_fst)
      (hc.comp measurable_snd)).compl
  have hreverse := ae_step_reverse (R := fun x y ↦ x ∈ S → alt x ≠ c y) L hm hforward
  filter_upwards [hleg, hforward, hreverse] with x he hfrom hto
  filter_upwards [he, hfrom, hto, L.on_unit] with d hold hx hy hu
  refine BPmin.paint_edge i c alt x (x + d) hsep ?_ ?_ hold ?_ ?_
  · intro hw
    exact ⟨x, hw, by simpa using hu⟩
  · intro hw
    exact ⟨x + d, hw, by simpa using hu⟩
  · exact fun hN hi ↦ ⟨hne x, hx ⟨hN, hi⟩⟩
  · exact fun hN hi ↦ ⟨hne (x + d), hy ⟨hN, hi⟩⟩

end HNBridge
