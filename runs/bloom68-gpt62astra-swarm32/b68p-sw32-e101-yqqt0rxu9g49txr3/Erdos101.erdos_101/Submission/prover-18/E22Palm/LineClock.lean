import Submission.E22Palm.EventFrame

/-! # The common line clock, including arbitrary dummy names

On the active state space it is literally `Observers.lineTime`. On the whole named product
it is extended by the identity on dummies, which have no line-root mass.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Classical

namespace Erdos101.LinePalm.EventFrame
variable {Ω I J : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace J]
    [Countable I] [Countable J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {μ : Measure Ω} [SFinite μ] {A : Observers Ω μ} {Q : Roster A I} {P : Roster A J}
    (D : EventFrame A Q P)

abbrev activeLaw : D.lines.obs.LineLaw (D.m ∘ Subtype.val) (D.b ∘ Subtype.val) :=
  ⟨fun n k x => D.slope n k x x.property, fun n k x => D.intercept n k x x.property⟩

abbrev activeClock (n : ℤ) := D.lines.obs.lineTime D.activeLaw
  (D.m_meas.comp measurable_subtype_coe) (D.b_meas.comp measurable_subtype_coe) n

abbrev activeRoot := D.lines.law.restrict (strip (D.b ∘ Subtype.val))

theorem root_coe_preserving : MeasurePreserving ((↑) : D.lines.carrier → Ω × I) D.activeRoot D.ρ :=
  D.lines.coe_preserving.restrict_preimage (measurableSet_strip D.b_meas)

theorem activeClock_preserving (n : ℤ) : MeasurePreserving (D.activeClock n) D.activeRoot D.activeRoot :=
  D.lines.obs.lineTime_preserving D.activeLaw (D.m_meas.comp measurable_subtype_coe)
    (D.b_meas.comp measurable_subtype_coe) n

/-- The common clock on the ambient named product, inactive extension chosen to be `id`. -/
def tick (n : ℤ) : (Ω × I) → Ω × I :=
  D.lines.carrier.piecewise ((labelled A Q).step D.m D.b n) id

theorem measurable_tick (n) : Measurable (D.tick n) :=
  ((labelled A Q).measurable_step D.m_meas D.b_meas n).piecewise D.lines.meas measurable_id

theorem tick_active (n l) (hl : l ∈ D.lines.carrier) :
    D.tick n l = (labelled A Q).step D.m D.b n l := piecewise_eq_of_mem _ _ _ hl

theorem tick_coe (n) (x : D.lines.carrier) : D.tick n x = D.activeClock n x :=
  D.tick_active n _ x.property

theorem tick_add (n j l) : D.tick n (D.tick j l) = D.tick (n+j) l := by
  by_cases hl : l ∈ D.lines.carrier
  · let x : D.lines.carrier := ⟨l,hl⟩
    change D.tick n (D.tick j x) = D.tick (n+j) x
    rw [D.tick_coe, D.tick_coe, D.tick_coe]
    exact congrArg Subtype.val (D.lines.obs.step_add D.activeLaw n j x)
  · have h (u : ℤ) : D.tick u l = l := piecewise_eq_of_notMem _ _ _ hl
    rw [h, h, h]

theorem tick_zero (l) : D.tick 0 l = l := by
  by_cases hl : l ∈ D.lines.carrier
  · rw [D.tick_active _ _ hl, Observers.step_zero]
  · simp only [tick, piecewise_eq_of_notMem _ _ _ hl, id_eq]

def clock (n : ℤ) : (Ω × I) ≃ᵐ (Ω × I) where
  toFun := D.tick n
  invFun := D.tick (-n)
  left_inv x := by rw [D.tick_add, neg_add_cancel, D.tick_zero]
  right_inv x := by rw [D.tick_add, add_neg_cancel, D.tick_zero]
  measurable_toFun := D.measurable_tick n
  measurable_invFun := D.measurable_tick (-n)

theorem clock_preserving (n : ℤ) : MeasurePreserving (D.clock n) D.ρ D.ρ := by
  let v := (Subtype.val : D.lines.carrier → Ω × I)
  have eq : D.clock n ∘ v = v ∘ D.activeClock n := funext (D.tick_coe n)
  refine ⟨(D.clock n).measurable, ?_⟩
  calc D.ρ.map (D.clock n) = (D.activeRoot.map v).map (D.clock n) := by rw [D.root_coe_preserving.map_eq]
       _ = D.activeRoot.map (v ∘ D.activeClock n) := by rw [Measure.map_map (D.clock n).measurable measurable_subtype_coe, eq]
       _ = D.ρ := (D.root_coe_preserving.comp (D.activeClock_preserving n)).map_eq

/-- With no dummy lines this is exactly the ambient `lineTime` of all four slots. -/
theorem clock_eq_lineTime (hL : D.lines.carrier = univ) (h : (labelled A Q).LineLaw D.m D.b) (n) :
    D.clock n = (labelled A Q).lineTime h D.m_meas D.b_meas n := by
  ext1
  funext l
  exact D.tick_active n l (hL.symm ▸ mem_univ l)

theorem wrap_shift (n k l) (hl : l ∈ D.lines.carrier) :
    (labelled A Q).wrap D.b ((labelled A Q).shift n k l) =
      D.tick n ((labelled A Q).wrap D.b l) := by
  have hw : (labelled A Q).wrap D.b l ∈ D.lines.carrier := (D.lines.cov ..).mpr hl
  rw [D.tick_active n _ hw]
  simp only [Observers.step, Observers.wrap, D.intercept _ _ l hl, D.slope _ _ l hl, Observers.add,
    Int.cast_zero, zero_mul, add_zero, zero_add, Int.floor_sub_intCast, sub_self, sub_zero,
    sub_add_cancel]
  rw [show D.b l - (⌊D.b l⌋ : ℝ) + (n : ℝ)*D.m l = D.b l+n*D.m l-⌊D.b l⌋ by ring,
    Int.floor_sub_intCast, sub_add_cancel]

theorem tick_mem_iff {B : Set (Ω × I)} (hi : D.clock 1 ⁻¹' B = B) (n : ℤ) (l) :
    D.tick n l ∈ B ↔ l ∈ B := by
  have h1 (w : Ω × I) : D.tick 1 w ∈ B ↔ w ∈ B := Set.ext_iff.mp hi w
  induction n using Int.induction_on with
  | zero => rw [D.tick_zero]
  | succ n ih => simpa only [D.tick_add, add_comm (1 : ℤ)] using (h1 (D.tick n l)).trans ih
  | pred n ih =>
    have hm := (h1 (D.tick (-(n:ℤ)-1) l)).symm
    simp only [D.tick_add, show (1 : ℤ) + (-(n : ℤ)-1) = -n by omega] at hm
    exact hm.trans ih

/-- A clock-invariant root test gives an exactly invariant mask on *all* ordinary names. -/
theorem fill_shift {B : Set (Ω × I)} (hi : D.clock 1 ⁻¹' B = B) (n k l) :
    (labelled A Q).shift n k l ∈ D.fill B ↔ l ∈ D.fill B := by
  by_cases hl : l ∈ D.lines.carrier
  · simp only [fill, mem_inter_iff, mem_preimage, D.lines.cov, D.wrap_shift n k l hl, D.tick_mem_iff hi]
  · simp only [fill, mem_inter_iff, D.lines.cov, hl, false_and]

/-- Lift any vertically invariant Palm assertion to every actual active line of a.e. sample. -/
theorem ae_all_active {p : Ω × I → Prop} (hv : ∀ k l, l ∈ D.lines.carrier →
    (p ((labelled A Q).shift 0 k l) ↔ p l)) (hr : ∀ᵐ l ∂D.ρ, p l) :
    ∀ᵐ ω ∂μ, ∀ i, (ω,i) ∈ D.lines.carrier → p (ω,i) := by
  have hrs := D.root_coe_preserving.quasiMeasurePreserving.ae hr
  have h := D.lines.obs.ae_from_strip (D.b_meas.comp measurable_subtype_coe)
    (D.lines.obs.vert_intercept D.activeLaw) (fun k x => hv k x x.property) hrs
  have h' := (ae_restrict_iff_subtype D.lines.meas).mpr h
  simpa only [Measure.ae_count_iff] using Measure.ae_ae_of_ae_prod ((ae_restrict_iff' D.lines.meas).mp h')

end Erdos101.LinePalm.EventFrame
