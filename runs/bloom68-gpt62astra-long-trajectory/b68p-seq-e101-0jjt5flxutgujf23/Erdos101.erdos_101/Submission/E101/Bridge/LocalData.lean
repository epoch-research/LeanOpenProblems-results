import Submission.E101.Bridge.LocalChart
import Submission.E101.Bridge.LocalBill
import Submission.E101.Bridge.LocalRates

/-! # Fixed-side finite local data for either pass

Choose `a,B` once. Given *any* positive tolerances, all sufficiently large
sides work. At a side, trim the actual countable full-list mark. None of the
menu, its field of definition, the halo or a reference seed is used in the
rate choices. `bill_rate` is uniform over events and is applied **after**
trimming; it is a first-moment estimate for the ordered pair bill. -/
namespace E101.Bridge.Local
open Camera Weld Arithmetic Process MeasureTheory Filter Finset Stationary
open scoped Classical ENNReal Topology
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] (L : Law k μ gap X m)

structure Data (L : Law k μ gap X m) (A a B ε β : ℝ) (s : ℕ) where
  hs : 0 < s
  hA : 2 ≤ A
  b : ℕ
  b_eq : b = ⌊ε*s⌋₊
  few : (b:ℝ) ≤ ε*s
  menu : Finset (ListMark k m)
  broad : (listCatalogue menu).Broad b
  pass : Set Ω
  measurable_pass : MeasurableSet pass
  regular : ∀ z ∈ pass, Valid gap (X z) ∧ LocallyFinite (X z) ∧ Geometry (X z) (L.view z)
  member : ∀ z ∈ pass, rootKey L A s z ∈ menu
  realized : ∀ t ∈ menu, ∃ z ∈ pass, rootKey L A s z = t
  width : ∀ z ∈ pass, ((strip (A*s) (X z)).card:ℝ) ≤ B*s
  density : ∀ z ∈ pass, 2*a*s^2 ≤ ((rows s (0,0) (X z)).card:ℝ)
  integrable : Integrable (fun z => bill s (0,0) (X z)) μ
  badCost : ∫ z in passᶜ, bill s (0,0) (X z) ∂μ ≤ β
  reroot : ∀ᵐ z ∂μ, ∀ u, pairMass s u (X z) = pairMass s (0,0) (X (corner s u +ᵥ z)) ∧ pairMass s u (X z) < ∞
  largeStrip : ∀ γ > (0:ℝ), ∀ᶠ n : ℕ in atTop, μ.real {z | B*n < ((strip (A*n) (X z)).card:ℝ)} < γ

variable [MeasurableConstVAdd Cell Ω]

/-- The order of the dependent choices is part of the conclusion. In
particular polylogarithmic or tolerance-dependent width rates do not suffice. -/
theorem exists_data (hg : 0 < gap) (hb : Breadth.Broad (Breadth.ofChart L) (m-1)) {A : ℝ} (hA : 2 ≤ A) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ β > (0:ℝ), ∀ᶠ s : ℕ in atTop, Nonempty (Data L A a B ε β s) := by
  let D := L.drawing
  obtain ⟨P,allP⟩ := full_speedPorts D hg
  let M := P.staticMarks D allP
  obtain ⟨a,ha,den⟩ := density_rate D
  obtain ⟨B,hB,wid⟩ := width_rate D M A (by linarith)
  obtain ⟨c,hc,rate⟩ := bill_rate D M
  refine ⟨a,ha,B,hB,fun ε hε β hβ => ?_⟩
  have pc : 0 < c := by linarith
  let γ := β/(8*c)
  have hγ : 0 < γ := div_pos hβ (by positivity)
  filter_upwards [den γ hγ,wid γ hγ,hb (A+1) ε γ (by linarith) hε hγ,rate (β/2) (half_pos hβ),eventually_ge_atTop 1]
    with s hd hw hh hrate hs
  let W := {z | B*s < ((strip (A*s) (X z)).card:ℝ)}
  let R := {z | ((rows s (0,0) (X z)).card:ℝ) < 2*a*s^2}
  let H := Breadth.Heavy (Breadth.ofChart L) univ ((A+1)*s) (ε*s) (m-1)
  let K := rootKey L A s
  have mW : MeasurableSet W := measurableSet_lt measurable_const ((measurable_of_countable (fun U : Finset Flag => (U.card:ℝ))).comp ((measurable_strip _).comp D.measurable))
  have mR : MeasurableSet R := measurableSet_lt ((measurable_of_countable (fun U : Finset Cell => (U.card:ℝ))).comp ((measurable_rows _ _).comp D.measurable)) measurable_const
  have mH : MeasurableSet H := Breadth.measurableSet_heavy ..
  obtain ⟨T,hT⟩ := trim_catalogue K (measurable_fiber L A s) (integrable_const (μ := μ) (1:ℝ)) hγ
  let out := {z | K z ∉ T}
  have mo : MeasurableSet out := (measurable_rootKey L A s) (t := (T:Set (ListMark k m))ᶜ) trivial
  have po : μ.real out < γ := by simpa only [setIntegral_const,smul_eq_mul,mul_one] using hT
  -- Remove a Borel null superset of the exceptional locus. In particular
  -- every menu entry has an actual *valid, locally finite* realizing root.
  have regular : ∀ᵐ z ∂μ, Valid gap (X z) ∧ LocallyFinite (X z) ∧ Geometry (X z) (L.view z) :=
    D.valid.and (D.locallyFinite.and L.geometry)
  obtain ⟨junk,subJ,mJ,pJ⟩ := exists_measurable_superset_of_null (ae_iff.mp regular)
  let tail := out ∪ junk
  have pt : μ.real tail < γ := by
    have pj : μ.real junk = 0 := by rw [measureReal_def,pJ,ENNReal.toReal_zero]
    exact (measureReal_union_le (μ := μ) out junk).trans_lt (by linarith)
  let fail := ((W ∪ R) ∪ H) ∪ tail
  have mf : MeasurableSet fail := ((mW.union mR).union mH).union (mo.union mJ)
  let menu := T.filter (fun t => ∃ z ∈ failᶜ, K z = t)
  have mem z (hz : z ∈ failᶜ) : K z ∈ menu := mem_filter.mpr ⟨of_not_not fun hn => hz (Or.inr (Or.inl hn)),z,hz,rfl⟩
  refine ⟨{
    hs := hs
    hA := hA
    b := ⌊ε*s⌋₊
    b_eq := rfl
    few := Nat.floor_le (by positivity)
    menu := menu
    pass := failᶜ
    measurable_pass := mf.compl
    regular := fun z hz => of_not_not fun h => hz (Or.inr (Or.inr (subJ h)))
    member := mem
    realized := fun t ht => (mem_filter.mp ht).2
    width := fun _ hz => le_of_not_gt fun h => hz (Or.inl (Or.inl (Or.inl h)))
    density := fun _ hz => le_of_not_gt fun h => hz (Or.inl (Or.inl (Or.inr h)))
    broad := ?_
    integrable := integrable_bill D M _ hs
    badCost := ?_
    reroot := pairMass_reroot D M s hs
    largeStrip := wid }⟩
  · intro t ht; obtain ⟨z,hz,rfl⟩ := (mem_filter.mp ht).2
    exact rootKey_cap L hs (fun h => hz (Or.inl (Or.inr h)))
  · rw [compl_compl]; apply (hrate fail).trans
    have pf : μ.real fail ≤ 4*γ := by
      have h₁ := measureReal_union_le (μ := μ) W R
      have h₂ := measureReal_union_le (μ := μ) (W∪R) H
      have h₃ := measureReal_union_le (μ := μ) ((W∪R)∪H) tail
      change μ.real R < γ at hd; change μ.real W < γ at hw; change μ.real H < γ at hh
      dsimp only [fail]; linarith
    have eqn : c*(4*γ) = β/2 := by dsimp [γ]; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left pf pc.le,eqn]

end
end E101.Bridge.Local
