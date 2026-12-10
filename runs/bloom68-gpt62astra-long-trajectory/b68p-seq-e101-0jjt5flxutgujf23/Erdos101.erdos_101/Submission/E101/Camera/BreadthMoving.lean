import Submission.E101.Camera.BreadthLists
import Submission.E101.Camera.BreadthSelection

/-! # Failed moving breadth gives a stationary touching subspace -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Finset Filter Function
open E101.Model.Normalize (unitList inUnit tubes ae_unit_finite)
open scoped Classical Topology
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {k : Subfield ℝ} [Countable k] {m d : ℕ}
variable (M : Model k m μ gap X)

/-- No incidence is assumed to occur near the representative. Each selected
whole name pays one receiving root per time in a window of size `3R`; the
receiving representative is found afresh. The strip test is base-`L¹`. -/
theorem select_of_not_broad (hg : 0 < gap) (bad : ¬ Broad M d) :
    ∃ a : Role, ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), Selection M {a} d ν := by
  rw [broad_iff_banks] at bad
  push Not at bad
  obtain ⟨a,ε,η,hε,hη,hfreq⟩ := bad
  choose R hR hpass using fun n : ℕ => hfreq.forall_exists_of_atTop (n+1)
  have grow : Tendsto (fun n => 3*R n) atTop atTop := tendsto_atTop_mono (fun n => by change n ≤ 3*R n; have := hR n; omega) tendsto_id
  let W n := rootWindow (3*R n)
  let E n := Heavy M {a} (2*R n) (ε*R n) d
  have mE n : MeasurableSet (E n) := measurableSet_heavy ..
  choose u mu hu using fun n => choose_witness M {a} (2*R n) (ε*R n) d
  let b n := mark fun z p => (X z).live p = true ∧ M.q z (p,a) ∈ (u n z).1
  have test (n z p) : b n z p = true ↔ (X z).live p = true ∧ M.q z (p,a) ∈ (u n z).1 := mark_read
  have mb n : Measurable (b n) := measurable_mark fun p => (((measurable_pi_apply p).comp M.measurable_live).eq_const true).and
    ((measurable_of_countable (fun w : V k m × Flat k m => w.1 ∈ w.2)).comp ((M.read _).prodMk (mu n).fst))
  let F := stripTest X
  have hF : Integrable F μ := integrable_stripTest M.drawing
  let f (n : ℕ) (g : Cell) (z : Ω) := F (g +ᵥ z) (Keep.shift g (b n z))
  let := (pairInvariant_iff_z2 μ).mp M.drawing.erg.toPairInvariant
  have hi n g : Integrable (f n g) μ := by
    have mp := measurePreserving_vadd (α := Ω) g μ
    apply (mp.integrable_comp_of_integrable hF.norm).mono'
    · exact continuous_eval.comp_aestronglyMeasurable ((hF.aestronglyMeasurable.comp_measurePreserving mp).prodMk
        (((Keep.continuous_shift g).measurable.comp (mb n)).aestronglyMeasurable))
    · exact .of_forall fun z => (F _).norm_coe_le_norm _
  have mEval : Measurable (fun z : Ω × Keep.Bits => F z.1 z.2) := by
    borelize C(Keep.Bits,ℝ)
    have mm : Measurable F := (measurable_of_countable listTest).comp (E101.Model.Normalize.measurable_unitList.comp M.drawing.measurable)
    exact continuous_eval.measurable.comp ((mm.comp measurable_fst).prodMk measurable_snd)
  refine ⟨a,?_⟩; apply select_of_observation grow mb (fun n => .of_forall fun z p hp => ((test ..).mp hp).1)
    (M := M) (fun n => .of_forall fun z => ⟨_,(hu n z).1.1,fun p hp j hj => (Finset.mem_singleton.mp hj).symm ▸ ((test ..).mp hp).2⟩)
    hF (fun z => by simp [F,stripTest,listTest_apply]) (δ := η*ε/441) (by positivity)
  apply Eventually.of_forall; intro n
  have bound : ∀ᵐ z ∂μ, (E n).indicator (fun _ => ε*(R n:ℝ)^2) z ≤ ∑ g ∈ W n, f n g z := by
    have hf (g : Cell) := (measurePreserving_vadd (α := Ω) g μ).quasiMeasurePreserving.tendsto_ae (ae_unit_finite M.drawing)
    filter_upwards [M.drawing.valid,M.names,ae_all_iff.mpr M.drawing.equivariant,ae_all_iff.mpr hf] with z v names shift finiteAt
    by_cases passed : z ∈ E n
    · rw [Set.indicator_of_mem passed]; let U := (u n z).2
      have w := (hu n z).1.2
      have hits (g : Cell) : (((U.filter fun i => ⌊(X z).off i+(X z).vel i*(g.1:ℝ)⌋ = g.2).card):ℝ) ≤ f n g z := by
        change _ ≤ listTest (unitList (X (g +ᵥ z))) _; rw [shift g]
        exact received v.nameLaw (q := M.q z) (u n z).1 a
          (fun i j e => ray_mem_iff ((names i j (v.same_data e).1 (v.same_data e).2.1).2 e) _)
          (fun _ _ e => v.role_of_same hg e) (b n z) (fun p hl hq => (test ..).2 ⟨hl,hq⟩) g
          (shift g ▸ finiteAt g) U (fun i hi => ⟨(w i hi).1,Finset.mem_singleton.mp (w i hi).2.2.1,(w i hi).2.2.2⟩)
      have ht : (R n:ℝ)*U.card ≤ ∑ g ∈ W n, (((U.filter fun i => ⌊(X z).off i+(X z).vel i*(g.1:ℝ)⌋ = g.2).card):ℝ) := by
        exact_mod_cast tubes (n := R n) (X z) U (fun i hi => (w i hi).2.1.le)
      have hsize := (hu n z).2 passed
      calc _ = (R n:ℝ)*(ε*R n) := by ring
           _ ≤ _ := (mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg _)).trans (ht.trans (sum_le_sum fun g _ => hits g))
    · rw [Set.indicator_of_notMem passed]; apply sum_nonneg; intro g _; simp [f,F,stripTest,listTest_apply]
  have h := integral_mono_ae ((integrable_const _).indicator (mE n)) (integrable_finsetSum _ fun g _ => hi n g) bound
  rw [integral_indicator_const _ (mE n),integral_finsetSum _ fun g _ => hi n g] at h
  change _ ≤ ∫ z, F z.1 z.2 ∂Keep.windowLaw μ (W n) (b n)
  rw [Keep.integral_windowLaw _ (mb n) mEval (fun g _ => hi n g)]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (rootWindow_nonempty _).card_pos)).mpr
  have hN : 1 ≤ 3*R n := by have := hR n; omega
  have area : ((W n).card:ℝ) ≤ 49*(3*(R n:ℝ))^2 := by exact_mod_cast (rootWindow_card_bounds hN).2
  calc _ ≤ _ := mul_le_mul_of_nonneg_left area (by positivity : 0 ≤ η*ε/441)
       _ = η*(ε*(R n:ℝ)^2) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right (hpass n) (by positivity : 0 ≤ ε*(R n:ℝ)^2)).trans h

end
end E101.Camera.Breadth
