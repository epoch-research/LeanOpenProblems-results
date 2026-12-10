import Submission.HNSix.ColorCover

namespace HNSix
open Set Filter MeasureTheory
open scoped Topology

/-- A continuous nonnegative conditional multiplier can be tested on the full
closed essential support instead of the original class. -/
theorem zero_test_support {μ : Measure ℂ} {A : Set ℂ} {w : ℂ → ℝ}
    (hw : Continuous w) (hn : 0 ≤ w) (hi : Integrable w (μ.restrict A))
    (hz : ∫ z in A, w z ∂μ = 0) :
    ∫ z in (μ.restrict A).support, w z ∂μ = 0 := by
  have ha : {z : ℂ | w z = 0} ∈ ae (μ.restrict A) :=
    (integral_eq_zero_iff_of_nonneg hn hi).mp hz
  have hs : (μ.restrict A).support ⊆ {z | w z = 0} :=
    Measure.support_subset_of_isClosed (isClosed_eq hw continuous_const) ha
  exact setIntegral_eq_zero_of_forall_eq_zero hs

/-- Finite independent-leaf support-replacement induction. `m K` is the joint
test mass when just coordinates in `K` have been enlarged to essential supports.
Disintegration and continuity of the actual circle kernels are separate inputs. -/
theorem detection_of_leaf_kernels (μ : Measure ℂ) (A : Hue → Set ℂ)
    (I : Finset Hue) (m : Finset Hue → ℝ)
    (hk : ∀ K ⊆ I, ∀ i ∈ I, i ∉ K → ∃ w : ℂ → ℝ,
        Continuous w ∧ 0 ≤ w ∧ Integrable w (μ.restrict (A i)) ∧
        m K = ∫ z in A i, w z ∂μ ∧
        m (insert i K) = ∫ z in (μ.restrict (A i)).support, w z ∂μ)
    (hfull : m I ≠ 0) : m ∅ ≠ 0 := by
  intro hempty
  apply hfull
  suffices step : ∀ K : Finset Hue, K ⊆ I → m K = 0 from step I (Finset.Subset.refl _)
  intro K
  induction K using Finset.induction_on with
  | empty => exact fun _ => hempty
  | @insert i K hi ih =>
    intro hsub
    have hKI := (Finset.insert_subset_iff.mp hsub).2
    obtain ⟨w,hw,hn,hint,hbefore,hafter⟩ := hk K hKI i (Finset.insert_subset_iff.mp hsub).1 hi
    rw [hafter]
    exact zero_test_support hw hn hint (hbefore.symm.trans (ih hKI))

/-- This suffices for an everywhere proper Borel coloring, not merely one
proper up to a planar null set for each displacement. -/
theorem cover_of_borel_color (c : ℂ → Hue)
    (hb : ∀ i, MeasurableSet {z | c z = i})
    (hp : ∀ x y, dist x y = 1 → c x ≠ c y) : ∃ F, IsFiveCover F :=
  cover_of_baire_color c (fun i => (hb i).baireMeasurableSet) hp

end HNSix
