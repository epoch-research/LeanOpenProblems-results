import Submission.E101.Stationary.SceneryMarked
import Submission.E101.Stationary.SceneryCocycle

/-! # Exact rerooting invariance on spatial conditionals

Insert the pullbacks of a *countable* determining list before applying the
pathwise extraction. The pullbacks can be discontinuous in the ambient base
topology. Their passage uses the same L¹ base-error argument as ordinary
readings. Only after obtaining equality on every rational window do we assert
invariance almost everywhere in the plane.
-/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Function Set
open scoped ProbabilityTheory ENNReal BoundedContinuousFunction
noncomputable section
variable {X A K J : Type*} [MeasurableSpace X] [AddAction Site X] [MeasurableConstVAdd Site X]
  [TopologicalSpace A] [MetrizableSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Nonempty K]

/-- What is independent of macroscopic position is the *base marginal*, not
the mark. For a.e. `q` the whole joint conditional is invariant under every
lattice shift, on the same conull set. -/
def StationaryOver (κ : Kernel Plane (X × K)) (μ : Measure X) (T : Cocycle X K) : Prop :=
  ∀ᵐ q ∂volume, (κ q).fst = μ ∧ ∀ g : Site, MeasurePreserving (T.shift g) (κ q) (κ q)

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]

/-- End-to-end in a compatible compact presentation. `seed n` depends on the
sample and the scale but not on `p`. The base action and the family of fiber
maps need not be continuous in this presentation. -/
theorem exists_frozen_compact [Countable J] (μ : Measure X) [IsProbabilityMeasure μ]
    (h : PairErgodic (((1,0):Site) +ᵥ ·) (((0,1):Site) +ᵥ ·) μ) (T : Cocycle X K)
    (a : C(Plane,A)) (F : J → X → C(A × K,ℝ)) (hF : ∀ i, Integrable (F i) μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) : ∀ᵐ x ∂μ, ∀ seed : ℕ → K,
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane (X × K), IsMarkovKernel κ ∧ StationaryOver κ μ T ∧
      JointConverges R (fun n => T.frozen x (seed n)) s κ ∧ Passes R (fun n => T.frozen x (seed n)) s κ a F := by
  let d := denseSeq C(X × K,ℝ)
  let pull (g : Site) (j : ℕ) (x : X) : C(A × K,ℝ) :=
    ⟨fun c => d j (T.shift g (x,c.2)), by change Continuous (fun c : A × K => d j (g +ᵥ x, T.transport g x c.2)); fun_prop⟩
  have : Nonempty A := ⟨a 0⟩
  have hp (g j) : Integrable (pull g j) μ := by
    refine integrable_test_of_envelope _ (fun c => (d j).measurable.comp ((T.measurable_shift g).comp (measurable_id.prodMk measurable_const)))
      (integrable_const ‖d j‖) (ae_of_all _ fun _ _ => (d j).norm_coe_le_norm _)
  let L : J ⊕ (Site × ℕ) → X → C(A × K,ℝ) := Sum.elim F (fun t => pull t.1 t.2)
  have hL j : Integrable (L j) μ := by cases j with | inl i => exact hF i | inr t => exact hp t.1 t.2
  filter_upwards [exists_marked_array μ h a L hL hR] with x hx seed
  let z n := T.frozen x (seed n)
  obtain ⟨s,hs,κ,hκ,hbase,H,pass⟩ := hx (fun n p => T.transport p x (seed n))
  have H' : JointConverges R z s κ := H
  have pass' : Passes R z s κ a L := pass
  refine ⟨s,hs,κ,hκ,?_,H',fun W i => pass' W (.inl i)⟩
  have inv (g : Site) : ∀ᵐ q ∂volume, MeasurePreserving (T.shift g) (κ q) (κ q) := by
    have hm := T.measurable_shift g
    have := Kernel.IsMarkovKernel.map κ hm
    have he : κ.map (T.shift g) =ᵐ[volume] κ := by
      apply ae_kernel_eq_of_mixtures; intro W; rw [mixture_map _ hm]
      apply ext_dense_tests; intro j
      let f (v : X × K) := d j (T.shift g v)
      have hf : Measurable f := (d j).measurable.comp hm
      have hr : (∫ v, reading a (L (.inr (g,j))) v ∂localLaw κ W) = ∫ v, f v ∂mixture κ W := by
        rw [mixture, ← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]; rfl
      have hp' : ∀ n, (∫ v, reading a (L (.inr (g,j))) v ∂jointLaw W (R (s n)) 0 (z (s n))) =
          ∫ v, d j v ∂areaLaw W (R (s n)) (fun p => z (s n) (g+p)) := by
        intro n; simp only [jointLaw, integral_areaLaw, reading, L, Sum.elim_inr, pull, ContinuousMap.coe_mk, zero_add, z, T.shift_frozen]
      have h₁ := pass' W (.inr (g,j))
      simp_rw [hr, hp'] at h₁
      rw [integral_map hm.aemeasurable (d j).measurable.aestronglyMeasurable]
      exact tendsto_nhds_unique h₁ (H'.micro W g (d j))
    filter_upwards [he] with q hq
    exact ⟨hm,(Kernel.map_apply κ hm q).symm.trans hq⟩
  filter_upwards [hbase, ae_all_iff.mpr inv] with q hq hg using ⟨hq,hg⟩

end
end E101.Stationary.Scenery
