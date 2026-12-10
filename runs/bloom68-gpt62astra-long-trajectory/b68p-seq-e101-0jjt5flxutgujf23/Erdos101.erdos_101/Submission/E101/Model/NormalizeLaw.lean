import Submission.E101.Model.NormalizeSource
import Submission.E101.Model.NormalizeRadial
import Submission.E101.Stationary.StableFoelner
import Submission.E101.Stationary.ErgComponentFactor

/-! # A stationary finite vector law over exactly the original ergodic base

The invariant stable limit may also charge the boundary or zero. First
restrict and renormalize; identify its marginal by the base identifying
set. Only then select a relative ergodic component. -/
namespace E101.Model.Normalize
open Process E101.Bundle Stationary Radial MeasureTheory Set Filter Function
open scoped Topology ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {r : ℕ}
  {F : ProfileFrame Ω r} {c : Ω → Vec r} {L : LineScale μ F c}

namespace SourceWitness
variable (W : SourceWitness L)

def sample (n : ℕ) (g : Cell) (z : Ω) := L.radial.shift g (z,finite (W.seed n z))

def windowLaw (n : ℕ) : Measure (Ω × Fiber ℝ) := finsetLawAverage (rootWindow (3*n)) (fun g => μ.map (W.sample n g))

variable [MeasurableConstVAdd Cell Ω]

theorem measurable_sample (n : ℕ) (g : Cell) : Measurable (W.sample n g) :=
  (L.radial.measurable_shift g).comp (measurable_id.prodMk (continuous_finite.measurable.comp (W.measurable_seed n)))

theorem window_integral (erg : ErgodicLaw μ) (n : ℕ) : stableIntegral (W.windowLaw n) W.test =
    rootMean (3*n) (fun g => ∫ z, frozenScore L W.test (W.seed n) g z ∂μ) := by
  let _ := (pairInvariant_iff_z2 μ).mp erg.toPairInvariant
  have hi (g : Cell) : Integrable (fun u : Ω × Fiber ℝ => W.test u.1 u.2) (μ.map (W.sample n g)) := by
    apply integrable_eval_of_fst W.integrable
    exact (MeasurePreserving.map_of_comp (f := W.sample n g) (g := Prod.fst) (measurePreserving_vadd g μ)
      measurable_fst (W.measurable_sample n g)).map_eq
  rw [windowLaw,stableIntegral,integral_finsetLawAverage _ _ (fun g _ => hi g),rootMean,div_eq_inv_mul]
  congr 1; apply Finset.sum_congr rfl; intro g _
  exact integral_map (W.measurable_sample n g).aemeasurable (hi g).aestronglyMeasurable

variable [StandardBorelSpace Ω] [IsProbabilityMeasure μ]

/-- The stable law is a limit of translates of actual finite seeds, before
conditioning on any base or mark event. -/
theorem exists_charged_limit (erg : ErgodicLaw μ) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : ProbabilityMeasure (Ω × Fiber ℝ),
    StableLimit μ (fun n => W.windowLaw (s n)) atTop (q : Measure (Ω × Fiber ℝ)) ∧
    (∀ g : Cell, MeasurePreserving (L.radial.shift g) (q : Measure (Ω × Fiber ℝ)) q) ∧
    (q : Measure (Ω × Fiber ℝ)) {u | unscale u.2 ≠ 0} ≠ 0 := by
  let _ := (pairInvariant_iff_z2 μ).mp erg.toPairInvariant
  let b (g : Multiplicative Cell) : Ω → Ω := (g.toAdd +ᵥ ·)
  let T (g : Multiplicative Cell) := L.radial.transport g.toAdd
  let S (n : ℕ) : Finset (Multiplicative Cell) := rootWindow (3*n)
  let seed (n : ℕ) (z : Ω) := (z,finite (W.seed n z))
  have hm (n : ℕ) : Measurable (seed n) := measurable_id.prodMk (continuous_finite.measurable.comp (W.measurable_seed n))
  let p (n : ℕ) : ProbabilityMeasure (Ω × Fiber ℝ) := ⟨μ.map (seed n),Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩
  have hp (n : ℕ) : (p n : Measure (Ω × Fiber ℝ)).fst = μ := (Measure.fst_map_prodMk (μ := μ) (X := id)
    (continuous_finite.measurable.comp (W.measurable_seed n))).trans Measure.map_id
  have act (g k : Multiplicative Cell) : skewMap (b g) (T g) ∘ skewMap (b k) (T k) = skewMap (b (g*k)) (T (g*k)) := by
    funext u; exact Prod.ext (add_vadd g.toAdd k.toAdd u.1).symm (L.radial.add g.toAdd k.toAdd u.1 u.2).symm
  have hr : Tendsto (fun n : ℕ => 3*n) atTop atTop := tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 3*n) tendsto_id
  obtain ⟨s,hs,q,lim,inv⟩ := exists_invariant_stableLimit_averages μ b T (fun g => measurePreserving_vadd g.toAdd μ)
    (fun g => L.radial.meas g.toAdd) act S (fun _ => rootWindow_nonempty _) (fun g => (tendsto_rootWindow_boundary g.toAdd).comp hr) p hp
  have he (n : ℕ) : rerootAverage b T (S n) (p n) = W.windowLaw n := by
    apply congrArg (finsetLawAverage (S n)); funext g; exact Measure.map_map (L.radial.measurable_shift g.toAdd) (hm n)
  simp only [he] at lim
  refine ⟨s,hs,q,lim,fun g => inv (Multiplicative.ofAdd g),fun h => ?_⟩
  have lower := ge_of_tendsto (lim.tendsto_integral W.test W.integrable) (b := W.lower) (by
    simp_rw [W.window_integral erg]; exact hs.tendsto_atTop.eventually W.observed)
  have eq : stableIntegral (q : Measure (Ω × Fiber ℝ)) W.test = 0 := integral_eq_zero_of_ae
    ((measure_eq_zero_iff_ae_notMem.mp h).mono fun u hu => W.vanish u.1 u.2 (not_not.mp hu))
  exact W.positive.not_ge (eq ▸ lower)

include W in
/-- Restriction is absolutely continuous, but that fact *alone* would not
identify the base marginal: use invariance of the restriction as well. -/
theorem exists_finiteLaw (erg : ErgodicLaw μ) : ∃ ν : ProbabilityMeasure (Ω × Fiber ℝ), FiniteLaw L ν := by
  obtain ⟨_,_,q,lim,inv,charge⟩ := W.exists_charged_limit erg
  let B : Set (Ω × Fiber ℝ) := {u | unscale u.2 ≠ 0}
  have mB : MeasurableSet B := (measurableSet_eq_fun (measurable_scalar.comp measurable_snd) measurable_const).compl
  have π : MeasurePreserving Prod.fst (q : Measure (Ω × Fiber ℝ)) μ := ⟨measurable_fst,lim.fst_limit⟩
  have binv g : L.radial.shift g ⁻¹' B =ᵐ[(q : Measure (Ω × Fiber ℝ))] B := .of_forall fun u => by
    apply propext; change unscale (L.radial.transport g u.1 u.2) ≠ 0 ↔ unscale u.2 ≠ 0
    simp [L.nz]
  have H := (PairInvariant.mk (inv (1,0)) (inv (0,1))).restrict mB (binv _) (binv _)
  let R := ((q : Measure (Ω × Fiber ℝ)) B)⁻¹ • (q : Measure (Ω × Fiber ℝ)).restrict B
  have prob : IsProbabilityMeasure R := ⟨by dsimp only [R]; rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
                                            exact ENNReal.inv_mul_cancel charge (measure_ne_top _ _)⟩
  have hR : PairInvariant (L.radial.shift (1,0)) (L.radial.shift (0,1)) R := ⟨H.time.smul_measure _,H.space.smul_measure _⟩
  have mem : ∀ᵐ u ∂ R, u ∈ B := Measure.ae_smul_measure (ae_restrict_mem mB) _
  have ac : R ≪ (q : Measure (Ω × Fiber ℝ)) := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have πR : MeasurePreserving Prod.fst R μ := by
    have : IsProbabilityMeasure (R.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    obtain ⟨G,mG,good,ident⟩ := erg.exists_identifying_set
    exact ⟨measurable_fst,ident _ (hR.map_of_ae measurable_fst erg.time.measurable erg.space.measurable .rfl .rfl)
      ((ae_map_iff measurable_fst.aemeasurable mG).mpr (ac.ae_le (π.quasiMeasurePreserving.ae good)))⟩
  obtain ⟨l,he,hπ,hn⟩ := (hR.ae_component_ergodic.and ((hR.ae_component_factor erg πR .rfl .rfl).and
    (hR.ae_component_of_ae mem))).exists
  exact ⟨⟨hR.componentKernel l,inferInstance⟩,hπ,he,hn⟩

end SourceWitness
end
end E101.Model.Normalize
