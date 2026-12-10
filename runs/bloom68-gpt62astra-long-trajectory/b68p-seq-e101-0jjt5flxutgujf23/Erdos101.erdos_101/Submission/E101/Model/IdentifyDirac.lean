import Submission.E101.Model.IdentifyMass
import Submission.E101.Analysis.FitLaw

/-! # Identifying the original coefficient law

Only on the full finite event may we treat both tags as functions of the
coefficient. Before concentration they need not be functions at all.
-/
namespace E101.Model
open MeasureTheory Measure ProbabilityTheory Set Radial Stationary.JetSample
noncomputable section
variable {b : ℕ}

private def compactRead (z : Coeff b) (x : Fiber (Coeff b)) : Scalar := finite (linearRead z (unscale x))

private theorem measurable_compactRead (z : Coeff b) : Measurable (compactRead z) :=
  continuous_finite.measurable.comp ((linearRead z).continuous_of_finiteDimensional.measurable.comp measurable_unscale)

variable {z w : Coeff b} {k : Measure (Fiber (Coeff b))} {m n : Measure Scalar}

private theorem CoupledReadings.map_pair (c : CoupledReadings z w k m n) (fin : ∀ᵐ x ∂k, x ∈ finitePart) :
    k.map (fun x => (compactRead z x,compactRead w x)) = m.prod n := by
  obtain ⟨ξ,hk,hm,hr⟩ := c.exists_law
  rw [← hk] at fin
  rw [← hk,fst,Measure.map_map ((measurable_compactRead z).prodMk (measurable_compactRead w)) measurable_fst,← hm,snd]
  apply Measure.map_congr
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable fin,hr] with t ht ⟨hl,hr⟩
  exact Prod.ext (reads_of_mem_finitePart hl ht).symm (reads_of_mem_finitePart hr ht).symm

/-- Independence of the *decoded real dot evaluations* under the original
law. This uses the product scalar marginal, not a product assumption about
the coefficient and either scalar. -/
theorem CoupledReadings.indep_of_finite [IsProbabilityMeasure k] [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (c : CoupledReadings z w k m n) (mass : k.real finitePart = 1) :
    IndepFun (dotProduct z ∘ unscale) (dotProduct w ∘ unscale) k := by
  have fin := (mem_ae_iff_prob_eq_one (μ := k) measurableSet_finitePart).mpr ((ENNReal.toReal_eq_one_iff _).mp mass)
  have h : IndepFun (fun u : Scalar × Scalar => unscale u.1) (fun u => unscale u.2)
      (k.map fun x => (compactRead z x,compactRead w x)) := by
    rw [c.map_pair fin]; exact indepFun_prod measurable_unscale measurable_unscale
  have H := (FitLaw.indepFun_map_iff_comp ((measurable_compactRead z).prodMk (measurable_compactRead w))
    (measurable_unscale.comp measurable_fst) (measurable_unscale.comp measurable_snd)).mp h
  change IndepFun (fun x => linearRead z (unscale x)) (fun x => linearRead w (unscale x)) k
  simpa only [Function.comp_def,compactRead,unscale_finite] using H

/-- Once the coefficient law is a finite Dirac, the two prescribed
`scalarAt` marginals are exactly its corresponding readings. -/
theorem CoupledReadings.scalars_of_dirac [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (h : CoupledReadings z w k m n) {c : Coeff b} (hk : k = dirac (finite c)) :
    m = dirac (finite (dotProduct z c)) ∧ n = dirac (finite (dotProduct w c)) := by
  subst k
  have fin : ∀ᵐ x ∂dirac (finite c), x ∈ finitePart := by
    rw [ae_dirac_eq,Filter.eventually_pure]; exact height_finite_pos c
  have e := (h.map_pair fin).symm
  rw [Measure.map_dirac] at e
  constructor
  · calc m = (m.prod n).fst := fst_prod.symm
         _ = _ := by rw [e,fst,Measure.map_dirac]; simp [compactRead,linearRead]
  · calc n = (m.prod n).snd := snd_prod.symm
         _ = _ := by rw [e,snd,Measure.map_dirac]; simp [compactRead,linearRead]

variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]
  {S : FitLaw.RowLaw R A b} [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)]
  {hs : ∀ i, Measurable (S.speed i)} {K : Kernel Plane (Fiber (Coeff b))} [IsMarkovKernel K]
  {L : ∀ i, Kernel (ℝ × A i) Jet} [∀ i, IsMarkovKernel (L i)]

/-- Majority fit and independence identify one measurable field for `K`.
No scalar independence hypothesis needs to be supplied by the caller. -/
theorem PairCouplings.exists_dirac_field (c : PairCouplings S hs K L) (C : PureCarriers S)
    (fit : 3/4 ≤ ∫ q in FitLaw.unitSquare, FitLaw.eventMass K finitePart q) :
    ∃ F : Plane → Coeff b, Measurable F ∧ ∀ᵐ q, K q = dirac (finite (F q)) := by
  obtain ⟨pairs,bounds⟩ := c.mass_tests C
  refine (S.identify_fit K measurableSet_finitePart (fun i => measurableSet_blindSet (C.carrier i))
    (fun i => blindSet_outside _) (ae_of_all _ fun _ i j hij => (disjoint_blindSet (C.pairs_span i j hij)).aedisjoint)
    continuous_finite.measurable measurable_unscale (fun _ hx => finite_unscale hx)
    (p := fun i q a => scalarProb (hs i) (L i) (q,a))
    (fun i => ae_of_all _ (scalarProb_line (hs i) (L i))) pairs bounds fit ?_).2
  intro i j hij
  filter_upwards [ae_ae_of_ae_prod (c i j hij)] with q hq
  exact fun mass => hq.mono fun _ hc _ => hc.indep_of_finite mass

end
end E101.Model
