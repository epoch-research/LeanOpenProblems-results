import Submission.Represent
import Submission.Picture
import Submission.Stationary
import Submission.Obstruction

/-!
# No five-coloring of the algebraic points

## Guide to the proof of `HN.Harm.impossible`

There are two parts. The interface is `HN.obstruction` in `Obstruction`:
we only need measurable sets covering almost everywhere, with unit edges
excluded almost everywhere in the product of base point and angle.

**From arbitrary colors to that interface.** `Stationary` averages two-point
correlations on the countable field of complex algebraic numbers. `Spectrum`
realizes them as moments of a radial probability on its compact dual. We use
all characters, including ones discontinuous for the ordinary metric.

`ModeLimit` takes minimum-norm limits of convex averages of characters
evaluated on arbitrarily small shifts. The result is an indicator with
continuous translation orbit. On the discarded set the measure is `Thin`.
The key result `Thin.zero` in `Rigidity` says this discarding does not
change the unit-distance correlation:

* A nonzero first moment would give a compact set of positive measure where
  initial observations predict the orbit under the rotation `(3 + 4i)/5`
  (`GaussAverage`, `Collision`). On this set the information cost per step
  can be made arbitrarily small (`PredictionBlock`, `RateBlocks`, `RateLimit`).
* After conditioning on having some rotation into the set, almost surely
  a finite integer combination of successful directions gives a positive
  integer (`SpanSuccess`). But thinness gives a coupling of two samples
  whose quotient has all nonconstant moments zero (`FlatJoining`). On a
  positive-measure event with fixed recipes, raising the quotient to a
  common multiple of the two integers gives a trajectory both cheap to
  encode and exponentially unlikely in each code cell (`CheapRules`,
  `AntiConcentration`).

`Picture` transfers the same convex averages to random color indicators.
The resulting simplex-valued paint extends continuously in `L²` to the
plane while retaining orthogonality at unit distance. `Represent` and the
lemmas below turn it into the required measurable sets.

**The measurable obstruction.** `Regularize` freezes open patches on a
dense open set. Taking closures gives the boundary palettes of `Paint`.
`Rarity` controls the triple points and exceptional interface germs by
unit-circle geometry. A nonvanishing integer flux on square meshes then
forces a cycle of colors linked by connected interfaces at a point
(`Topology`). `Triangle`, `Square` and `Pentagon` exclude every possible
length of this cycle.

## Extraction of measurable color classes

For fixed endpoints, orthogonality of nonnegative paints implies disjoint
coordinate supports almost surely. The jointly measurable representative
allows the probability quantifier to pass outside the volume and angle
quantifiers. A single realization now gives five measurable sets of the
kind ruled out by the planar obstruction.
-/

open MeasureTheory Filter Set
open scoped RealInnerProductSpace
noncomputable section
namespace HN.Harm

private def Safe (p q : Pigment) : Prop := p ∈ simplex ∧ q ∈ simplex ∧ ⟪p,q⟫ = 0

private lemma Safe.covers {p q : Pigment} (h : Safe p q) : ∃ i, 0 < p i := by
  obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.1.2.trans_ne one_ne_zero)
  exact ⟨i,lt_of_le_of_ne (h.1.1 i) hi.symm⟩

private lemma Safe.independent {p q : Pigment} (h : Safe p q) (i : Fin 5) :
    0 < p i → ¬ 0 < q i := by
  intro hp hq
  have he := h.2.2
  simp only [PiLp.inner_apply,Real.inner_apply] at he
  have hle : p i * q i ≤ 0 := (Finset.single_le_sum (f := fun j => p j * q j)
    (fun j _ => mul_nonneg (h.1.1 j) (h.2.1.1 j)) (Finset.mem_univ i)).trans_eq he
  exact hle.not_gt (mul_pos hp hq)

variable {σ : Measure Config} [IsProbabilityMeasure σ]

omit [IsProbabilityMeasure σ] in
private lemma ae_safe {f g : Canvas σ} (hf : f ∈ paintings σ) (hg : g ∈ paintings σ)
    (ho : ⟪f,g⟫ = 0) : ∀ᵐ c ∂σ, Safe (f c) (g c) := by
  have hn : 0 ≤ᵐ[σ] (fun c => ⟪f c,g c⟫) := by
    filter_upwards [hf,hg] with c hp hq
    simp only [Pi.zero_apply,PiLp.inner_apply,Real.inner_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hq.1 i)
  rw [L2.inner_def] at ho
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (L2.integrable_inner f g)).mp ho
  filter_upwards [hf,hg,he] with _ h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

open HN.Regular

private lemma good_section {R : ℂ × Config → Pigment} (hR : Measurable R)
    (h : ∀ t x, ∀ᵐ c ∂σ, Safe (R (x,c)) (R (x + dir t,c))) :
    ∃ c, ∀ᵐ t ∂volume, ∀ᵐ x ∂volume, Safe (R (x,c)) (R (x + dir t,c)) := by
  let P (p : ℝ × ℂ) (c : Config) := Safe (R (p.2,c)) (R (p.2 + dir p.1,c))
  have hm : MeasurableSet {w : (ℝ × ℂ) × Config | P w.1 w.2} := by
    have h₁ : Measurable fun w : (ℝ × ℂ) × Config => R (w.1.2,w.2) :=
      hR.comp (measurable_fst.snd.prodMk measurable_snd)
    have h₂ : Measurable fun w : (ℝ × ℂ) × Config => R (w.1.2 + dir w.1.1,w.2) :=
      hR.comp ((measurable_fst.snd.add (dir_continuous.measurable.comp
        measurable_fst.fst)).prodMk measurable_snd)
    exact (simplex_closed.measurableSet.preimage h₁).inter
      ((simplex_closed.measurableSet.preimage h₂).inter
        (measurableSet_eq_fun (h₁.inner h₂) measurable_const))
  have hp : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℂ)), ∀ᵐ c ∂σ, P p c :=
    .of_forall fun p => h p.1 p.2
  obtain ⟨c,hc⟩ := ((Measure.ae_ae_comm (p := P) hm).mp hp).exists
  exact ⟨c,Measure.ae_ae_of_ae_prod hc⟩

/-- A discrete model would give a measurable almost-everywhere proper cover. -/
theorem Model.cover {f : A → ℝ} (h : Model σ f) :
    ∃ E : Fin 5 → Set ℂ, (∀ i, MeasurableSet (E i)) ∧
      (∀ᵐ x ∂(volume : Measure ℂ), ∃ i, x ∈ E i) ∧ ∀ i, Apart (E i) (E i) := by
  obtain ⟨G,hG,hp,ho⟩ := h.picture
  obtain ⟨R,hR,he⟩ := joint_version hG
  have hh (t : ℝ) (x : ℂ) : ∀ᵐ c ∂σ, Safe (R (x,c)) (R (x + dir t,c)) := by
    filter_upwards [he x,he (x+dir t),ae_safe (hp x) (hp _) (ho x _ (dir_norm t))]
      with c hx hy hs
    rwa [hx,hy]
  obtain ⟨c,hc⟩ := good_section hR hh
  refine ⟨fun i => {x | 0 < R (x,c) i}, ?_, ?_, ?_⟩
  · intro i
    exact measurableSet_lt measurable_const
      ((pigment_coord i).measurable.comp (hR.comp measurable_prodMk_right))
  · obtain ⟨t,ht⟩ := hc.exists
    exact ht.mono fun _ h => h.covers
  · exact fun i => hc.mono fun _ ht => ht.mono fun _ h => h.independent i

/-- The obstruction holds without any regularity hypothesis on the
original coloring of the algebraic points. -/
theorem impossible (c : Config) (hc : Proper c) : False := by
  obtain ⟨σ,f,hσ,h⟩ := invariant_model c hc
  obtain ⟨E,hm,hc,he⟩ := h.cover
  exact HN.obstruction E hm hc he

end HN.Harm
