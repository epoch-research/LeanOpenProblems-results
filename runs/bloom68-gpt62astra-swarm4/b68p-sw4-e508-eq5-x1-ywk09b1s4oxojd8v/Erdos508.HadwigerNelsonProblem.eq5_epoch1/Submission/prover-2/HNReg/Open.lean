import Submission.HNReg.Trace
import Submission.HNReg.Chambers

/-!
# Open-color regularization

A Borel five-label cover modulo null sets, with zero same-label unit incidence,
yields open unit-independent labels with dense union. The incoming and outgoing
ends in the chamber contact proof are exchanged using the translation-invariant
planar measure. No line or circle is assumed to consist of continuity points.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace HNReg

private def fiberSupport (S : ℂ → CPState) (V : CPState) : Set ℂ :=
  (volume.restrict {z | S z = V}).support

private theorem actual_contact (S : ℂ → CPState) (hf : Measurable S)
    (hsat : ∀ᵐ x ∂volume, ∀ i, i ∈ S x ↔ hit steps {z | i ∈ S z} x = 0)
    (hne : ∀ᵐ x ∂volume, (S x).Nonempty)
    (M N : Finset CPState) (x : ℂ) (hx : x ∈ chamber (fiberSupport S) M)
    (y : ℂ) (hy : y ∈ chamber (fiberSupport S) N) (hxy : dist x y = 1)
    (V : CPState) (hV : V ∈ N) (hmin : ∀ W ∈ N, W ⊆ V → W = V)
    (T : CPState) (hT : T ∈ M) : Disjoint V T := by
  classical
  by_contra hn
  let P := chamber (fiberSupport S) M
  let Q := chamber (fiberSupport S) N
  have hoP : IsOpen P := isOpen_chamber _ (fun _ ↦ Measure.isClosed_support) _
  have hoQ : IsOpen Q := isOpen_chamber _ (fun _ ↦ Measure.isClosed_support) _
  let E : Set (ℂ × ℂ) := {p | p.1 ∈ P ∧ p.1+p.2 ∈ Q ∧ S (p.1+p.2) = V}
  have hE : MeasurableSet E := (measurable_fst hoP.measurableSet).inter <|
    (measurable_add hoQ.measurableSet).inter ((hf.comp measurable_add) (measurableSet_singleton V))
  have ha : ∀ᵐ p ∂volume.prod steps, p ∉ E := by
    apply (Measure.ae_prod_iff_ae_ae hE.compl).mpr
    filter_upwards [ae_chamber_trace S hf hsat hne T] with z hz
    by_cases hP : z ∈ P
    · filter_upwards [hz ((mem_iff_of_mem_chamber hP T).mpr hT)] with u hu he
      obtain ⟨W, hW, hsub, hd, -⟩ := hu
      obtain ⟨_, hQ, heq⟩ := he
      exact hn ((hmin W ((mem_iff_of_mem_chamber hQ W).mp hW) (heq ▸ hsub)) ▸ hd)
    · exact .of_forall fun u he ↦ hP he.1
  let B : Set (ℂ × ℂ) := {q | q.1 ∈ Q ∧ q.1-q.2 ∈ P}
  have hb : IsOpen B := (hoQ.preimage continuous_fst).inter (hoP.preimage (continuous_fst.sub continuous_snd))
  obtain ⟨J,K,hJ,hK,hyJ,hdK,hJK⟩ := isOpen_prod_iff.mp hb y (y-x) (show (y,y-x) ∈ B from ⟨hy,by simpa using hx⟩)
  have hmass : 0 < (volume.restrict {z | S z = V}) J := (Measure.mem_support_iff_forall _).mp
      ((mem_iff_of_mem_chamber hy V).mpr hV) J (hJ.mem_nhds hyJ)
  rw [Measure.restrict_apply hJ.measurableSet] at hmass
  have kpos := steps_pos (u := y-x) (by rw [← dist_eq_norm, dist_comm, hxy]) hK hdK
  have hpos : 0 < (volume.prod steps) ((J ∩ {z | S z = V}) ×ˢ K) := by
    rw [Measure.prod_prod]; exact ENNReal.mul_pos hmass.ne' kpos.ne'
  apply hpos.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(measurePreserving_sub_prod volume steps).quasiMeasurePreserving.ae ha] with q hq hmem
  have hboth := hJK (Set.mem_prod.mpr ⟨hmem.1.1,hmem.2⟩)
  apply hq
  refine ⟨hboth.2, ?_, ?_⟩
  · simpa using hboth.1
  · simpa using hmem.1.2

/-- Incidence form: a measurable cover modulo null sets suffices, with
independence needed only for a.e. incidence of the step law. -/
theorem dense_open_of_ae_hit (A : Fin 5 → Set ℂ) (hA : ∀ i, MeasurableSet (A i))
    (hcover : ∀ᵐ x ∂volume, ∃ i, x ∈ A i)
    (hind : ∀ i, ∀ᵐ x ∂volume, x ∈ A i → hit steps (A i) x = 0) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      (∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) := by
  classical
  choose B hB hAB hfix using fun i ↦ exists_saturated steps steps_symm steps_unit (A i) (hA i) (hind i)
  let S : ℂ → CPState := fun x ↦ Finset.univ.filter fun i ↦ x ∈ B i
  have hS (x : ℂ) (i : Fin 5) : i ∈ S x ↔ x ∈ B i := by simp [S]
  have hf : Measurable S := by
    apply measurable_to_countable
    intro y
    change MeasurableSet {x | S x = S y}
    simp only [Finset.ext_iff, hS]
    rw [show {x : ℂ | ∀ i, x ∈ B i ↔ y ∈ B i} = ⋂ i, {x | x ∈ B i ↔ y ∈ B i} by ext; simp]
    refine MeasurableSet.iInter (fun i ↦ ?_)
    by_cases hi : y ∈ B i
    · simpa only [hi, iff_true, Set.ofPred_mem_eq] using hB i
    · simp only [hi, iff_false]; convert (hB i).compl using 1
      ext; rfl
  have hs : ∀ᵐ x ∂volume, ∀ i, i ∈ S x ↔ hit steps {z | i ∈ S z} x = 0 := by
    filter_upwards [ae_all_iff.mpr hfix] with x hx i
    simpa only [hS, Set.ofPred_mem_eq] using hx i
  have hn : ∀ᵐ x ∂volume, (S x).Nonempty := hcover.mono fun x hx ↦ by
    obtain ⟨i, hi⟩ := hx; exact ⟨i, (hS x i).mpr (hAB i hi)⟩
  apply exists_open_colors (fiberSupport S) (fun _ ↦ Measure.isClosed_support) _ _ (actual_contact S hf hs hn)
  · have hal (V : CPState) : ∀ᵐ x ∂volume, S x = V → x ∈ fiberSupport S V :=
      (ae_restrict_iff (p := fun z ↦ z ∈ fiberSupport S V) Measure.isClosed_support.measurableSet).mp Measure.support_mem_ae
    have hclosed : IsClosed (⋃ T, fiberSupport S T) := isClosed_iUnion_of_finite fun _ ↦ Measure.isClosed_support
    have hfull := Measure.support_subset_of_isClosed (μ := (volume : Measure ℂ)) hclosed <|
      (ae_all_iff.mpr hal).mono (fun x hx ↦ Set.mem_iUnion.mpr ⟨S x, hx _ rfl⟩)
    intro x
    rw [Measure.support_eq_univ] at hfull
    exact hfull (Set.mem_univ x)
  · rw [fiberSupport, Measure.support_eq_empty_iff, Measure.restrict_eq_zero]
    exact measure_eq_zero_iff_ae_notMem.mpr (hn.mono (fun x hx ↦ hx.ne_empty))

/-- A pointwise proper Borel cover modulo null sets has a same-palette dense
open proper coloring. -/
theorem dense_open_of_borel (A : Fin 5 → Set ℂ) (hA : ∀ i, MeasurableSet (A i))
    (hcover : ∀ᵐ x ∂volume, ∃ i, x ∈ A i)
    (hind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      (∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) := by
  apply dense_open_of_ae_hit A hA hcover
  intro i
  refine .of_forall fun x hx ↦ measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [steps_unit] with s hs hxs
  exact hind i x hx (x+s) hxs (by simpa [dist_eq_norm] using hs)

end HNReg
