import Submission.HNSix.LeafArcLaws
import Submission.HNSix.LeafArcContinuity

/-! Reanchor at a leaf, apply Fubini, and enlarge one coordinate to its
closed essential support. The null-event formulation needs no integrability
assumption on the original color classes. -/
noncomputable section
namespace HNSix.LeafArc
open Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- A.e. translated stars miss at least one of their assigned targets. -/
def Misses (P : Measure Ω) (u : ι → Ω → ℂ) (D : ι → Set ℂ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ t : ℂ, ¬∀ j, t + u j ω ∈ D j

private def others (u : ι → Ω → ℂ) (D : ι → Set ℂ) (i : ι) (s : ℂ) :=
  contacts (Finset.univ.erase i) D (fun j ω => u j ω - u i ω) s

omit [MeasurableSpace Ω] in
private theorem anchor_point (u : ι → Ω → ℂ) (D : ι → Set ℂ) (i : ι) (ω : Ω) (t : ℂ) :
    (∀ j, t+u j ω ∈ D j) ↔ t+u i ω ∈ D i ∧ ω ∈ others u D i (t+u i ω) := by
  have he (j : ι) : (t+u i ω)+(u j ω-u i ω) = t+u j ω := by abel
  constructor
  · intro h
    exact ⟨h i,fun j _ => he j ▸ h j⟩
  · rintro ⟨h₀,h⟩ j
    by_cases hj : j = i
    · simpa [hj] using h₀
    · exact he j ▸ h j (by simp [hj])

private theorem misses_iff {P : Measure Ω} [IsFiniteMeasure P] {u : ι → Ω → ℂ}
    (hu : ∀ j, Measurable (u j)) (D : ι → Set ℂ) (hD : ∀ j, MeasurableSet (D j)) (i : ι) :
    Misses P u D ↔ ∀ᵐ s ∂volume.restrict (D i), P (others u D i s) = 0 := by
  let Q (ω : Ω) (s : ℂ) := ¬(s ∈ D i ∧ ω ∈ others u D i s)
  have hpoint (ω : Ω) : (∀ᵐ t : ℂ, ¬∀ j, t+u j ω ∈ D j) ↔ ∀ᵐ s : ℂ, Q ω s := by
    constructor
    · intro h
      filter_upwards [((measurePreserving_add_right volume (-u i ω)).quasiMeasurePreserving.ae h)] with s hs
      simpa [Q] using (anchor_point u D i ω (s + -(u i ω))).not.mp hs
    · intro h
      filter_upwards [((measurePreserving_add_right volume (u i ω)).quasiMeasurePreserving.ae h)] with t ht
      exact (anchor_point u D i ω t).not.mpr ht
  have hm : MeasurableSet {q : Ω × ℂ | Q q.1 q.2} := by
    apply MeasurableSet.compl
    apply (measurable_snd (hD i)).inter
    change MeasurableSet {q : Ω × ℂ | ∀ j ∈ Finset.univ.erase i, q.2+(u j q.1-u i q.1) ∈ D j}
    simp only [Set.ofPred_forall]
    exact (Finset.univ.erase i).measurableSet_biInter fun j _ =>
      (measurable_snd.add (((hu j).comp measurable_fst).sub ((hu i).comp measurable_fst))) (hD j)
  change (∀ᵐ ω ∂P, _) ↔ _
  rw [eventually_congr (Eventually.of_forall hpoint), Measure.ae_ae_comm hm, ae_restrict_iff' (hD i)]
  apply eventually_congr
  refine Eventually.of_forall fun s => ?_
  by_cases hs : s ∈ D i <;> simp [Q,hs,measure_eq_zero_iff_ae_notMem]

/-- Enlarge exactly the coordinates in `K`. -/
def enlarge (D : ι → Set ℂ) (K : Finset ι) (j : ι) :=
  if j ∈ K then (volume.restrict (D j)).support else D j

/-- Finite support-replacement for the *actual independent unit leaves*, with
any subset left unchanged (in particular, a localization target). -/
theorem misses_enlarge (a : ι → Arc) (D : ι → Set ℂ) (hD : ∀ j, MeasurableSet (D j))
    (h : Misses (angleLaw a) leaf D) (K : Finset ι) : Misses (angleLaw a) leaf (enlarge D K) := by
  have hm (L : Finset ι) (j : ι) : MeasurableSet (enlarge D L j) := by
    by_cases hj : j ∈ L <;> simp only [enlarge, hj, ↓reduceIte]
    · exact Measure.isClosed_support.measurableSet
    · exact hD _
  induction K using Finset.induction_on with
  | empty =>
    have heq : enlarge D ∅ = D := funext fun j => by simp [enlarge]
    rwa [heq]
  | @insert i K hi ih =>
    let E := others leaf (enlarge D K) i
    have he : IsClosed {s | angleLaw a (E s) = 0} := by
      apply isClosed_kernel_zero
      intro s
      apply tendsto_contacts (R := 2) _ _ _ (fun j _ => hm K j)
      · exact fun j hj => quasi_leaf_sub a (Finset.ne_of_mem_erase hj).symm
      · intro j _ ω
        exact (norm_sub_le ..).trans (by norm_num)
    have hbefore := (misses_iff (P := angleLaw a) (fun j => (continuous_leaf j).measurable) _ (hm K) i).mp ih
    have hsub : (volume.restrict (D i)).support ⊆ {s | angleLaw a (E s) = 0} := by
      apply Measure.support_subset_of_isClosed he
      change ∀ᵐ s ∂volume.restrict (D i), angleLaw a (others leaf (enlarge D K) i s) = 0
      simpa only [enlarge, if_neg hi] using hbefore
    apply (misses_iff (fun j => (continuous_leaf j).measurable) _ (hm (insert i K)) i).mpr
    apply ae_restrict_of_forall_mem (hm _ _)
    intro s hs
    have heq : others leaf (enlarge D (insert i K)) i s = E s := by
      ext ω
      apply forall_congr' (fun j => forall_congr' fun hj => ?_)
      have hj' : j ≠ i := Finset.ne_of_mem_erase hj
      simp [enlarge,hj']
    rw [heq]
    exact hsub (by simpa [enlarge] using hs)

end HNSix.LeafArc
