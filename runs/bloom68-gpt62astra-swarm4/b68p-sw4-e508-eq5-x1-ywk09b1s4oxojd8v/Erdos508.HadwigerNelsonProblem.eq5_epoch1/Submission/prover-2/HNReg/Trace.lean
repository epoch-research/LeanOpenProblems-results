import Submission.HNReg.Saturation
import Submission.HNReg.TranslateAE
import Submission.HNReg.Steps

/-!
# Traces of chambers under a step

At a typical point in the support of a chamber `T`, almost every step reaches
some chamber support whose label is nonempty, disjoint from `T`, and contained
in the label at the endpoint.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace HNReg

/-- A conull property of plane points holds at the endpoint of almost every
step from almost every center, even when the step law is singular. -/
private lemma ae_at_step {P : ℂ → Prop} (hP : ∀ᵐ y ∂volume, P y) :
    ∀ᵐ x ∂volume, ∀ᵐ u ∂steps, P (x + u) := by
  have hfst : ∀ᵐ p : ℂ × ℂ ∂volume.prod steps, P p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hP
  apply Measure.ae_ae_of_ae_prod (p := fun p : ℂ × ℂ ↦ P (p.1 + p.2))
  exact (measurePreserving_add_prod volume steps).quasiMeasurePreserving.ae hfst

/-- A typical point belongs to the support of its own label's fiber. -/
private lemma ae_mem_fiber_support {α : Type*} [Countable α] (S : ℂ → α) :
    ∀ᵐ z ∂volume, z ∈ (volume.restrict {y | S y = S z}).support := by
  have h (s : Set ℂ) : ∀ᵐ z ∂volume, z ∈ s → z ∈ (volume.restrict s).support :=
    (ae_restrict_iff (p := fun z ↦ z ∈ (volume.restrict s).support)
      Measure.isClosed_support.measurableSet).mp (Measure.support_mem_ae (μ := volume.restrict s))
  exact (ae_all_iff.mpr (fun W : α ↦ h {y | S y = W})).mono fun z hz ↦ hz (S z) rfl

/-- All colors present at a typical center are absent after almost every step. -/
private lemma ae_step_disjoint {S : ℂ → Finset (Fin 5)}
    (hsat : ∀ᵐ x ∂volume, ∀ i, i ∈ S x ↔ hit steps {z | i ∈ S z} x = 0) :
    ∀ᵐ x ∂volume, ∀ᵐ u ∂steps, Disjoint (S x) (S (x + u)) := by
  filter_upwards [hsat] with x hx
  have h (i : Fin 5) : ∀ᵐ u ∂steps, i ∈ S x → i ∉ S (x + u) := by
    by_cases hi : i ∈ S x
    · have havoid : ∀ᵐ u ∂steps, i ∉ S (x + u) :=
        measure_eq_zero_iff_ae_notMem.mp ((hx i).mp hi)
      exact havoid.mono fun _ hu _ ↦ hu
    · exact .of_forall fun _ hmem ↦ (hi hmem).elim
  filter_upwards [ae_all_iff.mpr h] with u hu
  exact Finset.disjoint_left.mpr fun {i} ↦ hu i

/-- Data to retain at the approximating centers, simultaneously for the
first step and for almost all continuations by a second step. -/
private structure GoodEdge (S : ℂ → Finset (Fin 5)) (x u : ℂ) : Prop where
  mem_support : x + u ∈ (volume.restrict {z | S z = S (x + u)}).support
  nonempty : (S (x + u)).Nonempty
  disjoint : Disjoint (S x) (S (x + u))
  disjoint_next : ∀ᵐ v ∂steps, Disjoint (S (x + u)) (S (x + u + v))

private lemma ae_goodEdge {S : ℂ → Finset (Fin 5)}
    (hsat : ∀ᵐ x ∂volume, ∀ i, i ∈ S x ↔ hit steps {z | i ∈ S z} x = 0)
    (hne : ∀ᵐ x ∂volume, (S x).Nonempty) :
    ∀ᵐ x ∂volume, ∀ᵐ u ∂steps, GoodEdge S x u := by
  have hd := ae_step_disjoint hsat
  have hend := ae_at_step ((ae_mem_fiber_support S).and (hne.and hd))
  filter_upwards [hd, hend] with x hx hxu
  filter_upwards [hx, hxu] with u hu he
  exact ⟨he.1, he.2.1, hu, he.2.2⟩

/-- A point in the support of a restricted measure is approached by points
of the restricting set satisfying any prescribed conull property. -/
private lemma exists_typical_seq {s : Set ℂ} (hs : MeasurableSet s) {P : ℂ → Prop}
    (hP : ∀ᵐ y ∂volume, P y) {x : ℂ} (hx : x ∈ (volume.restrict s).support) :
    ∃ y : ℕ → ℂ, (∀ n, y n ∈ s ∧ P (y n)) ∧ Tendsto y atTop (𝓝 x) := by
  apply (mem_closure_iff_seq_limit (s := s ∩ {z | P z})).mp
  apply Measure.support_subset_of_isClosed isClosed_closure _ hx
  filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hP] with z hz hzP
  exact subset_closure ⟨hz, hzP⟩

/-- At almost every center in the support of `T`, almost every step reaches
the support of a nonempty label `W` disjoint from `T`. Although the endpoint
need not have label exactly `W`, saturation ensures it contains all of `W`. -/
theorem ae_chamber_trace (S : ℂ → Finset (Fin 5)) (hf : Measurable S)
    (hsat : ∀ᵐ x ∂volume, ∀ i, i ∈ S x ↔ hit steps {z | i ∈ S z} x = 0)
    (hne : ∀ᵐ x ∂volume, (S x).Nonempty) (T : Finset (Fin 5)) :
    ∀ᵐ x ∂volume, x ∈ (volume.restrict {z | S z = T}).support → ∀ᵐ u ∂steps,
      ∃ W : Finset (Fin 5), x + u ∈ (volume.restrict {z | S z = W}).support ∧
        W ⊆ S (x + u) ∧ Disjoint W T ∧ W.Nonempty := by
  filter_upwards [ae_at_step hsat] with x hsatx hx
  obtain ⟨y, hy, hyx⟩ := exists_typical_seq (s := {z | S z = T})
    (hf (measurableSet_singleton T)) (ae_goodEdge hsat hne) hx
  obtain ⟨φ, hφ, hstable⟩ := exists_subseq_translate_ae steps steps_pair_ac hf hyx
  have hedges : ∀ᵐ u ∂steps, ∀ n : ℕ, GoodEdge S (y (φ n)) u :=
    ae_all_iff.mpr fun n ↦ (hy (φ n)).2
  filter_upwards [hsatx, hedges, hstable] with u hsu hu huv
  -- Choose the recurring label *after* fixing the first step `u`.
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin 5), ∃ᶠ n : ℕ in atTop, S (y (φ n) + u) = W :=
    frequently_exists.mp (.of_forall fun n ↦ ⟨_, rfl⟩)
  obtain ⟨k, hk⟩ := hW.exists
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · apply Measure.isClosed_support.mem_of_frequently_of_tendsto (f := fun n ↦ y (φ n) + u)
    · exact hW.mono fun n hn ↦ hn ▸ (hu n).mem_support
    · exact (hyx.comp hφ.tendsto_atTop).add tendsto_const_nhds
  · intro i hi
    apply (hsu i).mpr
    change steps {v | i ∈ S (x + u + v)} = 0
    apply measure_eq_zero_iff_ae_notMem.mpr
    have hdv : ∀ᵐ v ∂steps, ∀ n : ℕ,
        Disjoint (S (y (φ n) + u)) (S (y (φ n) + u + v)) :=
      ae_all_iff.mpr fun n ↦ (hu n).disjoint_next
    filter_upwards [hdv, huv] with v hd heq hi'
    -- Recurrence at the first endpoint and stabilization at the second
    -- endpoint hold together at some index, where the labels are disjoint.
    obtain ⟨n, hn, hvn⟩ := (hW.and_eventually heq).exists
    have hdis := hd n
    rw [hn, hvn] at hdis
    exact Finset.disjoint_left.mp hdis hi hi'
  · have hkT : S (y (φ k)) = T := (hy (φ k)).1
    simpa only [hk, hkT] using (hu k).disjoint.symm
  · exact hk ▸ (hu k).nonempty

end HNReg
