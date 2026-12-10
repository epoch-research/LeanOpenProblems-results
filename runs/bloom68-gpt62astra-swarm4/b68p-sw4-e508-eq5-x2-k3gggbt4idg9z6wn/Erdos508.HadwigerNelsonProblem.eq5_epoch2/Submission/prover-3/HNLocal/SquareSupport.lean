import Submission.HNLocal.TraceAC

/-! Closed essential supports and the antipodal part of the square obstruction. -/
namespace HNLocal.Square
open Set MeasureTheory Filter Metric Complex HNLocal.Trace
open scoped ENNReal Topology

/-- Closed essential support of a lifted angular stratum, including its boundary. -/
noncomputable abbrev ess (A : Set ℝ) : Set ℝ := (volume.restrict A).support

/-- The explicit two-sum color input. No assertion about individual sections of a null
exceptional subset of `ℝ × ℝ` is built into this condition. -/
def SumOn (p : ℂ) (A B : Set ℝ) (S : Set ℂ) : Prop :=
  ∀ᵐ q : ℝ × ℝ, q.1 ∈ A → q.2 ∈ B → p + phase q.1 + phase q.2 ∈ S

variable {p : ℂ} {A B : Set ℝ} {S : Set ℂ}

theorem SumOn.swap (hs : SumOn p A B S) : SumOn p B A S := by
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs] with q hq hb ha
  simpa only [Prod.swap,add_right_comm p] using hq ha hb

theorem ess_isClosed (A : Set ℝ) : IsClosed (ess A) := Measure.isClosed_support

theorem ae_mem_ess (hA : MeasurableSet A) : ∀ᵐ t : ℝ, t ∈ A → t ∈ ess A :=
  (ae_restrict_iff' hA).1 (volume.restrict A).support_mem_ae

theorem mem_ess_iff {x : ℝ} : x ∈ ess A ↔ ∀ r > 0, 0 < volume (ball x r ∩ A) := by
  simp_rw [ess, Metric.nhds_basis_ball.mem_measureSupport, Measure.restrict_apply measurableSet_ball]

/-- Conull containment on an angular word stratum gives actual containment of its support. -/
theorem ess_mono_ae (h : A ≤ᵐ[volume] B) : ess A ⊆ ess B :=
  Measure.support_mono (Measure.restrict_mono_ae h)

theorem ess_preimage_add (A : Set ℝ) (d : ℝ) :
    ess ((fun t => t+d) ⁻¹' A) = (fun t => t+d) ⁻¹' ess A := by
  ext x; change x ∈ ess _ ↔ x+d ∈ ess A
  rw [mem_ess_iff,mem_ess_iff]
  have he (r : ℝ) : ball x r ∩ ((fun t => t+d) ⁻¹' A) =
      (fun t => t+d) ⁻¹' (ball (x+d) r ∩ A) := by
    ext; simp [mem_ball]
  simp_rw [he, measure_preimage_add_right]

theorem ess_periodic {d : ℝ} (h : Function.Periodic (fun t => t ∈ A) d) :
    Function.Periodic (fun t => t ∈ ess A) d := by
  have he : (fun t => t+d) ⁻¹' A = A := Set.ext (fun t => iff_of_eq (h t))
  intro t
  exact propext (Set.ext_iff.mp ((ess_preimage_add A d).symm.trans (congrArg ess he)) t)

/-- A support point is a limit of good actual sections for any conull section condition. -/
theorem seq_of_mem_ess {x : ℝ} (hx : x ∈ ess A) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict A, P t) :
    ∃ s : ℕ → ℝ, (∀ n, P (s n)) ∧ Tendsto s atTop (𝓝 x) := by
  have hcl : x ∈ closure {t | P t} := Measure.support_subset_of_isClosed isClosed_closure
    (hP.mono fun _ ht => subset_closure ht) hx
  exact mem_closure_iff_seq_limit.mp hcl

theorem SumOn.good_seq (hs : SumOn p A B S) (hA : MeasurableSet A) {x : ℝ} (hx : x ∈ ess A) :
    ∃ s : ℕ → ℝ, (∀ n, ∀ᵐ t : ℝ, t ∈ B → p + phase (s n) + phase t ∈ S) ∧
      Tendsto s atTop (𝓝 x) := by
  apply seq_of_mem_ess hx (P := fun s => ∀ᵐ t : ℝ, t ∈ B → p + phase s + phase t ∈ S)
  apply (ae_restrict_iff' hA).2
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with s hs' has
  exact hs'.mono fun t ht => ht has

/-- A separately closed relation holding almost everywhere on a product of measurable
strata holds everywhere on the Cartesian product of their essential supports. -/
theorem closed_on_ess_prod {P : ℝ → ℝ → Prop} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h₁ : ∀ t, IsClosed {s | P s t}) (h₂ : ∀ s, IsClosed {t | P s t})
    (h : ∀ᵐ q : ℝ × ℝ, q.1 ∈ A → q.2 ∈ B → P q.1 q.2) :
    ∀ s ∈ ess A, ∀ t ∈ ess B, P s t := by
  intro s hs t ht
  apply Measure.support_subset_of_isClosed (μ := volume.restrict A) (h₁ t) _ hs
  apply (ae_restrict_iff' hA).2
  filter_upwards [Measure.ae_ae_of_ae_prod h] with u hu hau
  apply Measure.support_subset_of_isClosed (μ := volume.restrict B) (h₂ u) _ ht
  exact (ae_restrict_iff' hB).2 (hu.mono fun v hv => hv hau)

/-- The radius of the open color-null ball is a lower bound on *all* phase sums at
closed support points, without taking traces of planar-null sets on a single rim. -/
theorem sum_norm_ge (hA : MeasurableSet A) (hB : MeasurableSet B) (hs : SumOn p A B S)
    {r : ℝ} (hnull : volume (ball p r ∩ S) = 0) :
    ∀ s ∈ ess A, ∀ t ∈ ess B, r ≤ ‖phase s + phase t‖ := by
  apply closed_on_ess_prod hA hB (fun _ => isClosed_le continuous_const (by fun_prop))
    (fun _ => isClosed_le continuous_const (by fun_prop))
  have h := (phaseSum_qmp p).ae (compl_mem_ae_iff.mpr hnull)
  filter_upwards [h,hs] with q hq hcolor ha hb
  by_contra! hlt
  apply hq
  refine ⟨?_, hcolor ha hb⟩
  simpa [mem_ball, add_assoc] using hlt

@[simp] theorem phase_add_pi (s : ℝ) : phase (s + Real.pi) = -phase s := by
  rw [phase_add]; simp [phase, Complex.exp_mul_I]

theorem opposite_excluded (hA : MeasurableSet A) (hB : MeasurableSet B) (hs : SumOn p A B S)
    {r : ℝ} (hr : 0 < r) (hnull : volume (ball p r ∩ S) = 0) :
    ∀ s ∈ ess A, s + Real.pi ∉ ess B := by
  intro s has hbs
  have h := sum_norm_ge hA hB hs hnull s has _ hbs
  simp [not_le_of_gt hr] at h

end HNLocal.Square
