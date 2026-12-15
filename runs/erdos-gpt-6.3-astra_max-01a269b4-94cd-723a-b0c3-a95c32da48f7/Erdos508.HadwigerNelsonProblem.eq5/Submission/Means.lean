import Submission.Harmonic

/-!
# Infinitesimal averages

We use real convex weights on finite lists of algebraic translations.
`Thin` says that averages supported arbitrarily near zero can make the
mean absolute value of the resulting character polynomial arbitrarily small.
It is a property of the *measure*, not a pointwise hypothesis on characters.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace HN.Harm

structure Mix where
  I : Type
  [fin : Fintype I]
  w : I → ℝ
  t : I → A
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

attribute [instance] Mix.fin

namespace Mix

variable (m : Mix)

def avg {V : Type*} [AddCommMonoid V] [SMul ℝ V] (f : A → V) : V :=
  ∑ i, m.w i • f (m.t i)

def Small (r : ℝ) : Prop := ∀ i, ‖m.t i‖ < r

def wave (z : A) (χ : X) := m.avg (fun t => ev (z*t) χ)

@[fun_prop] lemma continuous_wave (z : A) : Continuous (m.wave z) := by
  unfold wave avg; fun_prop

lemma wave_le (z : A) (χ : X) : ‖m.wave z χ‖ ≤ 1 := by
  unfold wave avg
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    show ‖m.w i • ev (z * m.t i) χ‖ ≤ m.w i by
      rw [norm_smul, Real.norm_of_nonneg (m.nonneg i), ev_norm, mul_one]).trans_eq m.total)

lemma integrable_wave (z : A) (μ : Measure X) [IsFiniteMeasure μ] : Integrable (m.wave z) μ :=
  .of_bound (m.continuous_wave z).aestronglyMeasurable 1 (.of_forall (m.wave_le z))

variable {V : Type} [AddCommGroup V] [Module ℝ V]

lemma mem_hull {f : A → V} {r : ℝ} (h : m.Small r) :
    m.avg f ∈ convexHull ℝ (f '' {z : A | ‖z‖ < r}) := by
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => m.nonneg i) m.total
  exact fun i _ => subset_convexHull ℝ _ ⟨m.t i,h i,rfl⟩

lemma of_mem_hull {f : A → V} {r : ℝ} {v : V}
    (h : v ∈ convexHull ℝ (f '' {z : A | ‖z‖ < r})) :
    ∃ m : Mix, m.Small r ∧ m.avg f = v := by
  obtain ⟨ι,fin,w,a,h₀,h₁,ha,hv⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose t ht he using ha
  refine ⟨⟨ι,w,t,h₀,h₁⟩,ht,?_⟩
  simpa only [avg,he] using hv

end Mix

def Thin (μ : Measure X) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∃ m : Mix, m.Small r ∧ (∫ χ, ‖m.wave 1 χ‖ ∂μ) < ε

end HN.Harm
