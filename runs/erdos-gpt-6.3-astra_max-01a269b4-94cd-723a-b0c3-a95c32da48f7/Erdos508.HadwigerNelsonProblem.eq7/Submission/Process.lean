import Submission.Correlation

/-! # Realizing a discrete motion average on a probability space -/

namespace Erdos508.Average
open Filter MeasureTheory CompactlySupported TopologicalSpace
noncomputable section

lemma compact_bound {X : Type} [TopologicalSpace X] [CompactSpace X] {g : X → ℝ}
    (h : Continuous g) : Bnd g := by
  obtain ⟨C,hC⟩ := (isCompact_range h).isBounded.exists_norm_le
  exact ⟨C,fun x => by simpa only [Real.norm_eq_abs] using hC (g x) (Set.mem_range_self x)⟩

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- We use the mean only to integrate continuous functions on a compact space. -/
theorem Mean.probability [MeasurableSpace X] [BorelSpace X] (M : Mean Y) (u : Y → X) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ g : X → ℝ, Continuous g → (∫ x, g x ∂μ) = M (fun y => g (u y)) := by
  have b (g : C_c(X, ℝ)) : Bnd (fun y => g (u y)) := (compact_bound g.continuous).comp _
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := {
    toFun := fun g => M (fun y => g (u y))
    map_add' := fun f g => M.add (b f) (b g)
    map_smul' := fun c g => M.scale c (b g)
    monotone' := fun f g h => M.mono (b f) (b g) (fun y => h (u y)) }
  have e (g : X → ℝ) (h : Continuous g) :
      (∫ x, g x ∂(RealRMK.rieszMeasure Λ)) = M (fun y => g (u y)) :=
    RealRMK.integral_rieszMeasure Λ ⟨⟨g,h⟩,HasCompactSupport.of_compactSpace _⟩
  refine ⟨_,⟨?_⟩,e⟩
  have p := e (fun _ => 1) continuous_const
  rw [M.const,integral_const,smul_eq_mul,mul_one,measureReal_def] at p
  exact (ENNReal.toReal_eq_one_iff _).mp p

/-- Countable dense observations of the coloring can be realized together. -/
theorem IsoMean.process (A : IsoMean) {α I : Type} [Countable I]
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [Finite α] [DiscreteTopology α] [DecidableEq α] (f : ℂ → α) (b : I → ℂ) :
    ∃ μ : Measure (I → α), IsProbabilityMeasure μ ∧ ∀ i j,
      (∫ ω, if ω i = ω j then (1 : ℝ) else 0 ∂μ) = A.corr f (b j - b i) := by
  obtain ⟨μ,hμ,e⟩ := A.M.probability (fun g i => f (act g (b i)))
  refine ⟨μ,hμ,?_⟩
  intro i j
  rw [A.corr_move]
  apply e
  exact (continuous_of_discreteTopology (f := fun t : α × α => if t.1 = t.2 then (1:ℝ) else 0)).comp (f := fun ω : I → α => (ω i,ω j))
    ((continuous_apply i).prodMk (continuous_apply j))

end
end Erdos508.Average
