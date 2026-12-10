import Mathlib

/-! Uniformly positive finite-fiber events have infinitely many standard
levels in a single projecting ultrafilter. All measure theory is on the
ordinary compact metrizable space of Boolean sequences.

Standalone implementation of the uniform `exists_stable_root` interface
reported in Coord #763. No PMF or Loeb interface is needed by the consumer. -/

noncomputable section
namespace Erdos104.StableRoot
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal

variable {I : Type*} {E : I → Type*}

/-- Glue a countable sequence of finite-window lifts. The ultralimit of these
lifts projects to the same `u`, since each finite-window lift does. -/
private theorem lift_finite_windows (u : Ultrafilter I) (H : (i : I) → ℕ → Set (E i))
    (t : Set ℕ) (hw : ∀ n, ∀ᶠ i in u, ∃ e : E i, ∀ r ∈ t, r ≤ n → e ∈ H i r) :
    ∃ w : Ultrafilter (Sigma E), w.map Sigma.fst = u ∧ ∀ r ∈ t, {x | x.2 ∈ H x.1 r} ∈ w := by
  let G (n : ℕ) : Set (Sigma E) := {x | ∀ r ∈ t, r ≤ n → x.2 ∈ H x.1 r}
  have large n : Sigma.fst '' G n ∈ u := by
    filter_upwards [hw n] with i hi
    obtain ⟨e,he⟩ := hi
    exact ⟨⟨i,e⟩,he,rfl⟩
  let v n := Ultrafilter.ofComapInfPrincipal (large n)
  have hv n : (v n).map Sigma.fst = u := Ultrafilter.ofComapInfPrincipal_eq_of_map _
  obtain ⟨a,ha⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  refine ⟨a.bind v,Ultrafilter.ext fun s => ?_,fun r hr => ?_⟩
  · change (∀ᶠ n in a, s ∈ (v n).map Sigma.fst) ↔ s ∈ u
    simp only [hv,eventually_const]
  · change ∀ᶠ n in a, {x : Sigma E | x.2 ∈ H x.1 r} ∈ v n
    filter_upwards [ha (eventually_ge_atTop r)] with n hn
    exact mem_of_superset (Ultrafilter.ofComapInfPrincipal_mem (large n)) fun z hz => hz r hr hn

/-- Stable mark-root selection, in the finite uniform formulation. -/
theorem exists_stable_root (u : Ultrafilter I) [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
    (H : (i : I) → ℕ → Set (E i))
    (hdensity : ∃ p : ℝ, 0 < p ∧ ∀ r, ∀ᶠ i in u, p ≤ ((H i r).ncard : ℝ) / Nat.card (E i)) :
    ∃ t : Set ℕ, t.Infinite ∧ ∃ w : Ultrafilter (Sigma E), w.map Sigma.fst = u ∧
      ∀ r ∈ t, {x | x.2 ∈ H x.1 r} ∈ w := by
  obtain ⟨p,hp,den⟩ := hdensity
  let Ω := ℕ → Bool
  let cylinder (r : ℕ) : Set Ω := (fun z : Ω => z r) ⁻¹' {true}
  have cl r : IsClopen (cylinder r) := (isClopen_discrete _).preimage (continuous_apply r)
  let code (i : I) (e : E i) : Ω := fun r => decide (e ∈ H i r)
  let m (i : I) : MeasurableSpace (E i) := ⊤
  let disc (i : I) : DiscreteMeasurableSpace (E i) := ⟨fun _ => trivial⟩
  let ν (i : I) : ProbabilityMeasure (E i) := ⟨uniformOn univ,inferInstance⟩
  have meas i : Measurable (code i) := Measurable.of_discrete
  let μs i : ProbabilityMeasure Ω := (ν i).map (meas i).aemeasurable
  let μ := (u.map μs).lim
  have conv : Tendsto μs u (𝓝 μ) := (u.map μs).le_nhds_lim
  have conv' {S : Set Ω} (hS : IsClopen S) :
      Tendsto (fun i => (μs i : Measure Ω) S) u (𝓝 ((μ : Measure Ω) S)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' conv (by simp [hS])
  have push i {S : Set Ω} (hS : MeasurableSet S) :
      (μs i : Measure Ω) S = (ν i : Measure (E i)) (code i ⁻¹' S) := by
    rw [show (μs i : Measure Ω) = Measure.map (code i) (ν i) from ProbabilityMeasure.toMeasure_map ..,
      Measure.map_apply (meas i) hS]
  have lower r : ENNReal.ofReal p ≤ (μ : Measure Ω) (cylinder r) := by
    apply ge_of_tendsto (conv' (cl r))
    filter_upwards [den r] with i hi
    rw [push i (cl r).isOpen.measurableSet]
    have heq : code i ⁻¹' cylinder r = H i r := by ext; simp [code,cylinder]
    rw [heq]
    let fi : Fintype (E i) := Fintype.ofFinite _
    change ENNReal.ofReal p ≤ uniformOn univ (H i r)
    rw [uniformOn_univ, Measure.count_apply_finite _ (toFinite _), ← Set.ncard_eq_toFinset_card (H i r)]
    have hcard : 0 < (Nat.card (E i) : ℝ) := by exact_mod_cast Nat.card_pos (α := E i)
    convert ENNReal.ofReal_le_ofReal hi using 1
    rw [ENNReal.ofReal_div_of_pos hcard]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨t,ht,hinter⟩ := bergelson' (fun r => (cl r).isOpen.measurableSet)
    (ENNReal.ofReal_pos.mpr hp).ne' lower
  refine ⟨t,ht,lift_finite_windows u H t fun n => ?_⟩
  let U := t ∩ Set.Iic n
  have hU : U.Finite := (finite_Iic n).subset inter_subset_right
  let S := ⋂ r ∈ U, cylinder r
  have hS : IsClopen S := hU.isClopen_biInter fun r _ => cl r
  have hpos : 0 < (μ : Measure Ω) S := hinter inter_subset_left hU
  filter_upwards [(conv' hS).eventually (lt_mem_nhds hpos)] with i hi
  rw [push i hS.isOpen.measurableSet] at hi
  obtain ⟨e,he⟩ := nonempty_of_measure_ne_zero hi.ne'
  refine ⟨e,fun r hr hrn => ?_⟩
  have := mem_iInter₂.mp he r (show r ∈ U from ⟨hr,hrn⟩)
  simpa [cylinder,code] using this

end Erdos104.StableRoot
