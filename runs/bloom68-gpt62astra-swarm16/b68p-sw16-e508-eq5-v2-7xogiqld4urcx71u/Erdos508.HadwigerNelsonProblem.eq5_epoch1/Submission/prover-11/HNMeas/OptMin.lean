import Submission.HNMeas.CircleShadow
import Submission.HNMeas.HNMin
import Submission.HNMeas.RoundColor
import Submission.HNMeas.Partition

/-! # Partitions minimal in their last class, modulo volume-null sets -/

open MeasureTheory
open HNRecolor (ind)
open scoped BigOperators

namespace OptMin

private theorem apart_iff_ind (s : Set ℂ) :
    CircleShadow.Apart s s ↔ ∀ᵐ x ∂volume, ∀ᵐ u ∂CircleAC.σ,
      ind s x * ind s (x - u) = 0 := by
  rw [CircleShadow.apart_minus_iff]
  constructor
  · intro h
    filter_upwards [h] with x hx
    by_cases hxs : x ∈ s
    · filter_upwards [hx hxs] with u hu
      simp [ind, hu]
    · exact ae_of_all _ fun u => by simp [ind, hxs]
  · intro h
    filter_upwards [h] with x hx hxs
    filter_upwards [hx] with u hu hxu
    simp [ind, hxs, hxu] at hu

/-- The indicators of the classes of a `Part` form a feasible relaxation. -/
theorem Part.ind_feas {n : ℕ} {Ω : Set ℂ} (A : Part n Ω) :
    HNMin.Feas CircleAC.σ Ω (fun i => ind (A.s i)) := by
  refine ⟨fun i => measurable_const.indicator (A.meas i), ?_, ?_,
    fun i => (apart_iff_ind _).mp (A.apart i)⟩
  · intro i
    exact ae_of_all _ fun _ => Set.indicator_apply_nonneg fun _ => zero_le_one
  · filter_upwards [A.cov] with x hcov
    by_cases hx : x ∈ Ω
    · obtain ⟨i, hi⟩ := hcov hx
      calc
        ∑ j, ind (A.s j) x = ind (A.s i) x := Fintype.sum_eq_single i fun j hji =>
          Set.indicator_of_notMem ((A.disj hji.symm).notMem_of_mem_left hi) _
        _ = Ω.indicator (fun _ => 1) x := by simp [ind, hi, hx]
    · have hout (i) : x ∉ A.s i := fun hi => hx (A.sub i hi)
      simp [ind, hout, hx]

/-- Supply the nonemptiness hypothesis with the indicators from `Part.ind_feas`. -/
theorem Part.feas {n : ℕ} {Ω : Set ℂ} (A : Part n Ω) :
    ∃ p : Fin n → ℂ → ℝ, HNMin.Feas CircleAC.σ Ω p := ⟨_, A.ind_feas⟩

/-- Round a feasible relaxation without increasing the last coordinate a.e. -/
theorem exists_part_of_feas {k : ℕ} {Ω : Set ℂ} {p : Fin (k + 1) → ℂ → ℝ}
    (hΩ : IsOpen Ω) (hp : HNMin.Feas CircleAC.σ Ω p) :
    ∃ A : Part (k + 1) Ω, ∀ᵐ x ∂volume,
      ind (A.s (Fin.last k)) x ≤ p (Fin.last k) x := by
  obtain ⟨s, hm, hd, hs, hc, hi, hlast⟩ := HNRecolor.exists_round hΩ hp
  exact ⟨⟨s, hm, hd, hs, hc, fun i => (apart_iff_ind _).mpr (hi.2.2.2 i)⟩, hlast⟩

private theorem integrable_weighted {n : ℕ} {Ω : Set ℂ} {p : Fin n → ℂ → ℝ}
    (hp : HNMin.Feas CircleAC.σ Ω p) (i : Fin n) :
    Integrable (fun x => HNMin.W x * p i x) := by
  apply HNMin.weight_integrable.mul_bdd (c := 1) (hp.1 i).aestronglyMeasurable
  filter_upwards [hp.2.1 i, hp.le_one i] with x hx hle
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx] using hle

/-- An open region with a feasible relaxation has a partition whose last class
cannot be shrunk by a set of positive volume, even when the region has infinite volume. -/
theorem exists_min_part {k : ℕ} {Ω : Set ℂ} (F : HNMin.TestFamily CircleAC.σ)
    (hΩ : IsOpen Ω) (hn : ∃ p : Fin (k + 1) → ℂ → ℝ, HNMin.Feas CircleAC.σ Ω p) :
    ∃ A : Part (k + 1) Ω, ∀ B : Part (k + 1) Ω, B.s (Fin.last k) ⊆ A.s (Fin.last k) →
      volume (A.s (Fin.last k) \ B.s (Fin.last k)) = 0 := by
  let i := Fin.last k
  obtain ⟨p, hp, hmin⟩ := HNMin.exists_min_relax F hΩ.measurableSet hn i
  obtain ⟨A, hround⟩ := exists_part_of_feas hΩ hp
  refine ⟨A, fun B hsub => ?_⟩
  have hA := integrable_weighted A.ind_feas i
  have hB := integrable_weighted B.ind_feas i
  have hcost : (∫ x, HNMin.W x * ind (A.s i) x) ≤ ∫ x, HNMin.W x * ind (B.s i) x :=
    (integral_mono_ae hA (integrable_weighted hp i) (hround.mono fun x hx =>
      mul_le_mul_of_nonneg_left hx (HNMin.weight_pos x).le)).trans (hmin _ B.ind_feas)
  have hle : (fun x => HNMin.W x * ind (B.s i) x) ≤ᵐ[volume]
      (fun x => HNMin.W x * ind (A.s i) x) := ae_of_all _ fun x =>
    mul_le_mul_of_nonneg_left (Set.indicator_le_indicator_apply_of_subset hsub zero_le_one)
      (HNMin.weight_pos x).le
  have he := (integral_eq_iff_of_ae_le hB hA hle).mp
    (le_antisymm (integral_mono_ae hB hA hle) hcost)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [he] with x hx hd
  have hin : x ∈ A.s i := hd.1
  have hout : x ∉ B.s i := hd.2
  exact (HNMin.weight_pos x).ne (by simpa [ind, hin, hout] using hx)

end OptMin
