import Submission.LeanPool.Brouwer.Brouwer
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! # A three-open-set covering lemma on a triangle

If three open sets cover the simplex, each avoiding the face with its own
index, all three meet. Normalize their distances to the complements, and
cyclically permute the three coordinates of the resulting map. A Brouwer
fixed point must be in every set: its nonempty positive support is closed
under cyclic shift.
-/

open Set
namespace HNCluster

abbrev Triangle := stdSimplex ℝ (Fin 3)

private theorem exists_open_weight {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (ho : IsOpen s) : ∃ w : X → ℝ, Continuous w ∧ (∀ x, 0 ≤ w x) ∧
      ∀ x, 0 < w x ↔ x ∈ s := by
  by_cases h : sᶜ.Nonempty
  · refine ⟨fun x ↦ Metric.infDist x sᶜ, Metric.continuous_infDist_pt _,
      fun _ ↦ Metric.infDist_nonneg, ?_⟩
    intro x
    simpa using (ho.isClosed_compl.notMem_iff_infDist_pos (x := x) h).symm
  · have he : s = univ := eq_univ_of_forall fun x ↦ by
        by_contra hx
        exact h ⟨x,hx⟩
    exact ⟨fun _ ↦ 1, continuous_const, by simp, by simp [he]⟩

/-- Triangular form of the covering lemma. No closedness or shrinking of the
three members is needed. -/
theorem triangle_three_open (A : Fin 3 → Set Triangle) (ho : ∀ i, IsOpen (A i))
    (hc : ∀ x, ∃ i, x ∈ A i) (hface : ∀ i (x : Triangle), x ∈ A i → 0 < x.1 i) :
    ∃ x, ∀ i, x ∈ A i := by
  classical
  choose w hw hnon hpos using fun i ↦ exists_open_weight (ho i)
  let b := fun x ↦ ∑ i, w i x
  have hb : ∀ x, 0 < b x := by
    intro x
    obtain ⟨i,hi⟩ := hc x
    exact Finset.sum_pos' (fun j _ ↦ hnon j x) ⟨i, Finset.mem_univ i, (hpos i x).mpr hi⟩
  have hbc : Continuous b := continuous_finsetSum _ fun i _ ↦ hw i
  let F : Triangle → Triangle := fun x ↦ ⟨fun i ↦ w (i+1) x / b x, by
    constructor
    · intro i; exact div_nonneg (hnon _ _) (hb x).le
    · rw [← Finset.sum_div, div_eq_one_iff_eq (hb x).ne']
      unfold b
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      change w 1 x + w 2 x + w 0 x = w 0 x + w 1 x + w 2 x
      ring⟩
  have hF : Continuous F := (continuous_pi fun i ↦
    (hw (i+1)).div hbc (fun x ↦ (hb x).ne')).subtype_mk _
  obtain ⟨x,hx⟩ := Brouwer (n := 3) F hF
  have coord (i : Fin 3) : x.1 i = w (i+1) x / b x :=
    (congrArg (fun y : Triangle ↦ y.1 i) hx).symm
  have step (i : Fin 3) (hi : 0 < w i x) : 0 < w (i+1) x := by
    have h := hface i x ((hpos i x).mp hi)
    rw [coord i] at h
    exact (div_pos_iff_of_pos_right (hb x)).mp h
  obtain ⟨i,hi⟩ := hc x
  have h₀ := (hpos i x).mpr hi
  have h₁ := step i h₀
  have h₂ := step (i+1) h₁
  refine ⟨x,fun j ↦ (hpos j x).mp ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂

end HNCluster
