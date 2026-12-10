import Mathlib

/-! # First-positive rounding of relaxed colorings -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace HNRecolor

/-- Relaxed color weights with no monochromatic edge for the displacement law `σ`. -/
def Feas {n : ℕ} (σ : Measure ℂ) (Ω : Set ℂ) (p : Fin n → ℂ → ℝ) : Prop :=
  (∀ i, Measurable (p i)) ∧
  (∀ i, ∀ᵐ x ∂volume, 0 ≤ p i x) ∧
  (∀ᵐ x ∂volume, ∑ i, p i x = Ω.indicator (fun _ => 1) x) ∧
  (∀ i, ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, p i x * p i (x - u) = 0)

/-- The real-valued indicator of a color class. -/
def ind (A : Set ℂ) : ℂ → ℝ := A.indicator (fun _ => 1)

/-- Round to the first positive color. The last color is used only where its relaxed
weight is already one, up to a volume-null set. -/
theorem exists_round {k : ℕ} {σ : Measure ℂ} {Ω : Set ℂ} {p : Fin (k + 1) → ℂ → ℝ}
    (hΩ : IsOpen Ω) (h : Feas σ Ω p) :
    ∃ A : Fin (k + 1) → Set ℂ,
      (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ i, A i ⊆ Ω) ∧
      (∀ᵐ x ∂volume, x ∈ Ω → ∃ i, x ∈ A i) ∧
      Feas σ Ω (fun i => ind (A i)) ∧
      (∀ᵐ x ∂volume, ind (A (Fin.last k)) x ≤ p (Fin.last k) x) := by
  classical
  obtain ⟨hm, hn, hs, he⟩ := h
  let A (i : Fin (k + 1)) : Set ℂ :=
    {x | x ∈ Ω ∧ 0 < p i x ∧ ∀ j < i, ¬ 0 < p j x}
  have hmeas (i) : MeasurableSet (A i) := by
    have hprev : MeasurableSet {x : ℂ | ∀ j < i, ¬ 0 < p j x} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_lt measurable_const (hm j)).compl
    exact hΩ.measurableSet.inter ((measurableSet_lt measurable_const (hm i)).inter hprev)
  have hdisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2.2 i hlt hxi.2.1
    · exact hxi.2.2 j hgt hxj.2.1
  have hsub (i) : A i ⊆ Ω := fun _ hx => hx.1
  have hnall : ∀ᵐ x ∂volume, ∀ i, 0 ≤ p i x := ae_all_iff.2 hn
  have hcov : ∀ᵐ x ∂volume, x ∈ Ω → ∃ i, x ∈ A i := by
    filter_upwards [hnall, hs] with x hnx hsx
    intro hx
    have hpos : 0 < ∑ i, p i x := by rw [hsx, Set.indicator_of_mem hx]; exact zero_lt_one
    obtain ⟨j, -, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hnx i)).mp hpos
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i : Fin (k + 1) | 0 < p i x} ⟨j, hj⟩
    exact ⟨i, hx, hi, fun j hji hj => hmin j hj hji⟩
  refine ⟨A, hmeas, hdisj, hsub, hcov, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i => measurable_const.indicator (hmeas i)
  · intro i
    exact ae_of_all _ fun x => by by_cases hi : x ∈ A i <;> simp [ind, hi]
  · filter_upwards [hcov] with x hcx
    by_cases hx : x ∈ Ω
    · obtain ⟨i, hi⟩ := hcx hx
      calc
        ∑ j, ind (A j) x = ind (A i) x := Fintype.sum_eq_single i fun j hji =>
          Set.indicator_of_notMem ((hdisj hji.symm).notMem_of_mem_left hi) _
        _ = Ω.indicator (fun _ => 1) x := by simp [ind, hi, hx]
    · have hnot (i) : x ∉ A i := fun hi => hx (hsub i hi)
      simp [ind, hnot, hx]
  · intro i
    filter_upwards [he i] with x hex
    filter_upwards [hex] with u heu
    by_cases hxi : x ∈ A i
    · have hxu : x - u ∉ A i := fun hy => (mul_pos hxi.2.1 hy.2.1).ne' heu
      simp [ind, hxu]
    · simp [ind, hxi]
  · filter_upwards [hnall, hs] with x hnx hsx
    by_cases hl : x ∈ A (Fin.last k)
    · have hzero (j : Fin (k + 1)) (hj : j ≠ Fin.last k) : p j x = 0 :=
        le_antisymm (not_lt.mp (hl.2.2 j (Fin.lt_last_iff_ne_last.2 hj))) (hnx j)
      have hsingle : ∑ i, p i x = p (Fin.last k) x := Fintype.sum_eq_single _ hzero
      have hlast : p (Fin.last k) x = 1 :=
        hsingle.symm.trans (by simpa only [Set.indicator_of_mem hl.1] using hsx)
      simp [ind, hl, hlast]
    · simpa [ind, hl] using hnx (Fin.last k)

#print axioms exists_round
end HNRecolor
