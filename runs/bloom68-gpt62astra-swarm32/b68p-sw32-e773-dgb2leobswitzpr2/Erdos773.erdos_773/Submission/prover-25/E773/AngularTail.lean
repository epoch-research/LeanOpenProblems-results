import Submission.E773.FourierSieve

/-! # Averaged, high-denominator tail from grid incidences

The angle family appears only in its positive integers `den i`, their uniform upper bound,
and the maximum fraction divisible by a tested denominator above the cutoff. In particular,
any permissible choice of parametric grids can be used without modifying the Fourier proof.
-/
namespace E773
noncomputable section
open scoped BigOperators
set_option linter.style.openClassical false in
open Classical in

/-- Generic incidence transfer on a finite ambient grid: counting fibers and exchanging sums
turns a pointwise overlap bound into an averaged mass bound for all nonnegative measures. -/
theorem avg_sum_subset_le {ι κ : Type*} (A : Finset ι) (G : Finset κ)
    (E : ι → Finset κ) (g : κ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hE : ∀ i ∈ A, E i ⊆ G) (hg : ∀ v ∈ G, 0 ≤ g v)
    (hov : ∀ v ∈ G, ((A.filter (fun i => v ∈ E i)).card : ℝ) ≤ ρ*A.card) :
    avg A (fun i => ∑ v ∈ E i, g v) ≤ ρ * ∑ v ∈ G, g v := by
  classical
  by_cases ha : A.Nonempty
  · have hpos : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
    apply (div_le_iff₀ hpos).2
    calc
      ∑ i ∈ A, ∑ v ∈ E i, g v = ∑ i ∈ A, ∑ v ∈ G, if v ∈ E i then g v else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, iff_and_self]
        exact fun hv => hE i hi hv
      _ = ∑ v ∈ G, ((A.filter (fun i => v ∈ E i)).card : ℝ) * g v := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]; simp
      _ ≤ ∑ v ∈ G, (ρ*A.card)*g v := Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_right (hov v hv) (hg v hv)
      _ = _ := by rw [← Finset.mul_sum]; ring
  · simp only [Finset.not_nonempty_iff_eq_empty.mp ha, avg, Finset.sum_empty, Finset.card_empty,
      Nat.cast_zero, div_zero]
    exact mul_nonneg hρ (Finset.sum_nonneg hg)

open Classical in
/-- Abstract high-alias estimate. The natural-number condition in `hcount` concerns
only divisibility of each frame denominator. No harmonic analysis is left downstream. -/
theorem angularTail_le {ι : Type*} (A : Finset ι) (den : ι → ℕ) (N R Q : ℕ)
    (hN : 0 < N) (hR : R^4 ≤ N) (hden : ∀ i ∈ A, 0 < den i ∧ den i ≤ R)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcount : ∀ q : ℕ, Q < q → q ≤ R →
      ((A.filter (fun i => q ∣ den i)).card : ℝ) ≤ ρ*A.card)
    (F : CF) (s : T) :
    avg A (fun i => ∑ v ∈ (torsionGrid (den i)).filter (Q < addOrderOf ·), ‖hat N F (s+v)‖^2) ≤
      ρ*(4*(∑ n ∈ box N, ‖F n‖^2)/(N:ℝ)) := by
  classical
  let G := (fareyGrid R).filter (Q < addOrderOf ·)
  let E := fun i => (torsionGrid (den i)).filter (Q < addOrderOf ·)
  have hincl : ∀ i ∈ A, E i ⊆ G := by
    intro i hi v hv
    obtain ⟨hmem,hlarge⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨mem_fareyGrid_iff.mpr ⟨den i, (hden i hi).1, (hden i hi).2, hmem⟩,hlarge⟩
  have hover : ∀ v ∈ G, ((A.filter (fun i => v ∈ E i)).card : ℝ) ≤ ρ*A.card := by
    intro v hv
    obtain ⟨hmem,hlarge⟩ := Finset.mem_filter.mp hv
    obtain ⟨q,hqpos,hqR,hvq⟩ := mem_fareyGrid_iff.mp hmem
    have hord := addOrderOf_of_mem_torsionGrid hqpos hvq
    have hsub : A.filter (fun i => v ∈ E i) ⊆ A.filter (fun i => addOrderOf v ∣ den i) := by
      intro i hi
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi, (addOrderOf_of_mem_torsionGrid (hden i hi).1
        (Finset.mem_filter.mp he).1).2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (hcount _ hlarge ((Nat.le_of_dvd hqpos hord.2).trans hqR))
  apply (avg_sum_subset_le A G E (fun v => ‖hat N F (s+v)‖^2) ρ hρ hincl
    (fun _ _ => sq_nonneg _) (by
      intro v hv
      convert hover v hv using 5)).trans
  apply mul_le_mul_of_nonneg_left _ hρ
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    (sum_hat_farey_sq_le N R hN hR F s)

end
end E773
