import Submission.FrameRectBad
import Submission.FrameLag
import Submission.FrameGCD

/-! # The law of an actual short row and its conditional lag

The two input caps are spent on a *single* triple when bounding a lag atom.
In the gcd sieve we instead sum out the conditional draw and use its true row
marginal `rowMass`. Neither step assumes the conditional law is row-independent.
-/

noncomputable section
namespace Erdos773.FrameRectBad
open Finset FrameLag
open scoped BigOperators

/-- Original, possibly masked, probability of a triple. -/
def joint (p : Row → ℝ) (q : Row → ℤ → ℝ) (x : Triple) : ℝ := p (row x) * q (row x) x.2.2

/-- The actual row marginal after summing over that row's conditional support. -/
def rowMass (A : Row → Finset ℤ) (p : Row → ℝ) (q : Row → ℤ → ℝ) (u : Row) : ℝ :=
  p u * ∑ a ∈ A u, q u a

/-- These are exactly the finite law and atom hypotheses; `q` may depend on `u`. -/
structure DrawLaw (U : Finset Row) (A : Row → Finset ℤ) (p : Row → ℝ) (q : Row → ℤ → ℝ)
    (K D H₀ N : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  D_pos : 0 < D
  H₀_pos : 0 < H₀
  scale : D * H₀ = N
  row_nonneg : ∀ u ∈ U, 0 ≤ p u
  row_subprob : ∑ u ∈ U, p u ≤ 1
  row_cap : ∀ u ∈ U, p u ≤ K/D
  cond_nonneg : ∀ u ∈ U, ∀ a ∈ A u, 0 ≤ q u a
  cond_subprob : ∀ u ∈ U, ∑ a ∈ A u, q u a ≤ 1
  cond_cap : ∀ u ∈ U, ∀ a ∈ A u, q u a ≤ K/H₀

/-- Unfiltered sum reindexing works for any observable, including indicators of events. -/
theorem sum_triplesOf {V : Type*} [AddCommMonoid V] (U : Finset Row) (A : Row → Finset ℤ) (f : Triple → V) :
    ∑ x ∈ triplesOf U A, f x = ∑ u ∈ U, ∑ a ∈ A u, f (u.1,u.2,a) := by
  unfold triplesOf; rw [sum_map, sum_sigma]; rfl

theorem sum_joint (U : Finset Row) (A : Row → Finset ℤ) (p : Row → ℝ) (q : Row → ℤ → ℝ) :
    ∑ x ∈ triplesOf U A, joint p q x = ∑ u ∈ U, rowMass A p q u := by
  rw [sum_triplesOf]; simp only [rowMass, joint, row, mul_sum]

/-- Exact pushforward, not a comparison with a fictitious independent row mask. -/
theorem sum_joint_row_filter (U : Finset Row) (A : Row → Finset ℤ) (p : Row → ℝ)
    (q : Row → ℤ → ℝ) (P : Row → Prop) [DecidablePred P] :
    (∑ x ∈ triplesOf U A with P (row x), joint p q x) = ∑ u ∈ U with P u, rowMass A p q u := by
  rw [sum_filter, sum_triplesOf, sum_filter]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases hu : P u <;> simp [row, joint, rowMass, hu, mul_sum]

variable {U : Finset Row} {A : Row → Finset ℤ} {p : Row → ℝ} {q : Row → ℤ → ℝ} {K D H₀ N : ℝ}

theorem DrawLaw.N_pos (L : DrawLaw U A p q K D H₀ N) : 0 < N := L.scale ▸ mul_pos L.D_pos L.H₀_pos

theorem DrawLaw.joint_nonneg (L : DrawLaw U A p q K D H₀ N) (x : Triple) (hx : x ∈ triplesOf U A) :
    0 ≤ joint p q x := by
  obtain ⟨hu,ha⟩ := mem_triplesOf.mp hx
  exact mul_nonneg (L.row_nonneg _ hu) (L.cond_nonneg _ hu _ ha)

theorem DrawLaw.rowMass_nonneg (L : DrawLaw U A p q K D H₀ N) (u : Row) (hu : u ∈ U) :
    0 ≤ rowMass A p q u := mul_nonneg (L.row_nonneg u hu) (sum_nonneg (L.cond_nonneg u hu))

theorem DrawLaw.rowMass_le (L : DrawLaw U A p q K D H₀ N) (u : Row) (hu : u ∈ U) :
    rowMass A p q u ≤ p u := mul_le_of_le_one_right (L.row_nonneg u hu) (L.cond_subprob u hu)

theorem DrawLaw.joint_subprob (L : DrawLaw U A p q K D H₀ N) : ∑ x ∈ triplesOf U A, joint p q x ≤ 1 := by
  rw [sum_joint]; exact (sum_le_sum L.rowMass_le).trans L.row_subprob

/-- The uniform lag cap, now for *every* integer including 0 and values outside the lag range.
Nonzero support is essential: the divisor estimate is used only on inhabited nonzero fibers. -/
theorem DrawLaw.lag_atom_le (L : DrawLaw U A p q K D H₀ N) (i : Fin 3) {T : ℝ}
    (hnz : ∀ x ∈ triplesOf U A, lag i x ≠ 0)
    (hT : ∀ x ∈ triplesOf U A, ((lag i x).natAbs.divisors.card : ℝ) ≤ T) (t : ℤ) :
    (∑ x ∈ triplesOf U A with lag i x = t, joint p q x) ≤ 4 * T^2 * K^2 / N := by
  let X := triplesOf U A
  change (∑ x ∈ fiber i t X, joint p q x) ≤ _
  by_cases h : (fiber i t X).Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨hzX,he⟩ := mem_fiber.mp hz
    have ht : t ≠ 0 := he ▸ hnz z hzX
    apply (nonzero_marginal i X ht p q L.K_nonneg L.D_pos L.H₀_pos L.scale
      (fun x hx ↦ L.row_cap _ (mem_triplesOf.mp hx).1) (fun x hx ↦
        ⟨L.cond_nonneg _ (mem_triplesOf.mp hx).1 _ (mem_triplesOf.mp hx).2,
         L.cond_cap _ (mem_triplesOf.mp hx).1 _ (mem_triplesOf.mp hx).2⟩)).trans
    have hτ := he ▸ hT z hzX
    have hN := L.N_pos
    gcongr
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    have hN := L.N_pos; positivity

/-- The bad-pair predicate from the six good-pair tests; strict inequality at `B`. -/
abbrev gcdBad (B : ℕ) (x y : Triple) : Prop := B < (FrameBox.key (row x)).gcd (FrameBox.key (row y))

/-- One actual bad-pair marginal, uniform in the frozen triple `y`. A row envelope `W`
may bound the exact marginal from above; in particular `W=p` works for any conditional
subprobability. The external key must be nonzero, not necessarily at most the box radius. -/
theorem DrawLaw.bad_atom_le (L : DrawLaw U A p q K D H₀ N) {R M B : ℕ} {Kbox C τMax : ℝ}
    (hM : 0 < M) (hB : 0 < B) (hBR : B^2 ≤ R) (hbox : U ⊆ FrameBox.box R ×ˢ FrameBox.box R)
    (hg : ∀ u ∈ U, FrameBox.Good u) (hK : 0 ≤ Kbox) (hR : (R : ℝ) ≤ Kbox*M) (hC : 0 ≤ C)
    (W : Row → ℝ) (hW : ∀ u ∈ U, rowMass A p q u ≤ W u) (hcap : ∀ u ∈ U, W u ≤ C/(M:ℝ)^2)
    (y : Triple) (hy : FrameBox.key (row y) ≠ 0) (hτ : ((FrameBox.key (row y)).divisors.card : ℝ) ≤ τMax) :
    (∑ x ∈ triplesOf U A with gcdBad B x y, joint p q x) ≤ 54 * Kbox^2 * C * τMax^4 / B := by
  let k := FrameBox.key (row y)
  rw [sum_joint_row_filter U A p q (fun u ↦ B < (FrameBox.key u).gcd k)]
  calc
    _ ≤ ∑ u ∈ FrameBox.badRows U B k, rowMass A p q u := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun u hu _ ↦ L.rowMass_nonneg u (mem_filter.mp hu).1)
      intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.le⟩
    _ ≤ ∑ u ∈ FrameBox.badRows U B k, W u := sum_le_sum fun u hu ↦ hW u (mem_filter.mp hu).1
    _ ≤ 54 * Kbox^2 * C * (k.divisors.card:ℝ)^4 / B :=
      FrameBox.badRows_mass U hM hB hBR hy hbox hg W hK hR hC hcap
    _ ≤ _ := by gcongr

end Erdos773.FrameRectBad
end
