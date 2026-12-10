import Submission.Erdos713.Spectator

/-! # Numerical controller-pair losses from the original candidate lists -/

namespace E713.RoleMate

open Finset
open scoped Classical BigOperators

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The dual neighborhood of the near relation, as a set of ambient vertices. -/
noncomputable def danger (near : W → Finset V) (x : V) : Finset W := univ.filter fun w ↦ x ∈ near w

omit [Fintype V] in
@[simp] theorem mem_danger {near : W → Finset V} {w : W} {x : V} : w ∈ danger near x ↔ x ∈ near w := by
  simp [danger]

/-- Fraction of raw controller candidates at port `x` carrying a mark dangerous at `y`.
The denominator is the uniform upper bound on the degrees, not the local degree. -/
noncomputable def loss (Δ : ℝ) (N : V → Finset W) (raw : V → W → Finset W) (near : W → Finset V)
    (x y : V) : ℝ := (((N x).filter fun z ↦ ¬Disjoint (raw x z) (danger near y)).card : ℝ) / Δ

omit [Fintype V] in
theorem loss_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (N : V → Finset W) (raw : V → W → Finset W)
    (near : W → Finset V) (x y : V) : 0 ≤ loss Δ N raw near x y := div_nonneg (by positivity) hΔ

omit [Fintype V] in
theorem bad_count {Δ δ : ℝ} (hΔ : 0 < Δ) (N : V → Finset W) (raw : V → W → Finset W)
    (near : W → Finset V) {x y : V} (h : loss Δ N raw near x y ≤ δ) :
    ((N x).filter (fun z ↦ ¬Disjoint (raw x z) (danger near y))).card ≤ ⌊δ * Δ⌋₊ :=
  Nat.le_floor ((div_le_iff₀ hΔ).mp h)

/-- Averaging a controller loss over an unrelated test port costs at most the footprint size
times the near-set size, divided by the number of ports. -/
theorem avg_loss {Δ : ℝ} (hΔ : 0 < Δ) (N : V → Finset W) (raw : V → W → Finset W)
    (near : W → Finset V) (L J : ℕ) (x : V) (hN : ((N x).card : ℝ) ≤ Δ)
    (hR : ∀ z ∈ N x, (raw x z).card ≤ L) (hJ : ∀ w, (near w).card ≤ J) :
    (𝔼 y, loss Δ N raw near x y) ≤ (L : ℝ)*J/Fintype.card V := by
  classical
  let C := {z // z ∈ N x}
  have hs (y : V) : (∑ z : C, if ∃ w ∈ raw x z, y ∈ near w then Δ⁻¹ else 0) = loss Δ N raw near x y := by
    rw [sum_coe_sort (N x) (fun z ↦ if ∃ w ∈ raw x z, y ∈ near w then Δ⁻¹ else 0), ←sum_filter]
    simp only [sum_const, nsmul_eq_mul, loss, div_eq_mul_inv]
    congr 2
    apply congrArg Finset.card
    apply filter_congr
    simp only [not_disjoint_iff, mem_danger, implies_true]
  simp_rw [←hs]
  refine (RoleSelect.spectator_marks (X:=C) (fun _ ↦ Δ⁻¹) (fun z ↦ raw x z) near (C:=1) L J
    (fun _ ↦ inv_nonneg.mpr hΔ.le) ?_ (fun z _ ↦ hR z z.prop) hJ).trans_eq (mul_one _)
  simpa [C, ← div_eq_mul_inv, div_le_one hΔ] using hN

end E713.RoleMate
