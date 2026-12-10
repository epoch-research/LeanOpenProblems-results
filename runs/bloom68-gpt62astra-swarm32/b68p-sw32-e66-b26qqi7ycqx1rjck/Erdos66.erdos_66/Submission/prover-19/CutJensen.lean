import FormalConjecturesUtil

/-!
# Jensen bounds for random cuts

Color every vertex independently and uniformly in `Bool`. A loop-free edge has
four equally likely ordered endpoint color pairs. Thus its contribution to an
ordinary cut has mean `w / 2`, and to a `true → false` cut has mean `w / 4`.
These are marginal statements: distinct indexed edges may share endpoints or
repeat, and neither the edge weights nor the exponential tilt has a sign restriction.
-/

namespace Erdos66.CutJensen

open scoped BigOperators

/-- Uniform average over a finite type, as a normalized finite sum. -/
noncomputable def uniformAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private lemma uniformAvg_sum {α E : Type*} [Fintype α] [Fintype E] (f : α → E → ℝ) :
    uniformAvg (fun a ↦ ∑ e, f a e) = ∑ e, uniformAvg (fun a ↦ f a e) := by
  unfold uniformAvg
  rw [Finset.sum_comm, Finset.sum_div]

private lemma uniformAvg_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformAvg (fun a ↦ c * f a) = c * uniformAvg f := by
  simp only [uniformAvg, ← Finset.mul_sum, mul_div_assoc]

/-- Finite Jensen for the exponential and uniform weights. -/
theorem exp_uniformAvg_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    Real.exp (uniformAvg f) ≤ uniformAvg (fun a ↦ Real.exp (f a)) := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [uniformAvg, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using
    convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : α ↦ (Fintype.card α : ℝ)⁻¹)
      (p := f) (fun _ _ ↦ by positivity) (by simp [nsmul_eq_mul, hn]) (fun _ _ ↦ Set.mem_univ _)

section Coloring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The joint law of the colors at two distinct vertices is uniform on `Bool × Bool`. -/
theorem uniformAvg_two_colors {u v : V} (huv : u ≠ v) (f : Bool → Bool → ℝ) :
    uniformAvg (fun z : V → Bool ↦ f (z u) (z v)) =
      (f true true + f true false + f false true + f false false) / 4 := by
  let v' : {i : V // i ≠ u} := ⟨v, huv.symm⟩
  let R := {j : {i : V // i ≠ u} // j ≠ v'} → Bool
  -- Split a coloring into the ordered pair of colors and the remaining coloring.
  let split : (V → Bool) ≃ (Bool × Bool) × R :=
    ((Equiv.funSplitAt u Bool).trans ((Equiv.refl Bool).prodCongr (Equiv.funSplitAt v' Bool))).trans
      (Equiv.prodAssoc _ _ _).symm
  calc
    _ = (𝔼 p : (Bool × Bool) × R, f p.1.1 p.1.2) := by
      rw [uniformAvg, ← Fintype.expect_eq_sum_div_card]
      exact Fintype.expect_equiv split _ _ (fun _ ↦ rfl)
    _ = (𝔼 p : Bool × Bool, 𝔼 _ : R, f p.1 p.2) := Finset.expect_product _ _ _
    _ = _ := by
      simp_rw [Fintype.expect_const]
      simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.card_prod, Fintype.card_bool]
      push_cast
      ring

/-- A loop-free edge crosses with probability `1/2` (take `w = 1`). -/
theorem uniformAvg_crossing {u v : V} (huv : u ≠ v) (w : ℝ) :
    uniformAvg (fun z : V → Bool ↦ if z u ≠ z v then w else 0) = w / 2 := by
  rw [uniformAvg_two_colors huv (fun a b ↦ if a ≠ b then w else 0)]
  simp
  ring

/-- A loop-free edge crosses from `true` to `false` with probability `1/4` (take `w = 1`). -/
theorem uniformAvg_oriented {u v : V} (huv : u ≠ v) (w : ℝ) :
    uniformAvg (fun z : V → Bool ↦ if z u = true ∧ z v = false then w else 0) = w / 4 := by
  rw [uniformAvg_two_colors huv (fun a b ↦ if a = true ∧ b = false then w else 0)]
  simp

end Coloring

variable {E V : Type*} [Fintype E]

/-- Sum of the weights of edges whose endpoints have different colors. -/
noncomputable def cutSum (v1 v2 : E → V) (w : E → ℝ) (z : V → Bool) : ℝ :=
  ∑ e, if z (v1 e) ≠ z (v2 e) then w e else 0

/-- Sum of the weights of edges directed from a `true` vertex to a `false` vertex. -/
noncomputable def oneCutSum (v1 v2 : E → V) (w : E → ℝ) (z : V → Bool) : ℝ :=
  ∑ e, if z (v1 e) = true ∧ z (v2 e) = false then w e else 0

variable [Fintype V] [DecidableEq V] (v1 v2 : E → V) (h : ∀ e, v1 e ≠ v2 e) (w : E → ℝ)
include h

/-- The mean of the ordinary cut sum, by linearity over the edge index. -/
theorem uniformAvg_cutSum : uniformAvg (cutSum v1 v2 w) = (∑ e, w e) / 2 := by
  unfold cutSum
  rw [uniformAvg_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ ↦ uniformAvg_crossing (h e) (w e)

/-- The mean of the oriented cut sum, by linearity over the edge index. -/
theorem uniformAvg_oneCutSum : uniformAvg (oneCutSum v1 v2 w) = (∑ e, w e) / 4 := by
  unfold oneCutSum
  rw [uniformAvg_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ ↦ uniformAvg_oriented (h e) (w e)

/-- Ordinary random-cut Jensen bound, pointwise in the signed weights and tilt. -/
theorem exp_sum_le_avg_cut (t : ℝ) :
    Real.exp (t * ∑ e, w e) ≤
      (∑ z : V → Bool, Real.exp (2 * t * cutSum v1 v2 w z)) / (Fintype.card (V → Bool) : ℝ) := by
  calc
    _ = Real.exp (uniformAvg (fun z ↦ 2 * t * cutSum v1 v2 w z)) := by
      rw [uniformAvg_mul, uniformAvg_cutSum v1 v2 h w]
      congr 1
      ring
    _ ≤ _ := exp_uniformAvg_le _

/-- Oriented random-cut Jensen bound. Only `true → false` edges enter the exponential. -/
theorem exp_sum_le_avg_oneCut (t : ℝ) :
    Real.exp (t * ∑ e, w e) ≤
      (∑ z : V → Bool, Real.exp (4 * t * oneCutSum v1 v2 w z)) / (Fintype.card (V → Bool) : ℝ) := by
  calc
    _ = Real.exp (uniformAvg (fun z ↦ 4 * t * oneCutSum v1 v2 w z)) := by
      rw [uniformAvg_mul, uniformAvg_oneCutSum v1 v2 h w]
      congr 1
      ring
    _ ≤ _ := exp_uniformAvg_le _

end Erdos66.CutJensen
