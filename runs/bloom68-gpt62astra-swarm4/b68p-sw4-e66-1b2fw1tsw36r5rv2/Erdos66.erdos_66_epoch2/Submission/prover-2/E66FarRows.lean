import Submission.E66GateMean

/-! # A raw count from a partially tested old row

`integral_rowCount` refreshes the monitored coordinates under the *same uniform row law*,
then invokes `SitePlan.integral_gateAt_replace`. Thus the (unpriced) conditional mean is
bounded by the geometrical candidate cap times the reciprocal of the deleted prime product.
No independence between candidate sites in one address is used.
-/
noncomputable section
open Finset MeasureTheory ProbabilityTheory E66Layout
open scoped Classical
namespace E66Far

abbrev RowAt (P : SitePlan) (t : ℕ) := P.Row (t,0,0)

def rowCount (P : SitePlan) (t : ℕ) (S : Finset ℕ) (r : RowAt P t) :=
  (S.filter fun a ↦ P.PassAt t a r).card

def frozenCount (P : SitePlan) (t : ℕ) (D : Finset Link) (S : Finset ℕ) (r : RowAt P t) :=
  (S.filter fun a ↦ P.FrozenPass t a D r).card

/-- Only deleted, active, physical links cost a reciprocal prime. -/
def testedProduct (P : SitePlan) (t : ℕ) (D : Finset Link) := P.primeProduct (D ∩ P.activeLinks t)

theorem testedProduct_pos (P : SitePlan) (t : ℕ) (D : Finset Link) : 0 < testedProduct P t D :=
  P.primeProduct_pos _

/-- Charge only the log-probability savings of active physical coordinates. The costs
can be different (e.g. two native graphs inside a compound promoted slot). -/
theorem exp_sum_le_testedProduct (P : SitePlan) (t : ℕ) (D : Finset Link) (cost : Link → ℝ)
    (h : ∀ e ∈ D ∩ P.activeLinks t, Real.exp (cost e) ≤ P.prime e.bits) :
    Real.exp (∑ e ∈ D ∩ P.activeLinks t, cost e) ≤ testedProduct P t D := by
  rw [Real.exp_sum]
  exact prod_le_prod (fun _ _ ↦ (Real.exp_pos _).le) h

theorem exp_card_le_testedProduct (P : SitePlan) (t : ℕ) (D : Finset Link) {w : ℝ}
    (h : ∀ e ∈ D ∩ P.activeLinks t, Real.exp w ≤ P.prime e.bits) :
    Real.exp (((D ∩ P.activeLinks t).card : ℝ) * w) ≤ testedProduct P t D := by
  simpa using exp_sum_le_testedProduct P t D (fun _ ↦ w) h

theorem rowCount_le_frozenCount (P : SitePlan) (t : ℕ) (D : Finset Link) (S : Finset ℕ) (r : RowAt P t) :
    rowCount P t S r ≤ frozenCount P t D S r :=
  card_le_card (fun _ ha ↦ mem_filter.mpr ⟨(mem_filter.mp ha).1, fun e _ ↦ (mem_filter.mp ha).2 e⟩)

private theorem uniform_avg {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype X] (f : X → ℝ) : (∫ x, f x ∂uniformOn Set.univ) = (∑ x, f x) / Fintype.card X := by
  rw [integral_fintype Integrable.of_finite, sum_div]
  simp [measureReal_def, uniformOn_univ, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem uniform_pair_avg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Fintype X] [Fintype Y]
    (g : X × Y → ℝ) :
    (∫ x, ∫ y, g (x,y) ∂uniformOn Set.univ ∂uniformOn Set.univ) =
      (∑ z, g z) / Fintype.card Y / Fintype.card X := by
  simp_rw [uniform_avg, Fintype.sum_prod_type g, sum_div]

/-- A literal permutation of the two independent finite draws. Off-layout entries in `D`
(if supplied) are simply retained in the second table. -/
private def rowSwap (P : SitePlan) (t : ℕ) (D : Finset Link) :
    Equiv.Perm (RowAt P t × P.MonitorRow D) :=
  let f (z : RowAt P t × P.MonitorRow D) : RowAt P t × P.MonitorRow D :=
    (P.replaceRow t 0 D z.1 z.2,
      fun e ↦ if he : e.val ∈ (P.layout t).links then z.1 ⟨e.val,he⟩ else z.2 e)
  have h : Function.Involutive f := by
    intro z
    apply Prod.ext <;> funext e
    · by_cases he : e.val ∈ D <;> simp [f, SitePlan.replaceRow, he, e.2]
    · by_cases he : e.val ∈ (P.layout t).links <;> simp [f, SitePlan.replaceRow, he, e.2]
  ⟨f,f,h,h⟩

/-- Refreshing any subrow of an independent uniform row preserves its law for integration. -/
theorem integral_refresh (P : SitePlan) (t : ℕ) (D : Finset Link) (g : RowAt P t → ℝ) :
    (∫ r : RowAt P t, ∫ u : P.MonitorRow D, g (P.replaceRow t 0 D r u) ∂uniformOn Set.univ
      ∂uniformOn Set.univ) = ∫ r, g r ∂uniformOn Set.univ := by
  let F (z : RowAt P t × P.MonitorRow D) := g z.1
  calc
    _ = ∫ r : RowAt P t, ∫ u : P.MonitorRow D, F (r,u) ∂uniformOn Set.univ ∂uniformOn Set.univ := by
      exact (uniform_pair_avg (F ∘ rowSwap P t D)).trans ((congrArg
        (fun x : ℝ ↦ x / Fintype.card (P.MonitorRow D) / Fintype.card (RowAt P t))
        (Fintype.sum_equiv (rowSwap P t D) (F ∘ rowSwap P t D) F (fun _ ↦ rfl))).trans
        (uniform_pair_avg F).symm)
    _ = _ := by simp [F]

private theorem rowCount_eq_sum (P : SitePlan) (t : ℕ) (S : Finset ℕ) (r : RowAt P t) :
    (rowCount P t S r : ℝ) = ∑ a ∈ S, P.gateAt t a r := (sum_boole ..).symm

/-- Exact (not priced) count across all sites of a row with arbitrary other links frozen.
`S` may already have been restricted by any fixed table at the other endpoint. -/
theorem integral_rowCount (P : SitePlan) (t : ℕ) (D : Finset Link) (S : Finset ℕ)
    (hd : ∀ a ∈ S, P.DenomsNonzero t a (D ∩ P.activeLinks t)) :
    (∫ r : RowAt P t, (rowCount P t S r : ℝ) ∂uniformOn Set.univ) =
      (∫ r : RowAt P t, (frozenCount P t D S r : ℝ) ∂uniformOn Set.univ) / testedProduct P t D := by
  rw [← integral_refresh P t D, ← integral_div]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r
  calc
    _ = ∫ u : P.MonitorRow D, ∑ a ∈ S, P.gateAt t a (P.replaceRow t a D r u) ∂uniformOn Set.univ :=
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦ rowCount_eq_sum P t S (P.replaceRow t 0 D r u))
    _ = ∑ a ∈ S, ∫ u : P.MonitorRow D, P.gateAt t a (P.replaceRow t a D r u) ∂uniformOn Set.univ :=
      integral_finsetSum S (fun _ _ ↦ Integrable.of_finite)
    _ = ∑ a ∈ S, (if P.FrozenPass t a D r then 1 else 0 : ℝ) * (testedProduct P t D)⁻¹ :=
      sum_congr rfl fun a ha ↦ P.integral_gateAt_replace t a D r (hd a ha)
    _ = _ := by rw [← sum_mul, sum_boole]; exact (div_eq_mul_inv ..).symm

theorem integral_rowCount_le (P : SitePlan) (t : ℕ) (D : Finset Link) (S : Finset ℕ)
    (hd : ∀ a ∈ S, P.DenomsNonzero t a (D ∩ P.activeLinks t)) {C : ℕ}
    (hC : ∀ r, frozenCount P t D S r ≤ C) :
    (∫ r : RowAt P t, (rowCount P t S r : ℝ) ∂uniformOn Set.univ) ≤ C / testedProduct P t D := by
  rw [integral_rowCount P t D S hd]
  apply div_le_div_of_nonneg_right _ (testedProduct_pos P t D).le
  exact (integral_mono Integrable.of_finite (integrable_const (C : ℝ))
    (fun r ↦ Nat.cast_le.mpr (hC r))).trans_eq (by simp)

end E66Far
