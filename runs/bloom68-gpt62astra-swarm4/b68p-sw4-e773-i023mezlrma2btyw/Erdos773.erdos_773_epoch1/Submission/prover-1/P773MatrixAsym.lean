import Submission.P773AtomicGram
import Submission.Scales773

/-!
# From the finite chirp matrix estimate to a power-small error

`FiniteMatrix C` is a hypothesis with the finite theorem's full telescope; this module
assumes no such bound as an axiom. List lengths, parameters, and coefficients may all
vary with the index. The only size estimate on a list is subpower growth of its ℓ¹ mass.
-/

namespace P773MatrixAsym
open Filter Scales773 P773AtomicGram
noncomputable section

/-- The finite input; the exponent in the scale condition is a **natural** power. -/
abbrev FiniteMatrix (C : ℕ) : Prop :=
  ∀ {P N : ℕ} {U : Finset GaussianInt} {K : ℝ},
    2 ≤ K → K ^ C ≤ (P : ℝ) → N = P ^ 32 → P773KernelBounds.Shell P U →
    (P : ℝ) ≤ K * U.card → ∀ {m : ℕ} (a : Fin m → ℂ) (p : Fin m → Param),
    (1 / 25 : ℝ) * ‖weighted a (fun i => muPair N (p i))‖ ^ 2 -
      (4096 / K) * (l1 a) ^ 2 ≤ (quad a (fun i j => native P N U true (p i) (p j))).re

/-- The slack in the exponent makes `budget C P ^ C = P^(1/2)` for positive `C`. -/
def loss (C : ℕ) : ℝ := 1 / (2 * (C : ℝ))

def budget (C P : ℕ) : ℝ := (P : ℝ) ^ loss C

private lemma loss_pos {C : ℕ} (hC : 0 < C) : 0 < loss C := by
  unfold loss
  positivity

variable {ι : Type*} {V : Ultrafilter ι} {P N : ι → ℕ} {S : ι → Finset GaussianInt}

/-- At one and the same budget the lower cut, scale separation, and cardinality
condition all hold. Only richness at `δ = loss C` is used. -/
theorem eventually_budget {C : ℕ} (hC : 0 < C) (hP : Tendsto P V atTop)
    (rich : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in V, (P i : ℝ) ^ (1 - δ) ≤ (S i).card) :
    ∀ᶠ i in V, 2 ≤ budget C (P i) ∧ budget C (P i) ^ C ≤ (P i : ℝ) ∧
      (P i : ℝ) ≤ budget C (P i) * (S i).card := by
  have hP' : Tendsto (fun i => (P i : ℝ)) V atTop := tendsto_natCast_atTop_atTop.comp hP
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  have he : loss C * (C : ℝ) = 1 / 2 := by unfold loss; field_simp
  filter_upwards [hP'.eventually_ge_atTop 1, eventually_const_le_rpow hP' (loss_pos hC) 2,
    rich _ (loss_pos hC)] with i h1 hK hr
  have hp : 0 < (P i : ℝ) := zero_lt_one.trans_le h1
  refine ⟨hK, ?_, ?_⟩
  · calc
      budget C (P i) ^ C = (P i : ℝ) ^ (loss C * (C : ℝ)) :=
        (Real.rpow_mul_natCast hp.le _ _).symm
      _ ≤ (P i : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by rw [he]; norm_num)
      _ = (P i : ℝ) := Real.rpow_one _
  · calc
      (P i : ℝ) = (P i : ℝ) ^ loss C * (P i : ℝ) ^ (1 - loss C) := by
        rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
      _ ≤ budget C (P i) * (S i).card := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hp.le _)

/-- With `N=P^32`, the reciprocal budget is exactly `N^(-loss C/32)`. -/
theorem tiny_inv_budget {C : ℕ} (hC : 0 < C) (hN : ∀ i, N i = P i ^ 32) :
    Tiny V (fun i => (N i : ℝ)) (fun i => (budget C (P i))⁻¹) := by
  refine ⟨loss C / 32, div_pos (loss_pos hC) (by norm_num), Eventually.of_forall fun i => ?_⟩
  have hp : 0 ≤ (P i : ℝ) := Nat.cast_nonneg _
  change |((P i : ℝ) ^ loss C)⁻¹| ≤ (N i : ℝ) ^ (-(loss C / 32))
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hp _)), hN i, Nat.cast_pow,
    ← Real.rpow_natCast_mul hp]
  norm_num only [Nat.cast_ofNat]
  rw [show (32 : ℝ) * -(loss C / 32) = -(loss C) by ring, Real.rpow_neg hp]

/-- This is the actual normalized finite error, not a bound depending on list length. -/
theorem tiny_error {C : ℕ} (hC : 0 < C) (hP : Tendsto P V atTop)
    (hN : ∀ i, N i = P i ^ 32) {M : ι → ℝ} (hM : Subpow V (fun i => (N i : ℝ)) M) :
    Tiny V (fun i => (N i : ℝ)) (fun i => (4096 / budget C (P i)) * (M i) ^ 2) := by
  have hX : Tendsto (fun i => (N i : ℝ)) V atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    rw [funext hN]
    exact (tendsto_pow_atTop (α := ℕ) (n := 32) (by decide)).comp hP
  have ht := (Subpow.const hX 4096).mul_tiny (tiny_inv_budget hC hN) hX
  simpa only [div_eq_mul_inv] using ht.mul_subpow (hM.pow 2 hX) hX

/-- A varying finite chirp matrix on rich shells has the required eventual lower bound,
with an error `Tiny` in the *root scale* `N`. -/
theorem matrix_eventually {C : ℕ} (hC : 0 < C) (finite : FiniteMatrix C)
    (hP : Tendsto P V atTop) (hN : ∀ i, N i = P i ^ 32)
    (shell : ∀ᶠ i in V, P773KernelBounds.Shell (P i) (S i))
    (rich : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in V, (P i : ℝ) ^ (1 - δ) ≤ (S i).card)
    {m : ι → ℕ} (a : (i : ι) → Fin (m i) → ℂ) (p : (i : ι) → Fin (m i) → Param)
    (hM : Subpow V (fun i => (N i : ℝ)) (fun i => l1 (a i))) :
    ∃ e : ι → ℝ, Tiny V (fun i => (N i : ℝ)) e ∧ ∀ᶠ i in V,
      (1 / 25 : ℝ) * ‖weighted (a i) (fun j => muPair (N i) (p i j))‖ ^ 2 - e i ≤
        (quad (a i) (fun j j' => native (P i) (N i) (S i) true (p i j) (p i j'))).re := by
  refine ⟨_, tiny_error hC hP hN hM, ?_⟩
  filter_upwards [eventually_budget hC hP rich, shell] with i H hs
  exact finite H.1 H.2.1 (hN i) hs H.2.2 (a i) (p i)

end
end P773MatrixAsym
