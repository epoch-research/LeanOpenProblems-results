import Submission.TransferBinary

/-!
# From an admissible rational lattice to positive integer sum-distinct sets

Main entry points, in `Erdos1.TreeTransfer`:

* `exists_dss_family` gives positive sum-distinct sets with exactly
  `(d+1)*(k+1)` elements and actual maxima `N k`. At fixed input matrix,
  `N k / 2^(A k).card` tends to **one half** of the largest absolute
  deleted-column determinant.
* `eventually_dss_lt` is the strict-bound form, convenient for producing a witness.
* `disproof_of_arbitrarily_small` reduces the negation of the Erdős-1 bound
  to arbitrarily small admissible rational matrices. It does **not** assume
  or prove the existence of such a sequence of matrices.

All matrix inputs have rows indexed by `Fin d`, columns by `Fin (d+1)`.
`Admissible` means that each nonzero integral row combination has at least
one coordinate of absolute value at least one. For rational input this
already implies linear independence, so no separate rank proof is needed.
`minor B j = (B.submatrix id j.succAbove).det`.
-/

namespace Erdos1.TreeTransfer

open Finset Filter Matrix
open scoped Topology

variable {d : ℕ}

/-- The largest absolute maximal minor. -/
def cofactorMax (B : Rect d ℚ) : ℚ := univ.sup' univ_nonempty (fun j => |minor B j|)

theorem cofactorMax_le_iff {B : Rect d ℚ} {w : ℚ} : cofactorMax B ≤ w ↔ ∀ j, |minor B j| ≤ w := by
  simp [cofactorMax, sup'_le_iff]

theorem cofactorMax_lt_iff {B : Rect d ℚ} {w : ℚ} : cofactorMax B < w ↔ ∀ j, |minor B j| < w := by
  simp [cofactorMax, sup'_lt_iff]

/-- Positivity also holds in dimension zero, with the empty determinant convention. -/
theorem Admissible.cofactorMax_pos {B : Rect d ℚ} (h : Admissible B) : 0 < cofactorMax B := by
  by_contra! hn
  have hz (j : Fin (d+1)) : minor B j = 0 := abs_nonpos_iff.mp (cofactorMax_le_iff.mp hn j)
  have hdim : d < Module.finrank ℚ (Fin (d+1) → ℚ) := by simp
  have hli : LinearIndependent ℚ B.row := (Matrix.vecMul_injective_iff (M := B)).mp h.injective
  obtain ⟨r, hr⟩ := exists_linearIndependent_cons_of_lt_finrank hli hdim
  have hrow : LinearIndependent ℚ (augment r B).row := hr
  have hu : IsUnit (augment r B) :=
    (Matrix.vecMul_injective_iff_isUnit (A := augment r B)).mp
      ((Matrix.vecMul_injective_iff (M := augment r B)).mpr hrow)
  apply ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [Matrix.det_succ_row_zero]
  apply sum_eq_zero; intro j _
  change (-1 : ℚ)^(j : ℕ) * r j * minor B j = 0
  rw [hz, mul_zero]

/-- The exact reverse transfer in fixed dimension. Every output bound `N k`
is the *maximum*, not merely an upper bound: it belongs to the output Finset. -/
theorem exists_dss_family (B : Rect d ℚ) (hB : Admissible B) :
    ∃ (A : ℕ → Finset ℕ) (N : ℕ → ℕ),
      (∀ k, CertifiedSet (A k) (N k) ∧ N k ∈ A k ∧ (A k).card = (d+1)*(k+1)) ∧
      Tendsto (fun k => (N k : ℝ) / 2^(A k).card) atTop (𝓝 ((cofactorMax B : ℝ) / 2)) := by
  classical
  obtain ⟨a, ha, hlim⟩ := exists_digit_rows_tendsto B hB
  let q (k : ℕ) : ℕ := 2^(k+1)
  have hq : Tendsto q atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp (tendsto_add_atTop_nat 1)
  choose A j hset hmem hcard hmax using fun k => binary_expansion (a (q k)) k (ha (q k))
  let N (k : ℕ) := (a (q k) (j k)).natAbs * 2^k
  refine ⟨A, N, fun k => ⟨hset k, hmem k, hcard k⟩, ?_⟩
  let u (k : ℕ) (i : Fin (d+1)) := ((a (q k) i).natAbs : ℚ) / (q k : ℚ)^d
  have hsup : Tendsto (fun k => univ.sup' univ_nonempty (u k)) atTop (𝓝 (cofactorMax B)) :=
    Tendsto.finset_sup'_nhds_apply univ_nonempty (fun i _ => (hlim i).comp hq)
  have heq (k : ℕ) : univ.sup' univ_nonempty (u k) = u k (j k) := by
    apply le_antisymm _ (le_sup' (u k) (mem_univ (j k)))
    apply sup'_le; intro i _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hmax k i
  have hfrac (k : ℕ) : (N k : ℚ) / 2^(A k).card = u k (j k) / 2 := by
    simp only [N, u, q, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.mul_comm (d+1) (k+1), pow_mul, pow_succ]
    field_simp
  have hr : Tendsto (fun k => (N k : ℚ) / 2^(A k).card) atTop (𝓝 (cofactorMax B / 2)) := by
    simpa only [heq, ← hfrac] using hsup.div_const 2
  simpa [Function.comp_def] using Rat.continuous_coe_real.continuousAt.tendsto.comp hr

/-- Any real constant strictly above `W(B)/2` is attained as a strict upper bound,
for *every sufficiently large* binary block length. -/
theorem eventually_dss_lt (B : Rect d ℚ) (hB : Admissible B) {c : ℝ}
    (hc : (cofactorMax B : ℝ) / 2 < c) :
    ∀ᶠ k : ℕ in atTop, ∃ (A : Finset ℕ) (N : ℕ), CertifiedSet A N ∧ N ∈ A ∧
      A.card = (d+1)*(k+1) ∧ 0 < N ∧ (N : ℝ) < c * 2^A.card := by
  obtain ⟨A, N, ha, hlim⟩ := exists_dss_family B hB
  filter_upwards [hlim.eventually_lt_const hc] with k hk
  obtain ⟨hset, hmem, hcard⟩ := ha k
  exact ⟨A k, N k, hset, hmem, hcard, (mem_Icc.mp (hset.1 hmem)).1,
    (div_lt_iff₀ (by positivity)).mp hk⟩

/-- In particular the implied multiplicative constant can be chosen independently of `d`:
one may take `1` (in fact any fixed constant strictly exceeding `1/2`). -/
theorem exists_dss_lt_cofactorMax (B : Rect d ℚ) (hB : Admissible B) :
    ∃ (A : Finset ℕ) (N : ℕ), CertifiedSet A N ∧ N ∈ A ∧ 0 < A.card ∧ 0 < N ∧
      (N : ℝ) / 2^A.card < (cofactorMax B : ℝ) := by
  have hpos : (0 : ℝ) < cofactorMax B := by exact_mod_cast hB.cofactorMax_pos
  obtain ⟨k, A, N, hs, hm, hc, hp, hN⟩ := (eventually_dss_lt B hB (c := (cofactorMax B : ℝ)) (by linarith)).exists
  refine ⟨A, N, hs, hm, ?_, hp, (div_lt_iff₀ (by positivity)).mpr hN⟩
  rw [hc]; positivity

/-- Plug-in sufficient hypothesis for the negation of the Spec. This theorem is
conditional only on the lattice input, not on any subset-sum or saturation hypothesis. -/
theorem disproof_of_arbitrarily_small
    (h : ∀ w : ℚ, 0 < w → ∃ (d : ℕ) (B : Rect d ℚ), Admissible B ∧ ∀ j, |minor B j| ≤ w) :
    ¬ (∃ c > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ), CertifiedSet A N →
      N ≠ 0 → c * 2^A.card < N) := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨w, hw0, hwc⟩ := exists_rat_btwn hc
  obtain ⟨d, B, hB, hb⟩ := h w (by exact_mod_cast hw0)
  have hle : (cofactorMax B : ℝ) ≤ w := by exact_mod_cast cofactorMax_le_iff.mpr hb
  obtain ⟨k, A, N, hs, -, -, hp, hlt⟩ := (eventually_dss_lt B hB (c := c) (by linarith)).exists
  exact (hall N A hs hp.ne').not_gt hlt

end Erdos1.TreeTransfer
