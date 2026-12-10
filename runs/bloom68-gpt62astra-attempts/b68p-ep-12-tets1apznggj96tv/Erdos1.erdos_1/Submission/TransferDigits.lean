import Submission.TransferPrimitive

/-!
# Integer digit rows from rational admissible lattices

At any sufficiently large prescribed digit scale `q`, produce an integer normal
with no nonzero relation in the open box of radius `q`. Its largest absolute
entry divided by `q^d` can be bounded by any strict upper bound on the absolute
maximal minors of the input. No bound on the denominator or the dimension is
used in the leading constant.
-/

namespace Erdos1.TreeTransfer

open Matrix Filter Finset
open scoped Topology

variable {d : ℕ}

/-- Rational open-cube admissibility, expressed by a coordinate witness. -/
def Admissible (B : Rect d ℚ) : Prop :=
  ∀ z : Fin d → ℤ, z ≠ 0 → ∃ j, 1 ≤ |((fun i => (z i : ℚ)) ᵥ* B) j|

/-- On a finite product of rationals the Mathlib Pi norm is the sup norm. -/
theorem admissible_iff_one_le_norm (B : Rect d ℚ) :
    Admissible B ↔ ∀ z : Fin d → ℤ, z ≠ 0 → 1 ≤ ‖(fun i => (z i : ℚ)) ᵥ* B‖ := by
  classical
  unfold Admissible
  apply forall_congr'; intro z
  apply forall_congr'; intro _
  rw [← not_lt, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
  push Not
  simp only [← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs, ← Rat.cast_one (α := ℝ), Rat.cast_le]

/-- An integral digit row has no nonzero relation with all coordinates strictly less than
`q` in absolute value. This is the full integer kernel, not a chosen sublattice. -/
def NoShort {ι : Type*} [Fintype ι] (a : ι → ℤ) (q : ℕ) : Prop :=
  ∀ x : ι → ℤ, x ⬝ᵥ a = 0 → (∀ i, |x i| < (q : ℤ)) → x = 0

private lemma clearDen {ι : Type*} [Fintype ι] (x : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = (D : ℚ) * x i := by
  classical
  refine ⟨∏ i, (x i).den, prod_pos (fun i _ => (x i).den_pos),
    fun i => ((∏ j ∈ univ.erase i, (x j).den : ℕ) : ℤ) * (x i).num, fun i => ?_⟩
  have hnum := (div_eq_iff (Nat.cast_ne_zero.mpr (x i).den_ne_zero)).mp (x i).num_div_den
  rw [← prod_erase_mul univ (fun j => (x j).den) (mem_univ i)]
  push_cast
  rw [hnum]
  ring

/-- For rational matrices the minimum hypothesis itself implies full row rank. -/
theorem Admissible.injective {B : Rect d ℚ} (h : Admissible B) : Function.Injective B.vecMul := by
  apply (LinearMap.ker_eq_bot (f := B.vecMulLinear)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change x ᵥ* B = 0 at hx
  obtain ⟨D, hD, z, hz⟩ := clearDen x
  have hcast : (fun i => (z i : ℚ)) = (D : ℚ) • x := funext hz
  by_contra hne
  have hzn : z ≠ 0 := by
    intro he
    apply hne
    ext i
    have hi := hz i
    simpa [he, Nat.ne_of_gt hD] using hi.symm
  obtain ⟨j, hj⟩ := h z hzn
  simp [hcast, smul_vecMul, hx] at hj
  norm_num at hj

private lemma rows_integral_independent (B : Rect d ℚ) (h : Admissible B)
    (D : ℕ) (hD : 0 < D) (A : Rect d ℤ) (hA : A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • B) :
    LinearIndependent ℤ A.row := by
  apply Matrix.vecMul_injective_iff.mp
  apply (LinearMap.ker_eq_bot (f := A.vecMulLinear)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  change z ᵥ* A = 0 at hz
  have hz' : (fun i => (z i : ℚ)) ᵥ* ((D : ℚ) • B) = 0 := by
    rw [← hA]
    ext j
    simpa [hz, Function.comp_def] using ((Int.castRingHom ℚ).map_vecMul A z j).symm
  rw [Matrix.vecMul_smul, smul_eq_zero] at hz'
  have hzero := h.injective (hz'.resolve_left (Nat.cast_ne_zero.mpr hD.ne') |>.trans
    (Matrix.zero_vecMul B).symm)
  ext i
  have hi : (z i : ℚ) = 0 := congrFun hzero i
  exact_mod_cast hi

/-- A fixed linear perturbation is bounded by a constant times the starting basis output,
uniformly in the row coefficients. The constant here is just an absolute column sum. -/
private lemma relative_error (B F : Rect d ℚ) (hinj : Function.Injective B.vecMul) :
    ∃ H : ℕ, ∀ (z : Fin d → ℚ) (j : Fin (d+1)),
      (∀ i, |(z ᵥ* B) i| ≤ |(z ᵥ* B) j|) → |(z ᵥ* F) j| ≤ (H : ℚ) * |(z ᵥ* B) j| := by
  obtain ⟨g, hg⟩ := B.vecMulLinear.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let f := F.vecMulLinear.comp g
  let M := LinearMap.toMatrixRight' f
  have hM (z : Fin d → ℚ) : (z ᵥ* B) ᵥ* M = z ᵥ* F := by
    change LinearMap.toMatrixRight'.symm (LinearMap.toMatrixRight' f) (B.vecMulLinear z) = _
    rw [LinearEquiv.symm_apply_apply]
    have hgz := DFunLike.congr_fun hg z
    change g (B.vecMulLinear z) = z at hgz
    change F.vecMulLinear (g (B.vecMulLinear z)) = _
    rw [hgz]; rfl
  let L (j : Fin (d+1)) := ∑ i, |M i j|
  refine ⟨⌈∑ j, L j⌉₊, fun z j hj => ?_⟩
  rw [← hM]
  let u := z ᵥ* B
  change |∑ i, u i * M i j| ≤ _
  calc
    _ ≤ ∑ i, |u i * M i j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i, |u j| * |M i j| := sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hj i) (abs_nonneg _)
    _ = L j * |u j| := by rw [← mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((single_le_sum (s := univ) (f := L) (fun i _ => sum_nonneg fun k _ => abs_nonneg _) (mem_univ j)).trans
      (Nat.le_ceil _)) (abs_nonneg _)

private lemma noShort_of_gap (B : Rect d ℚ) (hB : Admissible B) (F : Rect d ℚ)
    (X : Rect d ℤ) (r : Fin (d+1) → ℤ) (hu : IsUnit (augment r X))
    (H q : ℕ) (T : ℚ) (hT : (q : ℚ) + H ≤ T)
    (hX : X.map (Int.cast : ℤ → ℚ) = T • B + F)
    (herr : ∀ (z : Fin d → ℚ) (j : Fin (d+1)), (∀ i, |(z ᵥ* B) i| ≤ |(z ᵥ* B) j|) →
      |(z ᵥ* F) j| ≤ (H : ℚ) * |(z ᵥ* B) j|) : NoShort (normal X) q := by
  intro x hx hsmall
  obtain ⟨z, rfl⟩ := mem_rows_of_dot_normal_zero X r hu x hx
  by_cases h0 : z = 0
  · simp [h0]
  let u : Fin d → ℚ := fun i => z i
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => |(u ᵥ* B) i|) univ_nonempty
  obtain ⟨i, hi⟩ := hB z h0
  have h1 : 1 ≤ |(u ᵥ* B) j| := hi.trans (hj i (mem_univ i))
  have he := herr u j (fun i => hj i (mem_univ i))
  have heq : ((z ᵥ* X) j : ℚ) = T * (u ᵥ* B) j + (u ᵥ* F) j := by
    have hh := (Int.castRingHom ℚ).map_vecMul X z j
    change ((z ᵥ* X) j : ℚ) = (u ᵥ* X.map (Int.cast : ℤ → ℚ)) j at hh
    rw [hh, hX, vecMul_add, vecMul_smul]; rfl
  have hs : |((z ᵥ* X) j : ℚ)| < (q : ℚ) := by exact_mod_cast hsmall j
  rw [heq] at hs
  have hpos : 0 ≤ T := le_trans (by positivity : (0 : ℚ) ≤ q + H) hT
  have hl := abs_sub_abs_le_abs_sub (T * (u ᵥ* B) j) (-(u ᵥ* F) j)
  rw [abs_mul, abs_of_nonneg hpos, abs_neg, sub_neg_eq_add] at hl
  have hq : (q : ℚ) ≤ (T - H) * |(u ᵥ* B) j| := by
    calc (q : ℚ) ≤ T - H := by linarith
         _ ≤ _ := le_mul_of_one_le_right (by linarith) h1
  exfalso; linarith only [hs, he, hl, hq]

/-- One sequence of integer digit rows works at every prescribed scale. The individual
normalized absolute coefficients converge to the corresponding absolute maximal minors.
The scale `q=0` is harmless (its open box is empty). -/
theorem exists_digit_rows_tendsto (B : Rect d ℚ) (hB : Admissible B) :
    ∃ a : ℕ → Fin (d+1) → ℤ, (∀ q, NoShort (a q) q) ∧ ∀ j,
      Tendsto (fun q : ℕ => ((a q j).natAbs : ℚ) / (q : ℚ)^d) atTop (𝓝 |minor B j|) := by
  classical
  obtain ⟨D, hD, a, ha⟩ := clearDen (fun p : Fin d × Fin (d+1) => B p.1 p.2)
  let A : Rect d ℤ := Matrix.of fun i j => a (i,j)
  have hA : A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • B := Matrix.ext fun i j => ha (i,j)
  obtain ⟨E, r, hE⟩ := exists_primitive_perturbation A (rows_integral_independent B hB D hD A hA)
  let F := E.map (Int.cast : ℤ → ℚ)
  obtain ⟨H, herr⟩ := relative_error B F hB.injective
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have hd1 : (1 : ℚ) ≤ D := by exact_mod_cast hD
  let t (q : ℕ) := ⌈(D : ℚ)⁻¹ * q⌉₊ + H
  let X (q : ℕ) := (t q : ℤ) • A + E
  have hX (q : ℕ) : (X q).map (Int.cast : ℤ → ℚ) = ((t q : ℚ) * D) • B + F := by
    ext i j
    change (((t q : ℤ) * A i j + E i j : ℤ) : ℚ) = ((t q : ℚ) * D) * B i j + (E i j : ℚ)
    push_cast
    rw [show (A i j : ℚ) = (D : ℚ) * B i j from ha (i,j)]; ring
  have hns (q : ℕ) : NoShort (normal (X q)) q := by
    apply noShort_of_gap B hB F _ r (hE (t q)) H q _ _ (hX q) herr
    have hround := mul_le_mul_of_nonneg_right (Nat.le_ceil ((D : ℚ)⁻¹ * q)) hd.le
    have hbuf := mul_le_mul_of_nonneg_left hd1 (Nat.cast_nonneg (α := ℚ) H)
    simp [t, add_mul, mul_right_comm _ (q : ℚ), hd.ne'] at hround ⊢
    linarith
  have ht : Tendsto (fun q : ℕ => (t q : ℚ) / q) atTop (𝓝 (D : ℚ)⁻¹) := by
    have hceil := (tendsto_nat_ceil_mul_div_atTop (inv_nonneg.mpr hd.le)).comp
      (tendsto_natCast_atTop_atTop (R := ℚ))
    simpa [t, Function.comp_def, add_div] using hceil.add (tendsto_const_div_atTop_nhds_zero_nat (H : ℚ))
  let Y (q : ℕ) := (q : ℚ)⁻¹ • (X q).map (Int.cast : ℤ → ℚ)
  have hlim : Tendsto Y atTop (𝓝 B) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    have hcoeff := (ht.mul_const (D : ℚ)).mul_const (B i j)
    convert hcoeff.add (tendsto_const_div_atTop_nhds_zero_nat (F i j)) using 1
    · funext q
      simp only [Y, hX, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, div_eq_mul_inv]; ring
    · simp [hd.ne']
  refine ⟨fun q => normal (X q), hns, fun j => ?_⟩
  have hc : Continuous (fun P : Rect d ℚ => minor P j) := by unfold minor; fun_prop
  apply ((hc.continuousAt.tendsto.comp hlim).abs).congr'
  filter_upwards with q
  have hminor : minor (Y q) j = (q : ℚ)⁻¹ ^ d * ((minor (X q) j : ℤ) : ℚ) := by
    unfold Y minor
    rw [Matrix.submatrix_smul]; simp [Matrix.submatrix_map, Int.cast_det]
  change |minor (Y q) j| = _
  rw [hminor, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℚ)⁻¹ ^ d), inv_pow, ← div_eq_inv_mul]
  simp [normal, Nat.cast_natAbs, abs_mul, Int.cast_abs]

/-- The prescribed-scale integer-row transfer as a strict upper bound. -/
theorem eventually_digit_rows (B : Rect d ℚ) (hB : Admissible B) (C : ℚ)
    (hC : ∀ j, |minor B j| < C) :
    ∀ᶠ q : ℕ in atTop, ∃ a : Fin (d+1) → ℤ, NoShort a q ∧
      ∀ j, ((a j).natAbs : ℚ) < C * (q : ℚ)^d := by
  obtain ⟨a, ha, hlim⟩ := exists_digit_rows_tendsto B hB
  have hall := eventually_all.mpr fun j => (hlim j).eventually_lt_const (hC j)
  filter_upwards [hall, eventually_ge_atTop 1] with q hq hpos
  refine ⟨a q, ha q, fun j => (div_lt_iff₀ (pow_pos ?_ d)).mp (hq j)⟩
  exact_mod_cast hpos

end Erdos1.TreeTransfer
