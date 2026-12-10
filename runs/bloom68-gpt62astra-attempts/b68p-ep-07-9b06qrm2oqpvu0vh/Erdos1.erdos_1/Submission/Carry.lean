import Mathlib

/-!
# A scalar carry encoder

Border `H` by a zero first column and a zero last row, obtaining a strictly
upper triangular matrix `N`. The unitriangular matrix `U = 1 + t • N`
implements the carries over the integers: the first row of `adj U` vanishes
on exactly the integer span of the last `d` columns of `U`.
-/

namespace E1

open Matrix Finset Filter
open scoped Topology

variable {d : ℕ}

private def border {R : Type*} [Zero R] (H : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (d+1)) (Fin (d+1)) R :=
  Matrix.of fun i j => Fin.cons (α := fun _ => R) 0
    (fun k => Fin.snoc (α := fun _ => R) (fun r => H r k) 0 i) j

private theorem border_strict (H : Matrix (Fin d) (Fin d) ℤ)
    (tri : ∀ i j, j < i → H i j = 0) (i j : Fin (d+1)) (h : j ≤ i) :
    border H i j = 0 := by
  revert h
  refine Fin.cases (by simp [border]) (fun k => ?_) j
  refine Fin.lastCases (by simp [border]) (fun r hr => ?_) i
  simpa [border] using tri r k (show k.val < r.val from hr)

private def carryMat (H : Matrix (Fin d) (Fin d) ℤ) (t : ℤ) :=
  1 + t • border H

private theorem carryMat_det (H : Matrix (Fin d) (Fin d) ℤ)
    (tri : ∀ i j, j < i → H i j = 0) (t : ℤ) : (carryMat H t).det = 1 := by
  have ht : (carryMat H t).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp only [carryMat, Matrix.add_apply, Matrix.one_apply, if_neg (ne_of_gt hij),
      Matrix.smul_apply, border_strict H tri i j hij.le, smul_zero, add_zero]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp only [carryMat, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    fun i => border_strict H tri i i le_rfl, smul_zero, add_zero, Finset.prod_const_one]

private def weight {R : Type*} [CommRing R] (M : Matrix (Fin (d+1)) (Fin (d+1)) R)
    (i : Fin (d+1)) : R :=
  M.adjugate 0 (Fin.last d) + if i = Fin.last d then 0 else M.adjugate 0 i

private def liftCoeffs (c : Fin (d+1) → ℤ) : Fin (d+1) → ℤ :=
  Fin.snoc (fun i => c i.castSucc) ((∑ i : Fin d, c i.castSucc) + c (Fin.last d))

private theorem weight_relation (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (c : Fin (d+1) → ℤ) : (M.adjugate *ᵥ liftCoeffs c) 0 = ∑ i, c i * weight M i := by
  change (∑ i, M.adjugate 0 i * liftCoeffs c i) = _
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i => c i * weight M i)]
  simp only [liftCoeffs, weight, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last,
    if_false, if_true, add_zero, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [mul_comm (M.adjugate 0 _) _, add_comm, add_left_comm]

private def headZero (z : Fin d → ℤ) : Fin (d+1) → ℤ := Fin.cons 0 z

private def sectionVec (v : Fin d → ℤ) : Fin (d+1) → ℤ := Fin.snoc v (-∑ i, v i)

private def carryErr (z : Fin d → ℤ) : Fin (d+1) → ℤ :=
  Fin.snoc (fun i => headZero z i.castSucc)
    (headZero z (Fin.last d) - ∑ i : Fin d, headZero z i.castSucc)

private theorem border_mulVec (H : Matrix (Fin d) (Fin d) ℤ) (g : Fin (d+1) → ℤ) :
    (border H) *ᵥ g = Fin.snoc (H *ᵥ fun j => g j.succ) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun r => ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, border]

/-- No saturation argument: `adj U` recovers integral coordinates in the column basis of `U`. -/
private theorem get_carries (H : Matrix (Fin d) (Fin d) ℤ)
    (tri : ∀ i j, j < i → H i j = 0) (t : ℤ) (c : Fin (d+1) → ℤ)
    (h : (∑ i, c i * weight (carryMat H t) i) = 0) :
    ∃ z : Fin d → ℤ, ∀ i, c i = t * sectionVec (H *ᵥ z) i + carryErr z i := by
  let U := carryMat H t
  let g := U.adjugate *ᵥ liftCoeffs c
  let z : Fin d → ℤ := fun i => g i.succ
  have hg0 : g 0 = 0 := (weight_relation U c).trans h
  have hg : g = headZero z := by
    funext i
    exact Fin.cases (by simpa [headZero] using hg0) (fun _ => rfl) i
  have hy : liftCoeffs c = headZero z + t • Fin.snoc (H *ᵥ z) 0 := by
    calc
      liftCoeffs c = U *ᵥ g := by
        dsimp only [g]
        rw [mulVec_mulVec, mul_adjugate, carryMat_det H tri t, one_smul, one_mulVec]
      _ = g + t • Fin.snoc (H *ᵥ z) 0 := by
        rw [show U = 1 + t • border H from rfl, add_mulVec, one_mulVec, smul_mulVec,
          border_mulVec]
      _ = _ := by rw [hg]
  have hinit (i : Fin d) : c i.castSucc = t * (H *ᵥ z) i + headZero z i.castSucc := by
    simpa [liftCoeffs, add_comm, smul_eq_mul] using congrFun hy i.castSucc
  have hsum : (∑ i : Fin d, c i.castSucc) =
      t * (∑ i, (H *ᵥ z) i) + ∑ i : Fin d, headZero z i.castSucc := by
    simp only [hinit, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨z, Fin.lastCases ?_ (fun i => by simpa [sectionVec, carryErr] using hinit i)⟩
  have hl := congrFun hy (Fin.last d)
  simp [liftCoeffs, hsum] at hl
  simp only [sectionVec, carryErr, Fin.snoc_last, mul_neg]
  linarith only [hl]

private def adjMass (H : Matrix (Fin d) (Fin d) ℤ) : ℤ := ∑ i, ∑ j, |H.adjugate i j|

private def carryGap (H : Matrix (Fin d) (Fin d) ℤ) : ℤ := ((d : ℤ) + 1) * adjMass H

private theorem adjMass_nonneg (H : Matrix (Fin d) (Fin d) ℤ) : 0 ≤ adjMass H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- A fixed (possibly very coarse) inverse bound; no column reduction is needed. -/
private theorem coord_bound (H : Matrix (Fin d) (Fin d) ℤ) (hd : H.det ≠ 0)
    (z : Fin d → ℤ) {L : ℤ} (hL : 0 ≤ L) (hv : ∀ i, |(H *ᵥ z) i| ≤ L) (i : Fin d) :
    |z i| ≤ adjMass H * L := by
  calc
    |z i| ≤ |H.det| * |z i| := le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hd)
    _ = |(H.adjugate *ᵥ H *ᵥ z) i| := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
      simp [abs_mul]
    _ ≤ ∑ j, |H.adjugate i j * (H *ᵥ z) j| :=
      Finset.abs_sum_le_sum_abs (fun j => H.adjugate i j * (H *ᵥ z) j) univ
    _ ≤ ∑ j, |H.adjugate i j| * L := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |H.adjugate i j|) * L := (Finset.sum_mul ..).symm
    _ ≤ adjMass H * L := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun k => ∑ j, |H.adjugate k j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)) hL

private theorem err_bound (z : Fin d → ℤ) {B : ℤ} (hB : 0 ≤ B) (hz : ∀ i, |z i| ≤ B)
    (i : Fin (d+1)) : |carryErr z i| ≤ ((d : ℤ) + 1) * B := by
  have h0 (k : Fin (d+1)) : |headZero z k| ≤ B :=
    Fin.cases (by simpa [headZero] using hB) (fun j => by simpa [headZero] using hz j) k
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [carryErr, Fin.snoc_last]
    have hs : |∑ j : Fin d, headZero z j.castSucc| ≤ (d : ℤ) * B := by
      calc
        _ ≤ ∑ j : Fin d, |headZero z j.castSucc| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin d, B := sum_le_sum fun j _ => h0 j.castSucc
        _ = _ := by simp
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ B + (d : ℤ) * B := add_le_add (h0 _) hs
      _ = _ := by ring
  · simp only [carryErr, Fin.snoc_castSucc]
    exact (h0 _).trans (le_mul_of_one_le_left hB (by omega))

private theorem headZero_zero : headZero (0 : Fin d → ℤ) = 0 := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem sectionVec_zero : sectionVec (0 : Fin d → ℤ) = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [sectionVec]

private theorem carryErr_zero : carryErr (0 : Fin d → ℤ) = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [carryErr, headZero_zero]

private theorem signed_injective (H : Matrix (Fin d) (Fin d) ℤ)
    (tri : ∀ i j, j < i → H i j = 0) (hd : H.det ≠ 0)
    (safe : ∀ z : Fin d → ℤ, (∀ i, |(H *ᵥ z) i| ≤ 1) → |∑ i, (H *ᵥ z) i| ≤ 1 → z = 0)
    (r : ℤ) (hr : 0 < r) (c : Fin (d+1) → ℤ) (hshort : ∀ i, |c i| < 2*r)
    (hrel : (∑ i, c i * weight (carryMat H (r + carryGap H)) i) = 0) : c = 0 := by
  obtain ⟨z, hc⟩ := get_carries H tri _ c hrel
  let x := sectionVec (H *ᵥ z)
  obtain ⟨k, _, hmax⟩ := exists_max_image univ (fun i => |x i|) univ_nonempty
  let L := |x k|
  have hL : 0 ≤ L := abs_nonneg _
  have hx (i) : |x i| ≤ L := hmax i (mem_univ i)
  have hv (i : Fin d) : |(H *ᵥ z) i| ≤ L := by simpa [x, sectionVec] using hx i.castSucc
  have hB := adjMass_nonneg H
  have hK : 0 ≤ carryGap H := mul_nonneg (by positivity) hB
  have he : |carryErr z k| ≤ carryGap H * L := by
    simpa [carryGap, mul_assoc] using
      err_bound z (mul_nonneg hB hL) (coord_bound H hd z hL hv) k
  have hs : L ≤ 1 := by
    by_contra! hbig
    have htwo : (2 : ℤ) ≤ L := by omega
    have ht := add_nonneg hr.le hK
    have hmain : (r + carryGap H) * L ≤ |c k| + carryGap H * L := calc
      _ = |(r + carryGap H) * x k| := by rw [abs_mul, abs_of_nonneg ht]
      _ = |c k - carryErr z k| := by rw [hc]; simp [x]
      _ ≤ |c k| + |carryErr z k| := abs_sub _ _
      _ ≤ _ := add_le_add_right he _
    linarith only [hmain, hshort k, mul_le_mul_of_nonneg_left htwo hr.le]
  have hsum : |∑ i, (H *ᵥ z) i| ≤ 1 := by
    simpa [x, sectionVec] using (hx (Fin.last d)).trans hs
  have hz := safe z (fun i => (hv i).trans hs) hsum
  funext i
  simpa [hz, sectionVec_zero, carryErr_zero] using hc i

/-- On the limiting matrix only the minor omitting the last row can survive. -/
private theorem weight_border (H : Matrix (Fin d) (Fin d) ℤ) (i : Fin (d+1)) :
    weight (border H) i = (-1)^d * H.det := by
  have hm : (border H).submatrix (Fin.last d).succAbove (0 : Fin (d+1)).succAbove = H := by
    ext r k
    simp [border]
  have hl : (border H).adjugate 0 (Fin.last d) = (-1)^d * H.det := by
    rw [adjugate_fin_succ_eq_det_submatrix, hm]; simp
  rw [weight, hl]
  split_ifs with hi
  · rw [add_zero]
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    have hzero : ((border H).submatrix i.succAbove (0 : Fin (d+1)).succAbove).det = 0 := by
      apply det_eq_zero_of_row_eq_zero k
      intro j
      simp [hk, border]
    rw [adjugate_fin_succ_eq_det_submatrix, hzero, mul_zero, add_zero]

private theorem weight_cast (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (i : Fin (d+1)) :
    weight ((Int.castRingHom ℝ).mapMatrix M) i = (weight (R := ℤ) M i : ℝ) := by
  simp only [weight, ← RingHom.map_adjugate]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> push_cast <;> rfl

private theorem weight_smul (s : ℝ) (M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (i : Fin (d+1)) :
    weight (s • M) i = s^d * weight M i := by
  simp only [weight, adjugate_smul, Fintype.card_fin, Nat.add_one_sub_one, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- In terms of the reciprocal half-radix `u`, the normalized matrix extends continuously to 0. -/
private noncomputable def scaled (H : Matrix (Fin d) (Fin d) ℤ) (K : ℤ) (u : ℝ) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  u • 1 + (1 + u * (K : ℝ)) • (Int.castRingHom ℝ).mapMatrix (border H)

private theorem scaled_at (H : Matrix (Fin d) (Fin d) ℤ) (K : ℤ) (n : ℕ) :
    scaled H K ((2:ℝ)^n)⁻¹ =
      ((2:ℝ)^n)⁻¹ • (Int.castRingHom ℝ).mapMatrix (carryMat H ((2:ℤ)^n + K)) := by
  rw [scaled, carryMat, map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_add,
    smul_smul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, mul_add, inv_mul_cancel₀ (by positivity)]

private theorem choose_precision (H : Matrix (Fin d) (Fin d) ℤ) (K : ℤ) (C : ℝ)
    (hC : (H.det.natAbs : ℝ) / 2^d < C) :
    ∃ n : ℕ, ∀ i, ((weight (carryMat H ((2:ℤ)^n + K)) i).natAbs : ℝ) ≤
      C * ((2:ℝ)^(n+1))^d := by
  have hth := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^d)).mp hC
  have hlim : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i, |weight (scaled H K ((2:ℝ)^n)⁻¹) i| < C * 2^d := by
    apply eventually_all.mpr
    intro i
    have hcont : Continuous (fun u => |weight (scaled H K u) i|) := by
      unfold weight scaled
      split_ifs <;> fun_prop
    have hzero : |weight (scaled H K 0) i| = (H.det.natAbs : ℝ) := by
      simp only [scaled, zero_smul, zero_mul, add_zero, one_smul, zero_add, weight_cast, weight_border]
      simp [Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_pow]
    exact ((hcont.tendsto 0).comp hlim).eventually_lt_const (hzero.trans_lt hth)
  obtain ⟨n, hn⟩ := hall.exists
  refine ⟨n, fun i => ?_⟩
  have hi := hn i
  rw [scaled_at, weight_smul, weight_cast, abs_mul, abs_of_pos (by positivity)] at hi
  rw [Nat.cast_natAbs, Int.cast_abs]
  have hh : |(weight (R := ℤ) (carryMat H ((2:ℤ)^n + K)) i : ℝ)| / ((2:ℝ)^n)^d < C * 2^d := by
    simpa only [div_eq_mul_inv, inv_pow, mul_comm] using hi
  calc
    _ ≤ C * 2^d * ((2:ℝ)^n)^d := ((div_lt_iff₀ (by positivity)).mp hh).le
    _ = _ := by rw [pow_succ' (2:ℝ) n, mul_pow, mul_assoc]

private theorem abs_injective {n : ℕ} (w : Fin n → ℤ) (q : ℤ)
    (h : ∀ b : Fin n → ℤ, (∀ i, |b i| < q) → (∑ i, b i * w i) = 0 → b = 0)
    (c : Fin n → ℤ) (hc : ∀ i, |c i| < q) (hs : (∑ i, c i * ((w i).natAbs : ℤ)) = 0) :
    c = 0 := by
  let b (i : Fin n) := if w i < 0 then -c i else c i
  have hb (i) : |b i| < q := by by_cases hi : w i < 0 <;> simpa [b, hi] using hc i
  have he (i) : b i * w i = c i * ((w i).natAbs : ℤ) := by
    by_cases hi : w i < 0
    · simp [b, hi, abs_of_neg hi]
    · simp [b, hi, abs_of_nonneg (le_of_not_gt hi)]
  have hz := h b hb (by simpa only [he] using hs)
  funext i
  by_cases hi : w i < 0 <;> simpa [b, hi] using congrFun hz i

/-- Scalar carry encoding, at any cap strictly above the determinantal threshold.
Neither positivity of the diagonal nor `0 < d` is required. -/
theorem scalarCarry (H : Matrix (Fin d) (Fin d) ℤ) (upper : ∀ i j, j < i → H i j = 0)
    (hdet : H.det ≠ 0)
    (safe : ∀ z : Fin d → ℤ, (∀ i, |(H.mulVec z) i| ≤ 1) → |∑ i, (H.mulVec z) i| ≤ 1 → z = 0)
    (C : ℝ) (hC : (H.det.natAbs : ℝ) / 2^d < C) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ a : Fin (d+1) → ℕ,
      (∀ i, (a i : ℝ) ≤ C * ((2:ℝ)^m)^d) ∧
      ∀ c : Fin (d+1) → ℤ, (∀ i, |c i| < (2:ℤ)^m) → (∑ i, c i * (a i : ℤ)) = 0 → c = 0 := by
  obtain ⟨n, hn⟩ := choose_precision H (carryGap H) C hC
  let w := weight (carryMat H ((2:ℤ)^n + carryGap H))
  refine ⟨n+1, by omega, fun i => (w i).natAbs, hn, abs_injective w _ ?_⟩
  intro b hb
  exact signed_injective H upper hdet safe ((2:ℤ)^n) (by positivity) b
    (fun i => by simpa only [pow_succ'] using hb i)

end E1
