import Submission.PackingDefs

/-!
# Scaling a rational packing to integral coefficients

Clear the denominators of the packing matrix, then perturb a large integral
multiple. A uniform bound on the perturbation in packing coordinates gives
separation, while after division by the dyadic scale the matrices tend to
the original packing.
-/

namespace E1

private abbrev overQ {ι : Type*} (A : Matrix ι ι ℤ) : Matrix ι ι ℚ :=
  A.map fun z => (z : ℚ)

private theorem overQ_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    (overQ A).det = (A.det : ℚ) := (Int.cast_det A).symm

/-- Clear all denominators with one positive scalar. -/
private theorem integral_multiple {ι : Type*} [Fintype ι] (D : Matrix ι ι ℚ) :
    ∃ b : ℚ, 0 < b ∧ ∃ V : Matrix ι ι ℤ, overQ V = b • D := by
  classical
  let den (p : ι × ι) := (D p.1 p.2).den
  let d := ∏ p, den p
  have hd : 0 < d := Finset.prod_pos fun p _ => (D p.1 p.2).den_pos
  have hentry (i j : ι) : ∃ v : ℤ, (v : ℚ) = (d : ℚ) * D i j := by
    obtain ⟨c, hc⟩ : (D i j).den ∣ d := Finset.dvd_prod_of_mem den (Finset.mem_univ (i, j))
    refine ⟨(c : ℤ) * (D i j).num, ?_⟩
    rw [hc, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  choose V hV using hentry
  exact ⟨(d : ℚ), by exact_mod_cast hd, Matrix.of V, Matrix.ext fun i j => hV i j⟩

private theorem overQ_perturb {ι : Type*} (V E : Matrix ι ι ℤ) (t : ℤ) :
    overQ (t • V + E) = (t : ℚ) • overQ V + overQ E := by
  ext i j
  simp [overQ, Matrix.smul_apply, smul_eq_mul]

/-- A single upper bound for the sums of the absolute entries in each row. -/
private def entryBound {ι : Type*} [Fintype ι] (F : Matrix ι ι ℚ) : ℚ :=
  ∑ i, ∑ j, |F i j|

private theorem entryBound_nonneg {ι : Type*} [Fintype ι] (F : Matrix ι ι ℚ) :
    0 ≤ entryBound F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem mulVec_le_entryBound {ι : Type*} [Fintype ι] (F : Matrix ι ι ℚ)
    (w : ι → ℚ) (i : ι) (hi : ∀ j, |w j| ≤ |w i|) :
    |(F.mulVec w) i| ≤ entryBound F * |w i| := by
  classical
  calc
    |(F.mulVec w) i| = |∑ j, F i j * w j| := rfl
    _ ≤ ∑ j, |F i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |F i j| * |w i| := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi j) (abs_nonneg _)
    _ = (∑ j, |F i j|) * |w i| := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun j _ => abs_nonneg (F r j))
        (Finset.mem_univ i)

/-- If `A = sD + F` and the scalar covers the error in packing coordinates,
no nonzero integral input can have all output magnitudes strictly below `q`. -/
private theorem small_image {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D : Matrix ι ι ℚ) (hd : D.det ≠ 0) (hp : Packed D)
    (A : Matrix ι ι ℤ) (F : Matrix ι ι ℚ) {s q : ℚ}
    (hA : overQ A = s • D + F) (hq : 0 < q) (hs : q + entryBound (F * D⁻¹) ≤ s)
    (z : ι → ℤ) (hz : ∀ i, |(A.mulVec z i : ℚ)| < q) : z = 0 := by
  classical
  let x : ι → ℚ := fun j => (z j : ℚ)
  let w := D.mulVec x
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun j => |w j|) Finset.univ_nonempty
  have hmax (j : ι) : |w j| ≤ |w i| := hi j (Finset.mem_univ _)
  apply hp z
  suffices h : |w i| < 1 from fun j => (hmax j).trans_lt h
  by_contra! hw
  have hF : (F * D⁻¹).mulVec w = F.mulVec x := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hd)]
  have herr := mulVec_le_entryBound (F * D⁻¹) w i hmax
  rw [hF] at herr
  have hAz : (A.mulVec z i : ℚ) = s * w i + F.mulVec x i := calc
    _ = (overQ A).mulVec x i := (Int.castRingHom ℚ).map_mulVec A z i
    _ = _ := by
      rw [hA, Matrix.add_mulVec, Matrix.smul_mulVec]
      rfl
  have htri : |s * w i| ≤ |(A.mulVec z i : ℚ)| + |F.mulVec x i| := by
    rw [hAz]
    simpa using abs_sub (s * w i + F.mulVec x i) (F.mulVec x i)
  have hs0 : 0 ≤ s := by linarith [entryBound_nonneg (F * D⁻¹)]
  rw [abs_mul, abs_of_nonneg hs0] at htri
  have hbig : q ≤ |(A.mulVec z i : ℚ)| := calc
    q ≤ q * |w i| := le_mul_of_one_le_right hq.le hw
    _ ≤ s * |w i| - entryBound (F * D⁻¹) * |w i| := by
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := by linarith
  exact (hz i).not_ge hbig

/-- Use primitivity to lift a digit relation to an integral input of `A`. -/
private theorem digitFree_of_small_image {n k : ℕ} (V E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hprim : PrimitiveAt V E) (t : ℤ) (hdet : (t • V + E).det ≠ 0)
    (hsmall : ∀ z : Fin (n + 1) → ℤ,
      (∀ i, |((t • V + E).mulVec z i : ℚ)| < (2 : ℚ) ^ k) → z = 0) :
    DigitFree k ((t • V + E).adjugate (Fin.last n)) := by
  intro y hy hrel
  obtain ⟨z, rfl⟩ := hprim t hdet y hrel
  have hz := hsmall z fun i => by exact_mod_cast hy i
  simp [hz]

open Filter Topology

private abbrev dyadic (k : ℕ) : ℚ := 2 ^ k

private theorem dyadic_pos (k : ℕ) : 0 < dyadic k := pow_pos (by norm_num) k

private theorem inv_dyadic_limit : Tendsto (fun k => (dyadic k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℚ) < 2 by norm_num)).inv_tendsto_atTop

/-- Round up so that `t b` covers `q + C`; its excess over `q` is bounded
independently of `k`, hence its ratio to `q` tends to one. -/
private theorem multipliers (b C : ℚ) (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ t : ℕ → ℤ, (∀ k, dyadic k + C ≤ (t k : ℚ) * b) ∧
      Tendsto (fun k => (dyadic k)⁻¹ * ((t k : ℚ) * b)) atTop (𝓝 1) := by
  let t (k : ℕ) := ⌈(dyadic k + C) / b⌉
  have lo (k : ℕ) : dyadic k + C ≤ (t k : ℚ) * b := (div_le_iff₀ hb).mp (Int.le_ceil _)
  have hi (k : ℕ) : (t k : ℚ) * b ≤ dyadic k + C + b := calc
    _ ≤ ((dyadic k + C) / b + 1) * b :=
      mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le hb.le
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul]
  refine ⟨t, lo, ?_⟩
  have hupper : Tendsto (fun k => 1 + (dyadic k)⁻¹ * (C + b)) atTop (𝓝 1) := by
    simpa using (inv_dyadic_limit.mul_const (C + b)).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (1 : ℚ))
    tendsto_const_nhds hupper
  · intro k
    apply (le_inv_mul_iff₀ (dyadic_pos k)).mpr
    rw [mul_one]
    exact (le_add_of_nonneg_right hC).trans (lo k)
  · intro k
    apply (inv_mul_le_iff₀ (dyadic_pos k)).mpr
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ (dyadic_pos k).ne', one_mul, ← add_assoc]
    exact hi k

/-- An adjugate entry scales by the `n`th power in dimension `n + 1`. -/
private theorem lift_adjugate_bound {n : ℕ} {q e : ℚ} (hq : 0 < q)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i j : Fin (n + 1))
    (h : |(q⁻¹ • overQ A).adjugate i j| < e) : |(A.adjugate i j : ℚ)| < e * q ^ n := by
  have hmap : (overQ A).adjugate = overQ A.adjugate := ((Int.castRingHom ℚ).map_adjugate A).symm
  have h' : |(q⁻¹) ^ n * (A.adjugate i j : ℚ)| < e := by
    simpa only [Matrix.adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel, Matrix.smul_apply,
      smul_eq_mul, hmap, overQ, Matrix.map_apply] using h
  rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hq) _), inv_pow,
    inv_mul_lt_iff₀ (pow_pos hq _)] at h'
  rwa [mul_comm e]

/-- At sufficiently large scales the normalized matrix has nonzero determinant
and simultaneously meets all the strict cofactor bounds. -/
private theorem good_scales {n : ℕ} {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}
    (hd : D.det ≠ 0) {e : ℚ} (hb : ∀ i, |D.adjugate (Fin.last n) i| < e)
    (S : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hlim : Tendsto S atTop (𝓝 D)) :
    ∃ k : ℕ, 0 < k ∧ (S k).det ≠ 0 ∧ ∀ i, |(S k).adjugate (Fin.last n) i| < e := by
  have hdet : ∀ᶠ k in atTop, (S k).det ≠ 0 := by
    have hc : Continuous (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ => X.det) :=
      continuous_id.matrix_det
    exact (hc.continuousAt.tendsto.comp hlim).eventually_ne hd
  have hadj : ∀ᶠ k in atTop, ∀ i, |(S k).adjugate (Fin.last n) i| < e := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous
        (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ => X.adjugate (Fin.last n) i) :=
      continuous_id.matrix_adjugate.matrix_elem _ _
    exact (hc.continuousAt.tendsto.comp hlim).abs.eventually_lt_const (hb i)
  exact ((eventually_gt_atTop (0 : ℕ)).and (hdet.and hadj)).exists

/-- Scale a rational packing to a digit-free integral row with the prescribed
strict bound on its coefficients. -/
theorem scalePacking {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hd : D.det ≠ 0)
    (hp : Packed D) (e : ℚ) (he : 0 < e) (hb : ∀ i, |D.adjugate (Fin.last n) i| < e)
    (prim : ∀ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, V.det ≠ 0 → ∃ E, PrimitiveAt V E) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : Fin (n + 1) → ℤ, DigitFree k a ∧
      ∀ i, |(a i : ℚ)| < e * ((2 : ℚ) ^ k) ^ n := by
  classical
  obtain ⟨b, hpos, V, hV⟩ := integral_multiple D
  have hVdet : V.det ≠ 0 := by
    suffices h : (V.det : ℚ) ≠ 0 by exact_mod_cast h
    rw [← overQ_det, hV, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hpos.ne') hd
  obtain ⟨E, hprim⟩ := prim V hVdet
  let F := overQ E
  let C := entryBound (F * D⁻¹)
  -- Leave a positive, scale-independent margin above the perturbation bound.
  obtain ⟨t, ht, htlim⟩ := multipliers b (C + e) hpos (add_nonneg (entryBound_nonneg _) he.le)
  let A (k : ℕ) := t k • V + E
  have hA (k : ℕ) : overQ (A k) = ((t k : ℚ) * b) • D + F := by
    dsimp only [A, F]
    rw [overQ_perturb, hV, smul_smul]
  let S (k : ℕ) := (dyadic k)⁻¹ • overQ (A k)
  have hlim : Tendsto S atTop (𝓝 D) := by
    simpa only [S, hA, smul_add, smul_smul, one_smul, zero_smul, add_zero] using
      (htlim.smul_const D).add (inv_dyadic_limit.smul_const F)
  obtain ⟨k, hk, hdet, hadj⟩ := good_scales hd hb S hlim
  have hAdet : (A k).det ≠ 0 := by
    intro hz
    apply hdet
    change ((dyadic k)⁻¹ • overQ (A k)).det = 0
    rw [Matrix.det_smul, overQ_det, hz, Int.cast_zero, mul_zero]
  refine ⟨k, hk, (A k).adjugate (Fin.last n), ?_, ?_⟩
  · apply digitFree_of_small_image V E hprim (t k) hAdet
    have hscale : dyadic k + C ≤ (t k : ℚ) * b := by linarith [ht k]
    exact small_image D hd hp (A k) F (hA k) (dyadic_pos k) hscale
  · intro i
    exact lift_adjugate_bound (dyadic_pos k) (A k) _ i (hadj i)

end E1
