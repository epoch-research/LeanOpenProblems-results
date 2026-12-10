import Submission.PrimitiveFrame
import Submission.IntDiagonal
import Submission.MinStable
import Submission.BidLimit

/-!
# From a thin rational lattice to integer weights

After clearing denominators and putting the top square chart in Smith form, a
unit subdiagonal supplies a primitive perturbation at any integer scale.  Choose
scales asymptotic to a slight dilation of a dyadic power; the slight dilation
keeps the integer minimum out of the open cube after this perturbation.
-/

namespace Erdos1
open Filter Matrix
open scoped Topology BigOperators

private theorem choose_dilation (x : ℚ) {e : ℚ} (he : x < e) (d : ℕ) :
    ∃ c : ℚ, 1 < c ∧ c^d * x < e := by
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℚ)) (by norm_num) (by norm_num)).const_add 1).pow d).mul_const x
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const (by simpa using he)).exists
  exact ⟨1+(1/2:ℚ)^k, lt_add_of_pos_right _ (by positivity), hk⟩

/-- The normalized height of the weights can be arbitrarily close to the
absolute value of the top determinant. -/
theorem radix_transfer {d : ℕ} (F : Matrix (Fin (d+1)) (Fin d) ℚ)
    (hF : ∀ x : Fin d → ℤ, (∀ i, |(F *ᵥ (fun j ↦ (x j : ℚ))) i| < 1) → x = 0)
    (hzero : ∀ j, ∑ i, F i j = 0) (hdet : (F.submatrix Fin.castSucc id).det ≠ 0)
    {e : ℚ} (he : |(F.submatrix Fin.castSucc id).det| < e) :
    ∃ (k : ℕ) (a : Fin (d+1) → ℤ), 0 < k ∧
      (∀ z : Fin (d+1) → ℤ, (∀ i, |z i| < (2:ℤ)^k) → (∑ i, a i * z i) = 0 → z = 0) ∧
      (∀ i, |(a i : ℚ)| ≤ e * (2:ℚ)^(k*d)) := by
  classical
  let Z := F.submatrix Fin.castSucc id
  obtain ⟨c, hc, hce⟩ := choose_dilation |Z.det| he d
  obtain ⟨h,M,hp,hM⟩ := rat_clear_denominators Z
  have hpQ : (0:ℚ) < h := by exact_mod_cast hp
  have hMdet : (M.det : ℚ) = (h:ℚ)^d * Z.det := by
    change (Int.castRingHom ℚ) M.det = _
    rw [(Int.castRingHom ℚ).map_det]
    change (M.map (Int.cast : ℤ→ℚ)).det = _
    rw [hM, det_smul, Fintype.card_fin]
  have hMne : M.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hMdet
    exact (mul_ne_zero (pow_ne_zero _ hpQ.ne') hdet) hMdet.symm
  obtain ⟨U, V, s, hU, hV, hUV⟩ := int_diagonalization M hMne
  obtain ⟨R,A0,E,hR,hAt,hAz,hker⟩ := primitive_frame M U V s hU hV hUV
  have hA0 : A0.map (Int.cast : ℤ→ℚ) = (h:ℚ) • F := by
    have htop (i:Fin d) (j:Fin d) : (A0 i.castSucc j:ℚ) = h * F i.castSucc j := by
      have h1 := congrFun (congrFun hAt i) j
      have h2 := congrFun (congrFun hM i) j
      change A0 i.castSucc j = M i j at h1
      change (M i j:ℚ) = h * F i.castSucc j at h2
      rwa [h1]
    ext i j
    refine Fin.lastCases ?_ (fun v => htop v j) i
    change (A0 (Fin.last d) j : ℚ) = h * F (Fin.last d) j
    have hz1 : (∑ i, (A0 i j : ℚ)) = 0 := by exact_mod_cast hAz j
    have hz2 := hzero j
    rw [Fin.sum_univ_castSucc] at hz1 hz2
    have hz3 : (∑ i : Fin d, (A0 i.castSucc j : ℚ)) = h * ∑ i : Fin d, F i.castSucc j := by
      simp_rw [htop]; rw [Finset.mul_sum]
    rw [hz3] at hz1
    linarith only [hz1, congrArg (fun x:ℚ => (h:ℚ)*x) hz2]
  have hs : |(bidWt s (Fin.last d) : ℚ)| = (h:ℚ)^d * |Z.det| := by
    have hD := congrArg Matrix.det hUV
    simp only [det_mul, det_diagonal] at hD
    have hu := Int.isUnit_iff_abs_eq.mp hU
    have hv := Int.isUnit_iff_abs_eq.mp hV
    have hi : |bidWt s (Fin.last d)| = |M.det| := by
      rw [bidWt_last, ← hD, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_mul, abs_mul, hu, hv, one_mul, mul_one]
    rw [← Int.cast_abs, hi, Int.cast_abs, hMdet, abs_mul, abs_of_pos (pow_pos hpQ _)]
  let r := c / (h : ℚ)
  have hr : 0 < r := div_pos (by linarith) hpQ
  obtain ⟨q,hq⟩ := exists_dyadic_round r
  let A (k : ℕ) : Matrix (Fin (d+1)) (Fin d) ℤ := q k • A0 + E
  let G (k : ℕ) : Matrix (Fin (d+1)) (Fin d) ℚ := ((2:ℚ)^k)⁻¹ • (A k).map Int.cast
  have hG : Tendsto G atTop (𝓝 (c • F)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hflat := (hq.mul_const (A0 i j : ℚ)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℚ)) (by norm_num) (by norm_num)).mul_const (E i j : ℚ))
    have hv := congrFun (congrFun hA0 i) j
    change (A0 i j : ℚ) = h * F i j at hv
    have hend : r * (A0 i j : ℚ) + 0*(E i j : ℚ) = c * F i j := by
      rw [hv]; dsimp [r]; field_simp; ring
    rw [hend] at hflat
    refine hflat.congr fun k => ?_
    change ((q k:ℚ)/2^k)*(A0 i j:ℚ)+(1/2:ℚ)^k*(E i j:ℚ) =
      ((2:ℚ)^k)⁻¹ * (((q k * A0 i j + E i j:ℤ)):ℚ)
    push_cast; rw [one_div, inv_pow]; ring
  have hGsmall := eventually_minStable F hdet hF c hc G hG
  let a (k:ℕ) := bidWt (fun j => q k * s j) ᵥ* R
  have hn : ∀ᶠ k in atTop, ∀ i, |(a k i : ℚ)| ≤ e * (2:ℚ)^(k*d) := by
    refine eventually_all.mpr fun i => ?_
    have lim := (bidLimit s R hR q r hq i).abs
    have hlt : |r^d * (bidWt s (Fin.last d) : ℚ)| < e := by
      rw [abs_mul, abs_of_pos (pow_pos hr _), hs]
      dsimp [r]; rw [div_pow, div_mul_eq_mul_div]
      convert hce using 1
      field_simp
    filter_upwards [lim.eventually_lt_const hlt] with k hk
    change |(a k i : ℚ)/(2:ℚ)^(k*d)| < e at hk
    rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℚ)^(k*d))] at hk
    exact ((div_lt_iff₀ (by positivity)).mp hk).le
  obtain ⟨k, hk, hv, hn⟩ := ((eventually_gt_atTop 0).and (hGsmall.and hn)).exists
  refine ⟨k, a k, hk, ?_, hn⟩
  intro z hz hz'
  obtain ⟨y, hy⟩ := hker (q k) z hz'
  have hy' : (A k).map (Int.cast : ℤ→ℚ) *ᵥ (fun j => (y j:ℚ)) = fun i => (z i:ℚ) := by
    ext i; have hi := congrFun hy i
    change ((A k) *ᵥ y) i = z i at hi
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply] at hi ⊢
    exact_mod_cast hi
  have hy0 := hv y (by
    intro i
    dsimp only [G]
    rw [Matrix.smul_mulVec, hy', Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (by positivity : 0 < ((2:ℚ)^k)⁻¹)]
    rw [← div_eq_inv_mul]; apply (div_lt_one (by positivity)).mpr
    exact_mod_cast hz i)
  subst y
  simpa only [mulVec_zero] using hy.symm

end Erdos1
