import Submission.BidLimit
import Submission.IntDiagonal
import Submission.PrimitiveFrame
import Submission.MinStable

/-!
# Dyadic approximation by saturated integral lattices

Clear denominators and diagonalize the top chart by integral changes of basis.
The subdiagonal ones of the primitive frame give an integral kernel for every
approximating normal. After rescaling, the resulting lattices converge to a
slight expansion of the initial lattice, so the open box remains admissible.
-/

namespace Erdos1
open Matrix Filter
open scoped Topology

private theorem transfer_dilate (d : ℕ) {D e : ℚ} (h : D < e) :
    ∃ c : ℚ, 1 < c ∧ c ^ d * D < e := by
  have hn : Continuous (fun c : ℚ => c ^ d * D) := by fun_prop
  have hv : ∀ᶠ c in 𝓝 (1:ℚ), c^d * D < e := (hn.tendsto 1).eventually_lt_const (by simpa using h)
  have hvv : ∀ᶠ c in 𝓝[>] (1:ℚ), c^d * D < e := hv.filter_mono nhdsWithin_le_nhds
  exact (hvv.and (self_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (1:ℚ), 1 < c)).exists.imp
    (fun c hc => ⟨hc.2, hc.1⟩)

/-- Transfer a cube-admissible rational sum-zero lattice to a weighted integer
linear form with a dyadic exclusion box and almost the same normalized height. -/
theorem radix_transfer {d : ℕ} (F : Matrix (Fin (d+1)) (Fin d) ℚ)
    (hF : ∀ x : Fin d → ℤ, (∀ i, |(F *ᵥ (fun j => (x j : ℚ))) i| < 1) → x = 0)
    (hzero : ∀ j, ∑ i, F i j = 0) (hdet : (F.submatrix Fin.castSucc id).det ≠ 0)
    {e : ℚ} (he : |(F.submatrix Fin.castSucc id).det| < e) :
    ∃ (k : ℕ) (a : Fin (d+1) → ℤ), 0 < k ∧
      (∀ z : Fin (d+1) → ℤ, (∀ i, |z i| < (2:ℤ)^k) → (∑ i, a i * z i) = 0 → z = 0) ∧
      (∀ i, |(a i : ℚ)| ≤ e * 2^(k*d)) := by
  let B := F.submatrix Fin.castSucc id
  obtain ⟨c,hc,hc'⟩ := transfer_dilate d he
  obtain ⟨h,M,hh,hMB⟩ := rat_clear_denominators B
  have hh' : 0 < (h:ℚ) := by exact_mod_cast hh
  have hMdet : (M.det : ℚ) = (h:ℚ)^d * B.det := by
    change (Int.castRingHom ℚ) M.det = _
    rw [RingHom.map_det]
    change (M.map (Int.cast : ℤ → ℚ)).det = _
    rw [hMB, det_smul, Fintype.card_fin]
  have hM : M.det ≠ 0 := fun h0 => (mul_ne_zero (pow_ne_zero _ hh'.ne') hdet)
    (by simpa [h0] using hMdet.symm)
  obtain ⟨U,V,s,hU,hV,hdiag⟩ := int_diagonalization M hM
  obtain ⟨R,A0,E,hR,hA,hAz,hframe⟩ := primitive_frame M U V s hU hV hdiag
  have hstep (i j : Fin d) : (A0 i.castSucc j : ℚ) = (h : ℚ) * F i.castSucc j := by
    have hm : A0 i.castSucc j = M i j := congrFun (congrFun hA i) j
    rw [hm]
    exact congrFun (congrFun hMB i) j
  have hfull (i j) : (A0 i j : ℚ) = (h : ℚ) * F i j := by
    induction i using Fin.lastCases with
    | cast i => exact hstep i j
    | last =>
      have ha : ∑ i, (A0 i j : ℚ) = 0 := by exact_mod_cast hAz j
      rw [Fin.sum_univ_castSucc] at ha
      simp_rw [hstep, ← Finset.mul_sum] at ha
      have hf := hzero j
      rw [Fin.sum_univ_castSucc] at hf
      linarith [congrArg (fun x : ℚ => (h : ℚ) * x) hf]
  let r := c / (h : ℚ)
  obtain ⟨q,hq⟩ := exists_dyadic_round r
  let X (k : ℕ) : Matrix (Fin (d+1)) (Fin d) ℤ := q k • A0 + E
  let G (k : ℕ) : Matrix (Fin (d+1)) (Fin d) ℚ := fun i j => (X k i j : ℚ) / 2^k
  have ht : Tendsto (fun k : ℕ => 1 / (2:ℚ)^k) atTop (𝓝 0) := by
    simpa only [div_pow, one_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℚ)/2) (by norm_num) (by norm_num))
  have hG : Tendsto G atTop (𝓝 (c • F)) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    have hlim : r * (A0 i j : ℚ) + (0:ℚ) * (E i j : ℚ) = (c • F) i j := by
      dsimp only [r]
      rw [hfull, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, ← mul_assoc,
          div_mul_cancel₀ _ hh'.ne']
    rw [← hlim]
    refine ((hq.mul_const (A0 i j : ℚ)).add (ht.mul_const (E i j : ℚ))).congr fun k => ?_
    dsimp [G,X, Matrix.add_apply, Matrix.smul_apply]
    push_cast
    ring
  have hstable := eventually_minStable F hdet hF c hc G hG
  let w (k : ℕ) := bidWt (fun j => q k * s j) ᵥ* R
  have hu : |U.det| = 1 := by rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
  have hv : |V.det| = 1 := by rcases Int.isUnit_iff.mp hV with h | h <;> simp [h]
  have hs : |bidWt s (Fin.last d)| = |M.det| := by
    have hm := congrArg (fun A : Matrix (Fin d) (Fin d) ℤ => |A.det|) hdiag
    simpa [det_mul,det_diagonal,abs_mul,hu,hv,bidWt_last,abs_pow] using hm.symm
  have hs' : |(bidWt s (Fin.last d) : ℚ)| = |(M.det : ℚ)| := by exact_mod_cast hs
  have hsmall : |r ^ d * (bidWt s (Fin.last d) : ℚ)| < e := by
    dsimp only [r]
    rwa [abs_mul, abs_pow, abs_of_nonneg (div_nonneg (le_of_lt (zero_lt_one.trans hc)) hh'.le),
      hs',hMdet,abs_mul,abs_pow,abs_of_pos hh',div_pow,← mul_assoc,div_mul_cancel₀ _
        (pow_ne_zero d hh'.ne')]
  have hsize : ∀ᶠ k : ℕ in atTop, ∀ i, |(w k i : ℚ)| ≤ e * 2^(k*d) := by
    refine eventually_all.mpr fun i => ?_
    have hx := (bidLimit s R hR q r hq i).abs.eventually_lt_const hsmall
    filter_upwards [hx] with k hk
    change |(w k i : ℚ) / 2^(k*d)| < e at hk
    rw [abs_div, abs_of_pos (show (0:ℚ)<2^(k*d) by positivity)] at hk
    exact ((div_lt_iff₀ (by positivity)).mp hk).le
  obtain ⟨k,hk,hn,hb⟩ := ((eventually_gt_atTop 0).and (hstable.and hsize)).exists
  refine ⟨k, w k, hk, ?_, hb⟩
  intro z hz hrel
  obtain ⟨y,hy⟩ := hframe (q k) z hrel
  change X k *ᵥ y = z at hy
  have hy' (i) : ((G k) *ᵥ (fun j => (y j : ℚ))) i = (z i : ℚ) / 2^k := by
    rw [←hy]
    simp only [G, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, div_mul_eq_mul_div]
  have hzero' := hn y (fun i => by
    rw [hy' i, abs_div, abs_of_pos (show (0:ℚ)<2^k by positivity), div_lt_one (by positivity)]
    exact_mod_cast hz i)
  rw [hzero', mulVec_zero] at hy
  exact hy.symm

end Erdos1
