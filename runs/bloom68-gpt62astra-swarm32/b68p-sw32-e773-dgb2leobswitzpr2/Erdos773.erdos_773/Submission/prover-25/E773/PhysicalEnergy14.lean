import Submission.E773.PieceSelection
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Tactic.LinearCombination

/-! # Hereditary energy of the physical Wigner level sets

`E773.hereditary_W_grid_real` proves `δ⁴ |S|⁴ ≤ P E(S)` in the original
phase plane `ℤ × AddCircle 1`, for arbitrary nonnegative thresholds. Its
integer specialization `E773.hereditary_W_grid` and
`E773.Selection14.hereditary_of_W_grid` provide the selection ABI.

Translated states are realized on the physical box `[-2N,2N]` with the
`1/√N` normalization. The only embedding modulo `P` is the summation
index `n ∈ [-N,N]` of a single Fourier transform, so `2*N < P` suffices.
Neither differences of time shifts nor additive energies are computed modulo `P`.

The abstract Gram estimate and DFT Parseval proof in `Core` are adapted from
`Work773.WignerEnergy` (prover8, f-191).
-/
namespace E773.PhysicalEnergy14.Core

open Finset
open scoped BigOperators Pointwise InnerProductSpace

variable {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma exists_align (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  · exact ⟨(‖z‖ : ℂ) / z, by rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)], div_mul_cancel₀ _ hz⟩

/-- Phase-align a finite family against `f`, then bound the norm of its sum by the
absolute Gram sum. The family need not consist of translates or of unit vectors. -/
theorem sq_sum_norm_inner_le_gram {ι : Type*} (S : Finset ι) (f : H) (X : ι → H)
    (hf : ‖f‖ ≤ 1) :
    (∑ u ∈ S, ‖⟪f, X u⟫_ℂ‖) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ S, ‖⟪X u, X v⟫_ℂ‖ := by
  classical
  choose c hc hc' using fun u => exists_align ⟪f, X u⟫_ℂ
  let y u := c u • X u
  let g := ∑ u ∈ S, y u
  have hfg : ⟪f, g⟫_ℂ = ((∑ u ∈ S, ‖⟪f, X u⟫_ℂ‖ : ℝ) : ℂ) := by
    simp only [g, y, inner_sum, inner_smul_right, hc', Complex.ofReal_sum]
  have hsum : (∑ u ∈ S, ‖⟪f, X u⟫_ℂ‖) ≤ ‖g‖ := calc
    _ = ‖⟪f, g⟫_ℂ‖ := by rw [hfg, Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
    _ ≤ ‖f‖ * ‖g‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = _ := one_mul _
  calc
    _ ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hsum 2
    _ = ‖⟪g, g⟫_ℂ‖ := (norm_sq_eq_re_inner (𝕜 := ℂ) g).trans (inner_self_re_eq_norm _)
    _ = ‖∑ u ∈ S, ∑ v ∈ S, ⟪y u, y v⟫_ℂ‖ := by
      rw [show ⟪g, g⟫_ℂ = ∑ u ∈ S, ⟪y u, g⟫_ℂ from sum_inner S y g]
      simp only [g, inner_sum]
    _ ≤ ∑ u ∈ S, ‖∑ v ∈ S, ⟪y u, y v⟫_ℂ‖ := norm_sum_le ..
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, ‖⟪y u, y v⟫_ℂ‖ := sum_le_sum fun _ _ => norm_sum_le ..
    _ = _ := by simp only [y, inner_smul_left, inner_smul_right, norm_mul, RCLike.norm_conj,
          hc, one_mul]

/-- Norm identities for an orbit at the base point and between pairs in `S`. This
form also works if the chosen definition of `W` differs from the coefficient by a phase. -/
structure CoeffOn [Sub G] (S : Finset G) (f : H) (X : G → H) (W : G → ℂ) : Prop where
  base : ∀ u ∈ S, ‖⟪f, X u⟫_ℂ‖ = ‖W u‖
  gram : ∀ u ∈ S, ∀ v ∈ S, ‖⟪X u, X v⟫_ℂ‖ = ‖W (v - u)‖

/-- A hereditary lower bound on the ordered-pair sum of difference coefficients. -/
theorem CoeffOn.le_sum_norm_sub [Sub G] {S : Finset G} {f : H} {X : G → H} {W : G → ℂ}
    (h : CoeffOn S f X W) (hf : ‖f‖ ≤ 1) {l : ℝ} (hl : 0 ≤ l)
    (hlarge : ∀ u ∈ S, l ≤ ‖W u‖) :
    l ^ 2 * (S.card : ℝ) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ S, ‖W (v - u)‖ := by
  have hsum : l * (S.card : ℝ) ≤ ∑ u ∈ S, ‖⟪f, X u⟫_ℂ‖ := by
    simpa [mul_comm] using
      sum_le_sum (s := S) fun u hu => (hlarge u hu).trans_eq (h.base u hu).symm
  calc
    _ = (l * (S.card : ℝ)) ^ 2 := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hsum 2
    _ ≤ _ := sq_sum_norm_inner_le_gram S f X hf
    _ = _ := sum_congr rfl fun u hu => sum_congr rfl fun v hv => h.gram u hu v hv

section Energy

variable [AddCommGroup G] [DecidableEq G] {S D : Finset G}

/-- Number of ordered pairs `(u,v) ∈ S × S` with `v - u = d`. -/
def diffCount (S : Finset G) (d : G) : ℕ :=
  ((S ×ˢ S).filter fun uv => uv.2 - uv.1 = d).card

/-- Group a sum by differences inside any finite superset `D` of `S - S`. -/
theorem sum_sub_eq_sum_diffCount {R : Type*} [Semiring R] (w : G → R) (hD : S - S ⊆ D) :
    ∑ u ∈ S, ∑ v ∈ S, w (v - u) = ∑ d ∈ D, (diffCount S d : R) * w d := by
  have hm (uv : G × G) (huv : uv ∈ S ×ˢ S) : uv.2 - uv.1 ∈ D :=
    hD (sub_mem_sub (mem_product.mp huv).2 (mem_product.mp huv).1)
  simpa only [sum_product, sum_const, nsmul_eq_mul, diffCount] using
    (sum_fiberwise_of_maps_to' (g := fun uv : G × G => uv.2 - uv.1) hm w).symm

/-- The difference-multiplicity formula for Mathlib's (sum-quadruple) additive energy. -/
theorem addEnergy_eq_sum_diffCount_sq (hD : S - S ⊆ D) :
    S.addEnergy S = ∑ d ∈ D, diffCount S d ^ 2 := by
  have cross (a b c d : G) : a + c = b + d ↔ d - c = a - b := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm d b, eq_comm]
  calc
    _ = ∑ a ∈ S, ∑ b ∈ S, diffCount S (a - b) := by
      simp only [addEnergy, diffCount, card_eq_sum_ones, sum_filter, sum_product, cross]
    _ = ∑ u ∈ S, ∑ v ∈ S, diffCount S (v - u) := sum_comm
    _ = _ := by simpa only [Nat.cast_id, sq] using sum_sub_eq_sum_diffCount (diffCount S) hD

/-- Cauchy–Schwarz on the difference multiplicities. No frequency cutoff or popularity loss. -/
theorem sq_sum_sub_le_addEnergy_mul (w : G → ℝ) (hD : S - S ⊆ D) :
    (∑ u ∈ S, ∑ v ∈ S, w (v - u)) ^ 2 ≤ (S.addEnergy S : ℝ) * ∑ d ∈ D, w d ^ 2 := by
  rw [sum_sub_eq_sum_diffCount w hD, addEnergy_eq_sum_diffCount_sq hD]
  push_cast
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- Division-free form, meaningful also when the coefficient mass is zero. -/
theorem CoeffOn.le_addEnergy_mul {f : H} {X : G → H} {W : G → ℂ} (h : CoeffOn S f X W)
    (hf : ‖f‖ ≤ 1) {l P : ℝ} (hl : 0 ≤ l) (hlarge : ∀ u ∈ S, l ≤ ‖W u‖)
    (hD : S - S ⊆ D) (hmass : ∑ d ∈ D, ‖W d‖ ^ 2 ≤ P) :
    l ^ 4 * (S.card : ℝ) ^ 4 ≤ (S.addEnergy S : ℝ) * P := calc
  _ = (l ^ 2 * (S.card : ℝ) ^ 2) ^ 2 := by ring
  _ ≤ _ := pow_le_pow_left₀ (by positivity) (h.le_sum_norm_sub hf hl hlarge) 2
  _ ≤ _ := sq_sum_sub_le_addEnergy_mul (fun d => ‖W d‖) hD
  _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)

end Energy

namespace Fourier
open ZMod
open scoped ComplexConjugate
variable {P : ℕ} [NeZero P]

/-- Transposition of the finite DFT kernel (without complex conjugation). -/
private theorem sum_dft_mul (F B : ZMod P → ℂ) :
    ∑ k, dft F k * B k = ∑ j, F j * dft B j := by
  simp only [dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_comm j k]; ring

private theorem dft_conj_apply (F : ZMod P → ℂ) (j : ZMod P) :
    dft (fun k => conj (F k)) j = conj (dft F (-j)) := by
  simp only [dft_apply, smul_eq_mul, mul_neg, neg_neg, map_sum, map_mul,
    ← AddChar.map_neg_eq_conj (G := ZMod P) (K := ℂ) stdAddChar]

/-- Parseval for Mathlib's unnormalized cyclic DFT, with the precise factor `P`. -/
theorem sum_norm_dft_sq (F : ZMod P → ℂ) :
    ∑ k, ‖dft F k‖ ^ 2 = (P : ℝ) * ∑ n, ‖F n‖ ^ 2 := by
  have sqcast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sqcast]
  rw [sum_dft_mul F (fun k => conj (dft F k))]
  simp only [dft_conj_apply, dft_dft, neg_neg, smul_eq_mul, map_mul, map_natCast, mul_sum]
  exact sum_congr rfl fun n _ => by ring

end Fourier
end E773.PhysicalEnergy14.Core

/- The finite physical translate family -/
namespace E773.PhysicalEnergy14

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

private lemma eAdd (s t : T) : e (s + t) = e s * e t :=
  congrArg ((↑) : Circle → ℂ) (AddCircle.toCircle_add s t)

private lemma eNeg (t : T) : e (-t) = conj (e t) :=
  (congrArg ((↑) : Circle → ℂ) (AddCircle.toCircle_neg t)).trans (Circle.coe_inv_eq_conj _)

private lemma normE (t : T) : ‖e t‖ = 1 := Circle.norm_coe _

private lemma eZero : e 0 = 1 := congrArg ((↑) : Circle → ℂ) AddCircle.toCircle_zero

/-- Frequency reflection is exact conjugation for the real physical signal. -/
theorem W_neg_frequency (N : ℕ) (f : RF) (h : ℤ) (t : T) :
    W N f h (-t) = conj (W N f h t) := by
  simp only [W, zsmul_neg, eNeg, map_div₀, map_sum, map_mul, Complex.conj_ofReal, map_natCast]

/-- In particular the same threshold can be used in a reflected slot. -/
theorem norm_W_neg_frequency (N : ℕ) (f : RF) (h : ℤ) (t : T) :
    ‖W N f h (-t)‖ = ‖W N f h t‖ := by rw [W_neg_frequency, RCLike.norm_conj]

private lemma zero_mem_box (N : ℕ) : (0 : ℤ) ∈ box N := by simp [box]

/-- Translating the larger summation box still covers the entire support. -/
private lemma sum_shift_box {A : Type*} [AddCommMonoid A] {N : ℕ} {h : ℤ}
    (hh : h ∈ box N) (g : ℤ → A) (hg : ∀ m ∉ box N, g m = 0) :
    (∑ n ∈ box (2*N), g (n+h)) = ∑ m ∈ box N, g m := by
  have hi : Set.InjOn (fun n : ℤ => n+h) ↑(box (2*N)) := fun _ _ _ _ => add_right_cancel
  rw [← sum_image hi]
  apply (sum_subset _ (fun m _ hm => hg m hm)).symm
  intro m hm
  refine mem_image.mpr ⟨m-h, ?_, sub_add_cancel ..⟩
  have := mem_Icc.mp (show h ∈ Icc _ _ from hh)
  have := mem_Icc.mp (show m ∈ Icc _ _ from hm)
  apply mem_Icc.mpr
  push_cast
  omega

/-- The unnormalized state has physical index `n` (not an index modulo `P`). -/
def rawState (N : ℕ) (f : RF) (u : Plane) : EuclideanSpace ℂ (box (2*N)) :=
  WithLp.toLp 2 fun n => e ((-n.val) • u.2) * (f (n.val + u.1) : ℂ)

private lemma raw_apply (N : ℕ) (f : RF) (u : Plane) (n : ↥(box (2*N))) :
    (rawState N f u).ofLp n = e ((-n.val) • u.2) * (f (n.val + u.1) : ℂ) := rfl

/-- The normalizing denominator is `√N`, not the square root of the cardinality of the box. -/
def state (N : ℕ) (f : RF) (u : Plane) : EuclideanSpace ℂ (box (2*N)) :=
  (Real.sqrt N : ℂ)⁻¹ • rawState N f u

private lemma raw_inner {N : ℕ} {f : RF} (hf : supp (box N) f) (u v : Plane)
    (hu : u.1 ∈ box N) :
    ⟪rawState N f u, rawState N f v⟫_ℂ = e (u.1 • (v.2-u.2)) *
      ∑ n ∈ box N, ((f (n + (v.1-u.1)) * f n : ℝ) : ℂ) * e ((-n) • (v.2-u.2)) := by
  let g (m : ℤ) := ((f (m + (v.1-u.1)) * f m : ℝ) : ℂ) * e ((-m) • (v.2-u.2))
  have hshift := sum_shift_box hu g (fun m hm => by simp [g, hf m hm])
  have hphase (n : ℤ) : e ((-n) • v.2) * conj (e ((-n) • u.2)) =
      e (u.1 • (v.2-u.2)) * e ((-(n+u.1)) • (v.2-u.2)) := by
    rw [← eNeg, ← eAdd, ← eAdd]
    congr 1
    simp only [neg_zsmul, zsmul_sub, add_zsmul]
    abel
  change _ = e (u.1 • (v.2-u.2)) * ∑ m ∈ box N, g m
  rw [← hshift, mul_sum, ← sum_coe_sort]
  simp only [PiLp.inner_apply, RCLike.inner_apply, raw_apply, map_mul, Complex.conj_ofReal]
  refine sum_congr rfl fun n _ => ?_
  dsimp [g]
  rw [show (n : ℤ) + u.1 + (v.1 - u.1) = (n : ℤ) + v.1 by abel, Complex.ofReal_mul]
  linear_combination hphase n.val * (f (n.val + v.1) : ℂ) * (f (n.val + u.1) : ℂ)

/-- Exact absolute Gram covariance for physical W. No period or restriction on `v` is needed. -/
theorem norm_inner_state {N : ℕ} {f : RF} (hf : supp (box N) f) (u v : Plane)
    (hu : u.1 ∈ box N) :
    ‖⟪state N f u, state N f v⟫_ℂ‖ = ‖W N f (v.1-u.1) (v.2-u.2)‖ := by
  have hc : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp only [state, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    ← mul_assoc, hc, raw_inner hf u v hu, norm_mul, normE, W, norm_div, norm_inv,
    Complex.norm_natCast]
  ring

private lemma W_zero_zero (N : ℕ) (f : RF) : W N f 0 0 = (l2sq N f : ℂ) := by
  simp only [W, l2sq, mean, add_zero, zsmul_zero, eZero, mul_one, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast, sq]

theorem norm_state_zero_le_one {N : ℕ} {f : RF} (hf : supp (box N) f)
    (hsize : l2sq N f ≤ 1) : ‖state N f 0‖ ≤ 1 := by
  have hnn : 0 ≤ l2sq N f := by unfold l2sq mean; positivity
  have h : ‖state N f 0‖ ^ 2 = l2sq N f := calc
    _ = ‖⟪state N f 0, state N f 0⟫_ℂ‖ :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).trans (inner_self_re_eq_norm _)
    _ = _ := by
      rw [norm_inner_state hf 0 0 (zero_mem_box _), sub_self, sub_self, W_zero_zero,
        Complex.norm_of_nonneg hnn]
  nlinarith [norm_nonneg (state N f 0)]

/-- Physical coefficients and their differences have a common finite Hilbert realization. -/
theorem physicalCoeffOn {N : ℕ} {f : RF} (hf : supp (box N) f) (S : Finset Plane)
    (hS : ∀ u ∈ S, u.1 ∈ box N) :
    Core.CoeffOn S (state N f 0) (state N f) (fun u => W N f u.1 u.2) where
  base u _ := by simpa using norm_inner_state hf 0 u (zero_mem_box _)
  gram u hu v _ := norm_inner_state hf u v (hS u hu)

end
end E773.PhysicalEnergy14

/- Exact finite Parseval on the physical frequency grid -/
namespace E773.PhysicalEnergy14

noncomputable section
open Finset ZMod
open scoped ComplexConjugate BigOperators Pointwise

private def boxEmbedding {N P : ℕ} (hNP : 2*N < P) : ↥(box N) ↪ ZMod P where
  toFun n := (n.val : ZMod P)
  inj' a b hab := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_abs_lt_dvd ((intCast_eq_intCast_iff_dvd_sub b.val a.val P).mp hab.symm)
    have := mem_Icc.mp (show a.val ∈ Icc _ _ from a.2)
    have := mem_Icc.mp (show b.val ∈ Icc _ _ from b.2)
    exact abs_lt.mpr ⟨by omega, by omega⟩

/-- Only the summation index in the DFT is padded modulo `P`. Time lags are never reduced. -/
private def padded {N P : ℕ} (hNP : 2*N < P) (z : ℤ → ℂ) : ZMod P → ℂ :=
  Function.extend (boxEmbedding hNP) (fun n => z n.val) 0

private lemma sum_padded {R : Type*} [AddCommMonoid R] {N P : ℕ} [NeZero P]
    (hNP : 2*N < P) (z : ℤ → ℂ) (F : ZMod P → ℂ → R) (hF : ∀ n, F n 0 = 0) :
    ∑ j, F j (padded hNP z j) = ∑ i ∈ box N, F (i : ZMod P) (z i) := by
  rw [← sum_coe_sort (box N)]
  apply (Fintype.sum_of_injective _ (boxEmbedding hNP).injective _ _ _ _).symm
  · intro j hj
    have hj0 : padded hNP z j = 0 := Function.extend_apply' _ (0 : ZMod P → ℂ) j hj
    rw [hj0, hF]
  · intro i
    exact congrArg (F (i.val : ZMod P)) ((boxEmbedding hNP).injective.extend_apply
      (fun a => z a.val) (0 : ZMod P → ℂ) i).symm

private lemma char_grid {P : ℕ} [NeZero P] (n : ℤ) (k : ZMod P) :
    stdAddChar (-((n : ZMod P)*k)) = e ((-n) • toAddCircle k) := by
  rw [← map_zsmul, zsmul_eq_mul, Int.cast_neg, neg_mul]
  rfl

private lemma dft_padded {N P : ℕ} [NeZero P] (hNP : 2*N < P) (z : ℤ → ℂ) (k : ZMod P) :
    dft (padded hNP z) k = ∑ n ∈ box N, z n * e ((-n) • toAddCircle k) := by
  rw [dft_apply]
  simp only [smul_eq_mul]
  rw [sum_padded hNP z (fun j v => stdAddChar (-(j*k)) * v) (by simp)]
  exact sum_congr rfl fun n _ => by rw [char_grid, mul_comm]

/-- Parseval for each physical lag on the full torsion grid. -/
theorem sum_grid_slice {N P : ℕ} [NeZero P] (hNP : 2*N < P) (f : RF) (h : ℤ) :
    ∑ k : ZMod P, ‖W N f h (toAddCircle k)‖^2 =
      (P:ℝ) * ((∑ n ∈ box N, (f (n+h))^2 * (f n)^2) / (N:ℝ)^2) := by
  let z (n : ℤ) : ℂ := ((f (n+h) * f n : ℝ) : ℂ)
  have hW (k : ZMod P) : W N f h (toAddCircle k) = dft (padded hNP z) k / (N : ℂ) := by
    rw [dft_padded]; rfl
  simp only [hW, norm_div, Complex.norm_natCast, div_pow, ← sum_div, Core.Fourier.sum_norm_dft_sq]
  rw [sum_padded hNP z (fun _ v => ‖v‖^2) (by simp)]
  simp only [z, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_div_assoc]

private lemma lag_row_le {N : ℕ} {f : RF} (hf : supp (box N) f) (H : Finset ℤ) (n : ℤ) :
    ∑ h ∈ H, (f (n+h))^2 ≤ ∑ m ∈ box N, (f m)^2 := by
  let I := H.image (fun h => n+h)
  calc
    _ = ∑ m ∈ I, (f m)^2 := (sum_image (fun _ _ _ _ => add_left_cancel)).symm
    _ ≤ ∑ m ∈ box N ∪ I, (f m)^2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun m _ _ => sq_nonneg _)
    _ = _ := (sum_subset subset_union_left (fun m _ hm => by simp [hf m hm])).symm

private lemma lag_sum_le {N : ℕ} {f : RF} (hf : supp (box N) f) (H : Finset ℤ) :
    ∑ h ∈ H, ∑ n ∈ box N, (f (n+h))^2 * (f n)^2 ≤ (∑ m ∈ box N, (f m)^2)^2 := by
  rw [sum_comm, sq, mul_sum]
  apply sum_le_sum
  intro n _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (lag_row_le hf H n) (sq_nonneg _)

/-- Bessel bound on the whole frequency grid for any finite set of integer lags. -/
theorem sum_grid_lags_le {N P : ℕ} [NeZero P] (hNP : 2*N < P) {f : RF}
    (hf : supp (box N) f) (H : Finset ℤ) :
    ∑ h ∈ H, ∑ k : ZMod P, ‖W N f h (toAddCircle k)‖^2 ≤ (P:ℝ)*(l2sq N f)^2 := by
  simp only [sum_grid_slice hNP, ← mul_sum, ← sum_div, l2sq, mean, div_pow]
  gcongr
  exact lag_sum_le hf H

private def grid (P : ℕ) [NeZero P] : Finset T := by
  classical
  exact univ.image (toAddCircle (N:=P))

private lemma mem_grid {P : ℕ} [NeZero P] {t : T} (ht : P • t = 0) : t ∈ grid P := by
  obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos P)).mp ht
  apply mem_image.mpr
  refine ⟨(m : ZMod P), mem_univ _, ?_⟩
  simpa only [toAddCircle_natCast, mul_one] using hm

/-- The mass estimate is valid for arbitrary physical points confined to the grid. -/
theorem grid_mass_le {N P : ℕ} (hNP : 2*N < P) {f : RF} (hf : supp (box N) f)
    (D : Finset Plane) (hgrid : ∀ z ∈ D, P • z.2 = 0) :
    ∑ z ∈ D, ‖W N f z.1 z.2‖^2 ≤ (P:ℝ)*(l2sq N f)^2 := by
  classical
  have : NeZero P := ⟨by omega⟩
  let H := D.image Prod.fst
  have hsub : D ⊆ H ×ˢ grid P := fun z hz => mem_product.mpr
    ⟨mem_image_of_mem _ hz, mem_grid (hgrid z hz)⟩
  calc
    _ ≤ ∑ z ∈ H ×ˢ grid P, ‖W N f z.1 z.2‖^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = ∑ h ∈ H, ∑ k : ZMod P, ‖W N f h (toAddCircle k)‖^2 := by
      rw [sum_product]
      simp only [grid, sum_image (toAddCircle_injective P).injOn]
    _ ≤ _ := sum_grid_lags_le hNP hf H

end
end E773.PhysicalEnergy14

/- Public physical Wigner energy and selection interfaces -/
namespace E773

noncomputable section
open Finset
open scoped BigOperators Pointwise
set_option linter.style.openClassical false
open scoped Classical

/-- Fourth-power energy bound for a physical Wigner level set on the `P`-torsion grid.
The additive energy is taken in `ℤ × AddCircle 1`, not in a cyclic substitute. -/
theorem hereditary_W_grid_real {N P : ℕ} (hNP : 2*N < P) {f : RF}
    (hf : supp (box N) f) (h2 : l2sq N f ≤ 1) (S : Finset Plane)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ u ∈ S, u.1 ∈ box N ∧ P • u.2 = 0 ∧ δ ≤ ‖W N f u.1 u.2‖) :
    δ^4 * (S.card:ℝ)^4 ≤ (P:ℝ) * (S.addEnergy S:ℝ) := by
  have hd : ∀ z ∈ S-S, P • z.2 = 0 := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
    rw [Prod.snd_sub, nsmul_sub, (hS u hu).2.1, (hS v hv).2.1, sub_self]
  have hnn : 0 ≤ l2sq N f := by unfold l2sq mean; positivity
  have hm := (PhysicalEnergy14.grid_mass_le hNP hf (S-S) hd).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg P) (pow_le_one₀ hnn h2))
  rw [mul_comm (P:ℝ)]
  exact (PhysicalEnergy14.physicalCoeffOn hf S (fun u hu => (hS u hu).1)).le_addEnergy_mul
    (PhysicalEnergy14.norm_state_zero_le_one hf h2) hδ (fun u hu => (hS u hu).2.2)
    (fun _ h => h) hm

/-- Division-free integer estimate before any upper bound on `P` is imposed. -/
theorem hereditary_W_grid_nat {N K P : ℕ} (hK : 0 < K) (hNP : 2*N < P) {f : RF}
    (hf : supp (box N) f) (h2 : l2sq N f ≤ 1) (S : Finset Plane)
    (hS : ∀ u ∈ S, u.1 ∈ box N ∧ P • u.2 = 0 ∧ 1 / (K:ℝ) ≤ ‖W N f u.1 u.2‖) :
    S.card^4 ≤ K^4 * P * S.addEnergy S := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have h := hereditary_W_grid_real hNP hf h2 S (δ := 1/(K:ℝ)) (by positivity) hS
  have h' : (S.card:ℝ)^4 ≤ (K:ℝ)^4 * P * (S.addEnergy S:ℝ) := calc
    _ = (K:ℝ)^4 * ((1/(K:ℝ))^4 * (S.card:ℝ)^4) := by field_simp
    _ ≤ (K:ℝ)^4 * ((P:ℝ) * (S.addEnergy S:ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring
  exact_mod_cast h'

/-- `K^5*N` version for `Selection14`: hypotheses are inherited by every subset of `S`. -/
theorem hereditary_W_grid {N K P : ℕ} (hK : 2 ≤ K) (hNP : 2*N < P) (hP : P ≤ K*N)
    {f : RF} (hf : supp (box N) f) (h2 : l2sq N f ≤ 1) (S : Finset Plane)
    (hS : ∀ u ∈ S, u.1 ∈ box N ∧ P • u.2 = 0 ∧ 1 / (K:ℝ) ≤ ‖W N f u.1 u.2‖) :
    S.card^4 ≤ K^5 * N * S.addEnergy S := calc
  _ ≤ K^4 * P * S.addEnergy S := hereditary_W_grid_nat (by omega) hNP hf h2 S hS
  _ ≤ K^4 * (K*N) * S.addEnergy S := by gcongr
  _ = _ := by ring

/-- Direct constructor for the exact `Hereditary` field used by `Selection14.Slot`. -/
theorem Selection14.hereditary_of_W_grid {N K P : ℕ} (hK : 2 ≤ K) (hNP : 2*N < P)
    (hP : P ≤ K*N) {f : RF} (hf : supp (box N) f) (h2 : l2sq N f ≤ 1)
    (R : Finset Selection14.Label) (v : Selection14.Label → Plane)
    (hv : ∀ y ∈ R, (v y).1 ∈ box N ∧ P • (v y).2 = 0 ∧ 1/(K:ℝ) ≤ ‖W N f (v y).1 (v y).2‖) :
    Selection14.Hereditary N K R v := by
  intro S hS
  apply hereditary_W_grid hK hNP hP hf h2 S
  intro u hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (hS hu)
  exact hv y hy

end
end E773
