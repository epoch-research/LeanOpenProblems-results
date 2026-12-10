import FormalConjecturesUtil

/-!
# Minors of a nearly equi-normal lattice

The signed maximal minors of a matrix with one more row than column are coordinates of
its normal. They vary polynomially and, for a primitive integral matrix, their common
integral orthogonal kernel is exactly the image of the original matrix.
-/

namespace CyclicPack

open Matrix Filter
open scoped BigOperators Topology

variable {d : ℕ} {R : Type*} [CommRing R]

/-- Signed maximal minors, with the orientation given by a last-column completion. -/
noncomputable def rectNormal (T : Matrix (Fin (d+1)) (Fin d) R) (i : Fin (d+1)) : R :=
  (-1 : R) ^ (i.val+d) * (T.submatrix i.succAbove id).det

/-- The signed minors are a row of the adjugate, for any completion. -/
theorem rectNormal_eq_adjugate (U : Matrix (Fin (d+1)) (Fin (d+1)) R) (i : Fin (d+1)) :
    rectNormal (U.submatrix id Fin.castSucc) i = U.adjugate (Fin.last d) i := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [rectNormal, Fin.succAbove_last, submatrix_submatrix]

theorem rectNormal_smul (T : Matrix (Fin (d+1)) (Fin d) R) (s : R) (i : Fin (d+1)) :
    rectNormal (s • T) i = s^d * rectNormal T i := by
  rw [rectNormal, rectNormal, submatrix_smul, Pi.smul_apply, Pi.smul_apply, det_smul, Fintype.card_fin]; ring

theorem rectNormal_map {S : Type*} [CommRing S] (f : R →+* S)
    (T : Matrix (Fin (d+1)) (Fin d) R) (i : Fin (d+1)) :
    f (rectNormal T i) = rectNormal (T.map f) i := by
  simp only [rectNormal, map_mul, map_pow, map_neg, map_one, RingHom.map_det]; rfl

/-- Normals of a lattice in a level hyperplane have constant coordinates. -/
theorem mul_rectNormal_eq_det_of_colSum (U : Matrix (Fin (d+1)) (Fin (d+1)) R)
    (h : R) (hsum : ∀ j, ∑ i, U i j = if j = Fin.last d then h else 0) (i : Fin (d+1)) :
    h * rectNormal (U.submatrix id Fin.castSucc) i = U.det := by
  have hrow : (1 : Fin (d+1) → R) ᵥ* U = Pi.single (Fin.last d) h := by
    ext j
    simpa [vecMul, dotProduct, Pi.single_apply] using hsum j
  have hprod := congrArg (fun v : Fin (d+1) → R => (v ᵥ* U.adjugate) i) hrow
  simpa only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, single_vecMul,
      Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, row_apply,
      rectNormal_eq_adjugate] using hprod.symm

/-- Recover an integral coefficient vector when the rectangular matrix has a
unimodular integral completion. -/
theorem exists_mulVec_eq_of_normal_zero (T : Matrix (Fin (d+1)) (Fin d) ℤ)
    (x : Fin (d+1) → ℤ) (hn : ∑ i, x i * rectNormal T i = 0)
    (hcomp : ∃ U : Matrix (Fin (d+1)) (Fin (d+1)) ℤ,
        T = U.submatrix id Fin.castSucc ∧ IsUnit U.det) :
    ∃ z : Fin d → ℤ, T *ᵥ z = x := by
  obtain ⟨U, rfl, hU⟩ := hcomp
  let w := U⁻¹ *ᵥ x
  have hw : U *ᵥ w = x := by simp only [w, mulVec_mulVec, U.mul_nonsing_inv hU, one_mulVec]
  have hfirst : (U.adjugate *ᵥ x) (Fin.last d) = 0 := by
    simpa [mulVec, dotProduct, rectNormal_eq_adjugate, mul_comm] using hn
  have hlast : w (Fin.last d) = 0 := by
    rw [← hw, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
        smul_eq_mul] at hfirst
    exact (mul_eq_zero.mp hfirst).resolve_left hU.ne_zero
  refine ⟨fun j => w j.castSucc, ?_⟩
  ext i
  have heq := congrFun hw i
  simpa [mulVec, dotProduct, Fin.sum_univ_castSucc (fun j => U i j * w j), hlast] using heq

/-- Each coordinate of the normal depends continuously on the entries. -/
theorem continuous_rectNormal [TopologicalSpace R] [IsTopologicalRing R] (i : Fin (d+1)) :
    Continuous (fun T : Matrix (Fin (d+1)) (Fin d) R => rectNormal T i) := by
  unfold rectNormal
  refine continuous_const.mul (Continuous.matrix_det ?_)
  apply continuous_matrix
  intro j k
  exact continuous_apply_apply _ _

/-- In particular a strict bound on all scaled minors survives small entrywise perturbations. -/
theorem eventually_rectNormal_bound {ι : Type*} {l : Filter ι}
    (T : Matrix (Fin (d+1)) (Fin d) ℝ) (P : ι → Matrix (Fin (d+1)) (Fin d) ℤ)
    (q : ι → ℝ) (hq : ∀ j, 0 < q j)
    (hlim : ∀ i j, Tendsto (fun k => (P k i j : ℝ) / q k) l (𝓝 (T i j)))
    (C : ℝ) (hsmall : ∀ i, |rectNormal T i| < C) :
    ∀ᶠ k in l, ∀ i, |((rectNormal (P k) i : ℤ) : ℝ)| < C * (q k)^d := by
  have hmat : Tendsto (fun k => (q k)⁻¹ • ((P k).map (Int.castRingHom ℝ))) l (𝓝 T) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [div_eq_mul_inv, mul_comm] using hlim i j
  apply eventually_all.mpr
  intro i
  have ht := ((continuous_rectNormal (R:=ℝ) i).continuousAt.tendsto.comp hmat).abs
  filter_upwards [ht.eventually_lt_const (hsmall i)] with k hk
  have hcast := rectNormal_map (Int.castRingHom ℝ) (P k) i
  change |rectNormal ((q k)⁻¹ • ((P k).map (Int.castRingHom ℝ))) i| < C at hk
  rw [rectNormal_smul, ← hcast, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr (hq k)) _), inv_pow] at hk
  change ((q k)^d)⁻¹ * |((rectNormal (P k) i : ℤ) : ℝ)| < C at hk
  rw [← div_eq_inv_mul] at hk
  exact (div_lt_iff₀ (pow_pos (hq k) d)).mp hk

/-- Choose a rational outward dilation while retaining the strict cofactor bound. -/
theorem exists_scale_minorBound (S : Matrix (Fin (d+1)) (Fin (d+1)) ℚ)
    (h : ℚ) (hpos : 0 < h) (hcol : ∀ j, ∑ i, S i j = if j = Fin.last d then h else 0)
    (C : ℝ) (hsmall : ((|S.det| / h : ℚ) : ℝ) < C) :
    ∃ a : ℚ, 1 < a ∧ ∀ P : ℕ → Matrix (Fin (d+1)) (Fin d) ℤ,
      (∀ i j, Tendsto (fun l => (P l i j : ℝ) / (2:ℝ)^l) atTop
          (𝓝 ((((a • S.submatrix id Fin.castSucc) i j) : ℚ) : ℝ))) →
      ∀ᶠ l in atTop, ∀ i, |((rectNormal (P l) i : ℤ) : ℝ)| < C * ((2:ℝ)^l)^d := by
  let T := S.submatrix id (Fin.castSucc (n:=d))
  have hcof : ∀ i, rectNormal T i = S.det / h := by
    intro i
    exact (eq_div_iff hpos.ne').mpr <| (mul_comm _ _).trans
      (mul_rectNormal_eq_det_of_colSum S h hcol i)
  have hlim : Tendsto (fun r : ℚ => (r : ℝ)^d * ((|S.det| / h : ℚ) : ℝ))
      (𝓝 1) (𝓝 ((|S.det| / h : ℚ) : ℝ)) := by
    suffices Continuous (fun r : ℚ => (r : ℝ)^d * ((|S.det| / h : ℚ) : ℝ)) by
      simpa using this.continuousAt (x:=1) |>.tendsto
    fun_prop
  obtain ⟨a, ha, hbound⟩ := (hlim.eventually_lt_const hsmall).exists_gt
  refine ⟨a, ha, ?_⟩
  intro P hP
  let B := (a • T).map (Rat.castHom ℝ)
  apply eventually_rectNormal_bound B P (fun l => (2:ℝ)^l) (fun l => by positivity) hP C
  intro i
  dsimp only [B]
  rw [← rectNormal_map, rectNormal_smul, hcof]
  change |((a^d * (S.det / h) : ℚ) : ℝ)| < C
  rw [← Rat.cast_abs, abs_mul, abs_pow, abs_of_pos (zero_lt_one.trans ha), abs_div,
    abs_of_pos hpos, Rat.cast_mul, Rat.cast_pow]
  exact hbound

end CyclicPack
