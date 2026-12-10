import Submission.FrameDefs
import Submission.Saturation
import Submission.Pivot

/-!
# From a cube-admissible rational basis to bounded integer relations

We use a single fixed integral perturbation from `Pivot.saturate`. The rounding of
its scale is done *upward*, with an additional fixed shift to pay for the
perturbation. The normalized integral matrices then converge along every dyadic scale.
-/

namespace Pivot.AnalysisBridge

open Matrix Filter
open scoped Topology

variable {n : ℕ}

/-- Signed maximal minors, written without an explicit sign convention. -/
def normal {R : Type*} [CommRing R] (B : Matrix (Fin (n+1)) (Fin n) R) (i : Fin (n+1)) : R :=
  (frame (Pi.single i 1) B).det

private theorem frame_upd {R : Type*} (v w : Fin (n+1) → R) (B : Matrix (Fin (n+1)) (Fin n) R) :
    (frame v B).updateCol 0 w = frame w B := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp

private theorem normal_smul {R : Type*} [CommRing R] (r : R) (B : Matrix (Fin (n+1)) (Fin n) R)
    (i : Fin (n+1)) : normal (r • B) i = r ^ n * normal B i := by
  let v : Fin (n+1) → R := Pi.single i 1
  have eq : (r • frame v B).updateCol 0 v = frame v (r • B) := by
    ext k j
    refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp
  change (frame v (r • B)).det = r ^ n * (frame v B).det
  rw [← eq, det_updateCol_smul_left, frame_upd]
  simp

private theorem normal_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (B : Matrix (Fin (n+1)) (Fin n) R) (i : Fin (n+1)) : f (normal B i) = normal (B.map f) i := by
  change f (frame (Pi.single i 1) B).det = _
  rw [f.map_det]
  apply congrArg det
  ext k l
  refine Fin.cases ?_ (fun j ↦ ?_) l
  · by_cases hk : k = i <;> simp [hk]
  · simp

private theorem frame_tail {R : Type*} [CommRing R] (v : Fin (n+1) → R)
    (B : Matrix (Fin (n+1)) (Fin n) R) (x : Fin n → R) :
    (frame v B).mulVec (Fin.cons 0 x) = B.mulVec x := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem tail_inj {R : Type*} [CommRing R] [NoZeroDivisors R]
    (B : Matrix (Fin (n+1)) (Fin n) R) (h : normal B 0 ≠ 0) : Function.Injective B.mulVec := by
  let v : Fin (n+1) → R := Pi.single 0 1
  intro x y hxy
  have he : Fin.cons (α := fun _ : Fin (n+1) ↦ R) 0 x = Fin.cons 0 y :=
    mulVec_injective_of_det_ne_zero (M := frame v B) h (by simpa only [frame_tail] using hxy)
  exact funext fun j ↦ congrFun he j.succ

/-- A unimodular completion makes the rectangular integer image the entire integral
kernel of its vector of signed minors (not merely a finite-index subgroup). -/
theorem normal_kernel {v : Fin (n+1) → ℤ} {B : Matrix (Fin (n+1)) (Fin n) ℤ}
    (h : IsUnit (frame v B).det) (z : Fin (n+1) → ℤ)
    (hz : ∑ i, normal B i * z i = 0) : ∃ x : Fin n → ℤ, B.mulVec x = z := by
  classical
  let F := frame v B
  have hn (i : Fin (n+1)) : normal B i = F.adjugate 0 i := by
    have hh := congrFun (Matrix.cramer_eq_adjugate_mulVec F (Pi.single i 1)) 0
    simpa only [Matrix.cramer_apply, F, frame_upd, Matrix.mulVec_single_one, Matrix.col_apply,
      normal] using hh
  let y := F⁻¹.mulVec z
  have hy : F.mulVec y = z := by
    simp only [y, Matrix.mulVec_mulVec, F.mul_nonsing_inv h, Matrix.one_mulVec]
  have hy0 : y 0 = 0 := by
    have hh : (F.adjugate.mulVec z) 0 = 0 := by
      simpa only [Matrix.mulVec, dotProduct, hn] using hz
    rw [← hy, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
    exact (mul_eq_zero.mp hh).resolve_left h.ne_zero
  refine ⟨Fin.tail y, ?_⟩
  rw [← frame_tail v, ← hy0, Fin.cons_self_tail]
  exact hy

/-- The perturbation is bounded *relative to the old lattice vector*, uniformly
in real (and hence in integral) coefficients. -/
theorem relative_bound (W E : Matrix (Fin (n+1)) (Fin n) ℝ) (hW : Function.Injective W.mulVec) :
    ∃ K : ℕ, ∀ x : Fin n → ℝ, ‖E.mulVec x‖ ≤ (K : ℝ) * ‖W.mulVec x‖ := by
  let T := E.toLin'.toContinuousLinearMap
  obtain ⟨K, _, hK⟩ := W.toLin'.injective_iff_antilipschitz.mp hW
  obtain ⟨b, hb⟩ := exists_nat_ge (‖T‖ * (K : ℝ))
  refine ⟨b, fun x ↦ ?_⟩
  calc
    ‖E.mulVec x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ ≤ ‖T‖ * ((K : ℝ) * ‖W.mulVec x‖) := mul_le_mul_of_nonneg_left
      (ZeroHomClass.bound_of_antilipschitz W.toLin' hK x) (norm_nonneg _)
    _ ≤ (b : ℝ) * ‖W.mulVec x‖ := by rw [← mul_assoc]; gcongr

private theorem normal_tendsto {W : Matrix (Fin (n+1)) (Fin n) ℝ}
    {X : ℕ → Matrix (Fin (n+1)) (Fin n) ℝ}
    (h : ∀ i j, Tendsto (fun l ↦ X l i j) atTop (𝓝 (W i j))) (i : Fin (n+1)) :
    Tendsto (fun l ↦ normal (X l) i) atTop (𝓝 (normal W i)) := by
  apply (show Continuous (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ ↦ M.det) by fun_prop).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro j
  exact Fin.cases tendsto_const_nhds (h k) j

private theorem map_pencil (W E : Matrix (Fin (n+1)) (Fin n) ℤ) (k : ℕ) :
    ((k : ℤ) • W + E).map (Int.castRingHom ℝ) =
      (k : ℝ) • W.map (Int.castRingHom ℝ) + E.map (Int.castRingHom ℝ) := by
  ext i j
  simp [Matrix.smul_apply]

/-- Integral transfer with an arbitrary (not necessarily integral) certified lower
bound `d` on the minimum. The two inequalities retain the exact leading constant. -/
theorem int_pencil_weights (W : Matrix (Fin (n+1)) (Fin n) ℤ) {d C : ℝ} (hd : 0 < d)
    (hr : normal W 0 ≠ 0)
    (hmin : ∀ x : Fin n → ℤ, x ≠ 0 → d ≤ ‖(W.map (Int.castRingHom ℝ)).mulVec (fun j ↦ (x j : ℝ))‖)
    (hsmall : ∀ i, |((normal W i : ℤ) : ℝ)| / d ^ n < C) :
    ∃ l : ℕ, 0 < l ∧ ∃ a : Fin (n+1) → ℤ,
      (∀ z : Fin (n+1) → ℤ, (∀ i, |z i| < (2 : ℤ) ^ l) → (∑ i, a i * z i) = 0 → z = 0) ∧
      (∀ i, |(a i : ℝ)| < C * (2 : ℝ) ^ (l * n)) := by
  classical
  let f := Int.castRingHom ℝ
  obtain ⟨v, E, hunit⟩ := Pivot.saturate W (tail_inj W hr)
  let Wr := W.map f
  let Er := E.map f
  have hwr : normal Wr 0 ≠ 0 := by
    rw [← normal_map]; change ((normal W 0 : ℤ) : ℝ) ≠ 0; exact_mod_cast hr
  obtain ⟨K, hK⟩ := relative_bound Wr Er (tail_inj Wr hwr)
  let q (l : ℕ) : ℝ := 2 ^ l
  have hq (l : ℕ) : 0 < q l := by dsimp [q]; positivity
  let k (l : ℕ) : ℕ := ⌈d⁻¹ * q l⌉₊ + K
  let P (l : ℕ) := (k l : ℤ) • W + E
  let X (l : ℕ) := ((k l : ℝ) / q l) • Wr + (q l)⁻¹ • Er
  have hsc (l : ℕ) : X l = (q l)⁻¹ • (P l).map f := by
    dsimp only [X, P, Wr, Er, f]
    rw [map_pencil]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have htop : Tendsto q atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hqi : Tendsto (fun l ↦ (q l)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htop
  have hratio : Tendsto (fun l ↦ (k l : ℝ) / q l) atTop (𝓝 d⁻¹) := by
    have hc := (tendsto_nat_ceil_mul_div_atTop (inv_nonneg.mpr hd.le)).comp htop
    simpa only [k, Nat.cast_add, add_div, Function.comp_def, add_zero] using
      hc.add (show Tendsto (fun l ↦ (K : ℝ) / q l) atTop (𝓝 0) from tendsto_const_nhds.div_atTop htop)
  have hX (i j) : Tendsto (fun l ↦ X l i j) atTop (𝓝 ((d⁻¹ • Wr) i j)) := by
    simpa only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero] using
      (hratio.mul_const (Wr i j)).add (hqi.mul_const (Er i j))
  have hsclt (i) : |normal (d⁻¹ • Wr) i| < C := by
    rw [normal_smul, abs_mul, abs_pow, abs_inv, abs_of_pos hd, inv_pow, mul_comm, ← div_eq_mul_inv,
      ← normal_map]
    exact hsmall i
  have hall : ∀ᶠ l in atTop, ∀ i, |normal (X l) i| < C := eventually_all.mpr fun i ↦
    ((normal_tendsto hX i).abs).eventually_lt tendsto_const_nhds (hsclt i)
  obtain ⟨l, hl, hall⟩ := ((eventually_gt_atTop 0).and hall).exists
  refine ⟨l, hl, normal (P l), ?_, ?_⟩
  · intro z hz hrel
    obtain ⟨x, rfl⟩ := normal_kernel (hunit (k l)) z hrel
    by_cases hx : x = 0
    · simp [hx]
    exfalso
    let xr : Fin n → ℝ := fun j ↦ (x j : ℝ)
    let u := Wr.mulVec xr
    let w := Er.mulVec xr
    have hpert : ‖w‖ ≤ (K : ℝ) * ‖u‖ := hK xr
    have hlo : d ≤ ‖u‖ := hmin x hx
    have hceil : q l / d ≤ (⌈d⁻¹ * q l⌉₊ : ℝ) := by
      rw [div_eq_inv_mul]; exact Nat.le_ceil _
    have hk : q l ≤ ((k l : ℝ) - (K : ℝ)) * d := by
      simpa [k] using (div_le_iff₀ hd).mp hceil
    have hdif : 0 ≤ ((k l : ℝ) - (K : ℝ)) := by simp [k]
    have hbase := hk.trans (mul_le_mul_of_nonneg_left hlo hdif)
    have htri := norm_sub_le ((k l : ℝ) • u + w) w
    rw [add_sub_cancel_right, norm_smul, Real.norm_natCast] at htri
    have hup : ‖(k l : ℝ) • u + w‖ < q l := by
      have eq : (k l : ℝ) • u + w = (f ∘ (P l).mulVec x) := by
        have hh := funext ((Int.castRingHom ℝ).map_mulVec (P l) x)
        change (f ∘ (P l).mulVec x) = ((P l).map f).mulVec xr at hh
        rw [hh, show (P l).map f = (k l : ℝ) • Wr + Er from map_pencil W E _]
        simp [u, w, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [eq, pi_norm_lt_iff (hq l)]
      intro i
      change |(((P l).mulVec x i : ℤ) : ℝ)| < (2 : ℝ) ^ l
      exact_mod_cast hz i
    nlinarith only [hpert, htri, hbase, hup]
  · intro i
    have hh := hall i
    rw [hsc, normal_smul, ← normal_map, abs_mul, abs_pow, abs_inv, abs_of_pos (hq l), inv_pow,
      mul_comm, ← div_eq_mul_inv] at hh
    change |((normal (P l) i : ℤ) : ℝ)| / q l ^ n < C at hh
    simpa only [q, pow_mul] using (div_lt_iff₀ (pow_pos (hq l) n)).mp hh

/-- A common positive denominator; its size plays no role in the transfer. -/
private theorem clear_rat (U : Matrix (Fin (n+1)) (Fin n) ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ W : Matrix (Fin (n+1)) (Fin n) ℤ,
      W.map (Int.castRingHom ℚ) = (D : ℚ) • U := by
  classical
  let den (t : Fin (n+1) × Fin n) := (U t.1 t.2).den
  let b (t : Fin (n+1) × Fin n) := ∏ u ∈ Finset.univ.erase t, den u
  refine ⟨∏ t, den t, Finset.prod_pos (fun t _ ↦ (U t.1 t.2).den_pos),
    fun i j ↦ (b (i,j) : ℤ) * (U i j).num, ?_⟩
  ext i j
  have hb : b (i,j) * (U i j).den = ∏ t, den t :=
    Finset.prod_erase_mul Finset.univ den (Finset.mem_univ (i,j))
  change (((b (i,j) : ℤ) * (U i j).num : ℤ) : ℚ) = ((∏ t, den t : ℕ) : ℚ) * U i j
  rw [← hb, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
  push_cast
  rfl

/-- The determinant for *any* first column, after taking differences against
column zero in the remaining slots. -/
private theorem diff_frame_det (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) {s : ℚ} (hs : s ≠ 0)
    (hcol : ∀ j, ∑ i, A i j = s) (v : Fin (n+1) → ℚ) :
    (frame v (fun i (j : Fin n) ↦ A i j.succ - A i 0)).det = (∑ i, v i) * (A.det / s) := by
  let U : Matrix (Fin (n+1)) (Fin n) ℚ := fun i j ↦ A i j.succ - A i 0
  have hf (b : Fin (n+1) → ℚ) : (frame b U).det = (∑ i, b i) * (U.submatrix Fin.succ id).det := by
    have hz : ∀ j : Fin (n+1), j ≠ 0 → ∑ i, frame b U i j = 0 := by
      intro j
      refine Fin.cases (by simp) (fun t _ ↦ ?_) j
      change ∑ i, (A i t.succ - A i 0) = 0
      rw [Finset.sum_sub_distrib, hcol, hcol, sub_self]
    have hm : (frame b U).submatrix Fin.succ Fin.succ = U.submatrix Fin.succ id := rfl
    simpa [hm] using
      Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det (frame b U) 0 0 hz
  have ht : (frame (A.col 0) U).det = A.det := by
    rw [← Matrix.det_transpose (frame _ U), ← Matrix.det_transpose A]
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j ↦ if j = 0 then 0 else -1) 0 (if_pos rfl)
    intro j i
    refine Fin.cases ?_ (fun t ↦ ?_) j
    · simp
    · change A i t.succ - A i 0 = _
      simp [Matrix.transpose_apply, sub_eq_add_neg]
  change (frame v U).det = _
  rw [hf]
  congr 1
  apply (eq_div_iff hs).mpr
  rw [← ht, hf, show ∑ i, A.col 0 i = s from hcol 0, mul_comm]

private theorem diff_separates (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hA : ∀ z : Fin (n+1) → ℤ, (∀ i, |(A.mulVec (fun j ↦ (z j : ℚ))) i| < 1) → z = 0)
    (x : Fin n → ℤ) (hx : x ≠ 0) :
    ∃ i, 1 ≤ |(Matrix.mulVec (fun r (j : Fin n) ↦ A r j.succ - A r 0) (fun j ↦ (x j : ℚ))) i| := by
  by_contra! h
  let z : Fin (n+1) → ℤ := Fin.cons (-(∑ j, x j)) x
  have hz : z = 0 := hA z fun i ↦ by
    have he : (A.mulVec (fun j ↦ (z j : ℚ))) i =
        (Matrix.mulVec (fun r (j : Fin n) ↦ A r j.succ - A r 0) (fun j ↦ (x j : ℚ))) i := by
      simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
      ring
    rw [he]; exact h i
  exact hx (funext fun j ↦ congrFun hz j.succ)

/-- Exact matrix-to-integer interface: no loss in the input strict constant `C`.
The input dimension is preserved, including the empty-tail case `n=0`. -/
theorem weights_of_matrix (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) {s : ℚ} {C : ℝ}
    (hs : 0 < s) (hdet : 0 < A.det) (hratio : (A.det : ℝ) / (s : ℝ) < C)
    (hcol : ∀ j, ∑ i, A i j = s)
    (hcube : ∀ z : Fin (n+1) → ℤ, (∀ i, |(A.mulVec (fun j ↦ (z j : ℚ))) i| < 1) → z = 0) :
    ∃ l : ℕ, 0 < l ∧ ∃ a : Fin (n+1) → ℤ,
      (∀ z : Fin (n+1) → ℤ, (∀ i, |z i| < (2 : ℤ) ^ l) → (∑ i, a i * z i) = 0 → z = 0) ∧
      (∀ i, |(a i : ℝ)| < C * (2 : ℝ) ^ (l * n)) := by
  classical
  let U : Matrix (Fin (n+1)) (Fin n) ℚ := fun i j ↦ A i j.succ - A i 0
  obtain ⟨D, hD, W, hW⟩ := clear_rat U
  have hn (i : Fin (n+1)) : ((normal W i : ℤ) : ℚ) = (D : ℚ) ^ n * (A.det / s) := by
    rw [show ((normal W i : ℤ) : ℚ) = normal (W.map (Int.castRingHom ℚ)) i from normal_map (Int.castRingHom ℚ) W i,
      hW, normal_smul]
    congr 1
    simpa [normal, U, Finset.sum_pi_single'] using diff_frame_det A hs.ne' hcol (Pi.single i 1)
  have hdq : (0 : ℚ) < D := by exact_mod_cast hD
  have hdr : (0 : ℝ) < D := by exact_mod_cast hD
  apply int_pencil_weights W hdr
  · intro hz
    have hpp : (0 : ℚ) < ((normal W 0 : ℤ) : ℚ) := by rw [hn]; positivity
    simp [hz] at hpp
  · intro x hx
    obtain ⟨i, hi⟩ := diff_separates A hcube x hx
    let xq : Fin n → ℚ := fun j ↦ (x j : ℚ)
    change 1 ≤ |(U.mulVec xq) i| at hi
    have eq : ((W.mulVec x i : ℤ) : ℚ) = (D : ℚ) * (U.mulVec xq) i := by
      have hh := (Int.castRingHom ℚ).map_mulVec W x i
      change ((W.mulVec x i : ℤ) : ℚ) = ((W.map (Int.castRingHom ℚ)).mulVec xq) i at hh
      rw [hW, Matrix.smul_mulVec] at hh
      exact hh
    have hq : (D : ℚ) ≤ |((W.mulVec x i : ℤ) : ℚ)| := by
      rw [eq, abs_mul, abs_of_pos hdq]
      simpa using mul_le_mul_of_nonneg_left hi hdq.le
    have hReal : (D : ℝ) ≤ |((W.mulVec x i : ℤ) : ℝ)| := by exact_mod_cast hq
    refine hReal.trans ?_
    change ‖((Int.castRingHom ℝ) (W.mulVec x i))‖ ≤ _
    rw [(Int.castRingHom ℝ).map_mulVec]
    apply norm_le_pi_norm
  · intro i
    have he : ((normal W i : ℤ) : ℝ) = (D : ℝ) ^ n * ((A.det : ℝ) / (s : ℝ)) := by exact_mod_cast hn i
    have hp : (0 : ℝ) < (A.det : ℝ) / (s : ℝ) := by exact_mod_cast div_pos hdet hs
    rw [he, abs_of_pos (mul_pos (pow_pos hdr _) hp), mul_comm, mul_div_cancel_right₀ _ (pow_pos hdr n).ne']
    exact hratio

/-- A Digits-ready witness with both the tail dimension and the digit length positive.
Asking `exists_matrix` for ratio less than one rules out the one-dimensional base case. -/
theorem exists_weights (C : ℝ) (hC : 0 < C) :
    ∃ n : ℕ, 0 < n ∧ ∃ l : ℕ, 0 < l ∧ ∃ a : Fin (n+1) → ℤ,
      (∀ z : Fin (n+1) → ℤ, (∀ i, |z i| < (2 : ℤ) ^ l) → (∑ i, a i * z i) = 0 → z = 0) ∧
      (∀ i, |(a i : ℝ)| < C * (2 : ℝ) ^ (l * n)) := by
  obtain ⟨n, A, s, ⟨hs, hd, hr⟩, hcol, hcube⟩ := Pivot.exists_matrix (min C 1) (lt_min hC zero_lt_one)
  have hn : 0 < n := by
    by_contra! h
    have he : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    let : Subsingleton (Fin (0+1)) := ⟨fun i j ↦ Fin.ext (by omega)⟩
    have hval : A.det = s := (Matrix.det_eq_elem_of_subsingleton A 0).trans (by simpa using hcol 0)
    rw [hval, div_self (by exact_mod_cast hs.ne' : (s : ℝ) ≠ 0)] at hr
    exact (not_lt_of_ge (min_le_right C 1)) hr
  exact ⟨n, hn, weights_of_matrix A hs hd (hr.trans_le (min_le_left C 1)) hcol hcube⟩

end Pivot.AnalysisBridge
