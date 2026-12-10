import Submission.E773.IntegratedAliasTail

/-! # Transposing the two shift indices in the cube trace

Pair the factors at frequencies `x` and `x+w`. The coefficient of the resulting
polynomial at frequency `t` is the Fourier transform of a four-vertex face whose
two edge lengths are `g` and `t`. Bilinear Parseval then gives the trace symmetry.
`corr_eq_cube_sum` also records the fully expanded eight-vertex constant term,
including both signs and all powers of `N`. All sums are finite and the
normalization also works at `N = 0`.
-/

namespace E773.CubeTrace10
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Four-point Haar correlation of the derivative Fourier transform. -/
def corr (N : ℕ) (z : RF) (g : ℤ) (b w : T) : ℂ :=
  ∫ x : T, W N z g x * conj (W N z g (x+b)) * conj (W N z g (x+w)) * W N z g (x+b+w)

private theorem integral_poly_pair (S : Finset ℤ) (F G : CF) :
    (∫ x : T, (∑ n ∈ S, F n * e (n • x)) * conj (∑ n ∈ S, G n * e (n • x))) =
      ∑ n ∈ S, conj (G n) * F n := by
  let P (f : CF) : C(T, ℂ) := ∑ n ∈ S, f n • fourier n
  have hP (f : CF) (x : T) : P f x = ∑ n ∈ S, f n * e (n • x) := by
    simp only [P, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]; rfl
  have h := (orthonormal_fourier (T := 1)).inner_sum G F S
  have h' : inner ℂ (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (P G))
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (P F)) = ∑ n ∈ S, conj (G n) * F n := by
    simpa only [P, map_sum, map_smul, fourierLp] using h
  rw [ContinuousMap.inner_toLp, ← volume_eq_haar_T] at h'
  simpa only [hP] using h'

/-- For a box-supported summand the change of variables `m = n+t` has exactly the
finite difference range needed here; the extra terms vanish. -/
private theorem sum_translate_box (N : ℕ) {n : ℤ} (hn : n ∈ box N) (F : CF)
    (hF : ∀ m, m ∉ box N → F m = 0) :
    ∑ m ∈ box N, F m = ∑ t ∈ box (2*N), F (n+t) := by
  calc
    _ = ∑ m ∈ (box (2*N)).image (n + ·), F m := by
      apply Finset.sum_subset _ (fun m _ hm => hF m hm)
      intro m hm
      refine Finset.mem_image.mpr ⟨m-n, ?_, by omega⟩
      simp only [box, Finset.mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at hn hm ⊢
      omega
    _ = _ := Finset.sum_image (add_right_injective n).injOn

private def coeff (N : ℕ) (z : RF) (g n : ℤ) : ℂ := ((z (n+g) * z n / N : ℝ) : ℂ)

private theorem conj_coeff (N : ℕ) (z : RF) (g n : ℤ) : conj (coeff N z g n) = coeff N z g n :=
  Complex.conj_ofReal _

private theorem coeff_zero (N : ℕ) (z : RF) (hs : supp (box N) z) (g m : ℤ) (hm : m ∉ box N) :
    coeff N z g m = 0 := by simp [coeff, hs m hm]

private theorem W_eq_sum (N : ℕ) (z : RF) (g : ℤ) (x : T) :
    W N z g x = ∑ n ∈ box N, coeff N z g n * e ((-n) • x) := by
  simp only [W, Finset.sum_div, coeff, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_eq_mul_div]

private theorem conj_W_eq_sum (N : ℕ) (z : RF) (g : ℤ) (x : T) :
    conj (W N z g x) = ∑ n ∈ box N, coeff N z g n * e (n • x) := by
  simp only [W_eq_sum, map_sum, map_mul, conj_coeff, ← TorsionKernel.e_neg, neg_zsmul, neg_neg]

/-- The two derivatives on a face contribute one normalized real coefficient each. -/
private def face (N : ℕ) (z : RF) (g t : ℤ) (w : T) : ℂ :=
  ∑ n ∈ box N, coeff N z g n * coeff N z g (n+t) * e (n • w)

private theorem face_swap (N : ℕ) (z : RF) (g t : ℤ) (w : T) :
    face N z g t w = face N z t g w := by
  unfold face
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [coeff, Complex.ofReal_mul, div_eq_mul_inv,
    add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]

private theorem pair_character (n t : ℤ) (x w : T) :
    e ((-n) • x) * e ((n+t) • (x+w)) = e (n • w) * e (t • (x+w)) := by
  simp only [← TorsionKernel.e_add]
  congr 1
  simp only [add_zsmul, zsmul_add, neg_zsmul]
  abel

/-- Pairing the two factors separated by `w` is a polynomial in `x+w`. -/
private theorem pair_poly (N : ℕ) (z : RF) (hs : supp (box N) z) (g : ℤ) (x w : T) :
    W N z g x * conj (W N z g (x+w)) =
      ∑ t ∈ box (2*N), face N z g t w * e (t • (x+w)) := by
  let a := coeff N z g
  calc
    _ = ∑ n ∈ box N, ∑ m ∈ box N,
        (a n * e ((-n) • x)) * (a m * e (m • (x+w))) := by
      rw [conj_W_eq_sum, W_eq_sum, Finset.sum_mul]
      simp only [a, Finset.mul_sum]
    _ = ∑ n ∈ box N, ∑ t ∈ box (2*N),
        (a n * a (n+t) * e (n • w)) * e (t • (x+w)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [sum_translate_box N hn (fun m => (a n * e ((-n) • x)) * (a m * e (m • (x+w)))) ?_]
      · refine Finset.sum_congr rfl fun t _ => ?_
        calc
          _ = (a n * a (n+t)) * (e ((-n) • x) * e ((n+t) • (x+w))) := by ac_rfl
          _ = _ := by rw [pair_character]; ac_rfl
      · intro m hm
        simp [a, coeff_zero N z hs g m hm]
    _ = ∑ t ∈ box (2*N), ∑ n ∈ box N,
        (a n * a (n+t) * e (n • w)) * e (t • (x+w)) := Finset.sum_comm
    _ = _ := by simp only [a, face, Finset.sum_mul]

private theorem integral_poly_shift (S : Finset ℤ) (F : CF) (b : T) :
    (∫ x : T, (∑ t ∈ S, F t * e (t • x)) * conj (∑ t ∈ S, F t * e (t • (x+b)))) =
      ∑ t ∈ S, e ((-t) • b) * (conj (F t) * F t) := by
  let G : CF := fun t => F t * e (t • b)
  have hG (x : T) : (∑ t ∈ S, F t * e (t • (x+b))) = ∑ t ∈ S, G t * e (t • x) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [G, zsmul_add, TorsionKernel.e_add]
    ac_rfl
  simp_rw [hG]
  rw [integral_poly_pair]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [G, map_mul, ← TorsionKernel.e_neg, ← neg_zsmul]
  ac_rfl

private theorem corr_diag (N : ℕ) (z : RF) (hs : supp (box N) z) (g : ℤ) (b w : T) :
    corr N z g b w = ∑ t ∈ box (2*N),
      e ((-t) • b) * (conj (face N z g t w) * face N z g t w) := by
  let P : T → ℂ := fun x => ∑ t ∈ box (2*N), face N z g t w * e (t • x)
  have hp (x : T) : W N z g x * conj (W N z g (x+w)) = P (x+w) := pair_poly N z hs g x w
  calc
    _ = ∫ x : T, P (x+w) * conj (P ((x+w)+b)) := by
      apply integral_congr_ae <| ae_of_all _ fun x => ?_
      rw [← hp x, add_right_comm x w b, ← hp (x+b)]
      simp only [map_mul, Complex.conj_conj]
      ac_rfl
    _ = ∫ x : T, P x * conj (P (x+b)) :=
      integral_add_right_eq_self (fun x => P x * conj (P (x+b))) w
    _ = _ := integral_poly_shift _ _ _

/-- The unnormalized real product at all eight vertices of the integer cube with
base point `n` and edge lengths `g`, `h`, `t`. -/
def cube (z : RF) (n g h t : ℤ) : ℝ :=
  z n * z (n+g) * z (n+h) * z (n+h+g) * z (n+t) * z (n+t+g) *
    z (n+h+t) * z (n+h+t+g)

/-- The unnormalized cube is invariant under transposing its `g` and `t` edges. -/
theorem cube_swap (z : RF) (n g h t : ℤ) : cube z n g h t = cube z n t h g := by
  unfold cube
  ac_rfl

private theorem coeff_cube (N : ℕ) (z : RF) (g h t n : ℤ) :
    (coeff N z g n * coeff N z g (n+t)) * (coeff N z g (n+h) * coeff N z g (n+h+t)) =
      (cube z n g h t : ℂ) / (N : ℂ)^4 := by
  simp only [coeff, cube, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul]
  simp only [div_eq_mul_inv, pow_succ, pow_zero, one_mul, mul_inv_rev]
  ac_rfl

private theorem face_power (N : ℕ) (z : RF) (hs : supp (box N) z) (g t : ℤ) (w : T) :
    conj (face N z g t w) * face N z g t w = ∑ n ∈ box N, ∑ h ∈ box (2*N),
      (cube z n g h t : ℂ) / (N : ℂ)^4 * e ((-h) • w) := by
  let a (n : ℤ) := coeff N z g n * coeff N z g (n+t)
  have ha (n : ℤ) : conj (a n) = a n := by simp only [a, map_mul, conj_coeff]
  change (conj (∑ n ∈ box N, a n * e (n • w))) * (∑ n ∈ box N, a n * e (n • w)) = _
  rw [map_sum, Finset.mul_sum]
  simp only [Finset.sum_mul, map_mul, ha, ← TorsionKernel.e_neg, ← neg_zsmul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [sum_translate_box N hn (fun m => (a m * e ((-m) • w)) * (a n * e (n • w))) ?_]
  · refine Finset.sum_congr rfl fun h _ => ?_
    calc
      _ = (a n * a (n+h)) * (e ((-(n+h)) • w) * e (n • w)) := by ac_rfl
      _ = _ := by
        rw [← TorsionKernel.e_add, ← add_zsmul, show -(n+h)+n = -h by omega]
        rw [show a n * a (n+h) = (cube z n g h t : ℂ) / (N : ℂ)^4 from coeff_cube N z g h t n]
  · intro m hm
    simp only [a, coeff_zero N z hs g m hm, zero_mul]

/-- Explicit constant term: the conjugated factors use indices `n+h` and `n+t`,
and the fourth factor uses `n+h+t`. The two frequencies are `-t` and `-h`. -/
theorem corr_eq_cube_sum (N : ℕ) (z : RF) (hs : supp (box N) z) (g : ℤ) (b w : T) :
    corr N z g b w = (∑ t ∈ box (2*N), ∑ n ∈ box N, ∑ h ∈ box (2*N),
      (cube z n g h t : ℂ) * e ((-t) • b + (-h) • w)) / (N : ℂ)^4 := by
  rw [corr_diag N z hs]
  simp_rw [face_power N z hs]
  simp only [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun h _ => ?_
  rw [TorsionKernel.e_add]
  ring

/-- Fourier transformation in the derivative index interchanges it with the frequency
shift inside the four-point Haar correlation. -/
theorem trace_transpose (N : ℕ) (z : RF) (hs : supp (box N) z) (b w : T) :
    (∑ h ∈ box (2*N), e ((-h) • b) * corr N z h 0 w) =
      ∑ g ∈ box (2*N), corr N z g b w := by
  simp_rw [corr_diag N z hs]
  simp only [smul_zero, TorsionKernel.e_zero, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun g _ => ?_
  rw [face_swap N z g t w]

end
end E773.CubeTrace10
