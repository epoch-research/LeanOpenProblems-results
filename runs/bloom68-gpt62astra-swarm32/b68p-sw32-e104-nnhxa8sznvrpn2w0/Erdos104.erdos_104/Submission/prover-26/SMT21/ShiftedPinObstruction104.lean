import Submission.SMT21.WeakSMT104
import Submission.SMT21.HeightExtension104

/-!
# Shifted-pair obstructions on a line or a circle

Outside the fixed divisor supports of the differences `U i - V i`, a simple
hit at `U i` gives odd order to `(f - U i) * (f - V i)`. Thus a square-pair
condition is incompatible with the simple-hit estimate at high height.
Splitting the two shifted factors in a finite extension applies this obstruction
to the square-lens tests on a nonhorizontal line or a circle of parameter `ρ ≠ 0, 1`.
-/

open TauCeti Finset

namespace Erdos104.Wronskian

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (H : IsFunctionField K F)

/-- The pin-count threshold from `strong_simple_subsample` at degree `20`. -/
def shiftThreshold : ℕ := 20 + 21 * 21^2

private theorem not_simple_of_square_pair (P : Place K F) {f u v : F}
    (huv : u ≠ v) (hsep : P.ord (u - v) = 0) (hsq : IsSquare ((f - u) * (f - v))) :
    P.ord (f - u) ≠ 1 := by
  intro h₁
  have hu : f - u ≠ 0 := fun h => by simp [h] at h₁
  have hv : f - v ≠ 0 := by
    intro h
    have he : f - u = -(u - v) := by linear_combination h
    rw [he, P.ord_neg, hsep] at h₁
    contradiction
  have h₀ := P.ord_add_eq_min_of_ord_ne hu (sub_ne_zero.mpr huv) (by omega)
  rw [sub_add_sub_cancel, h₁, hsep] at h₀
  obtain ⟨t, ht⟩ := hsq.exists_sq
  have h := congrArg P.ord ht
  rw [P.ord_mul hu hv, h₁, h₀, P.ord_pow] at h
  omega

/-- A high function cannot make all shifted pairs squares. Only the first
family must be injective; the two targets of each individual pair must differ. -/
theorem shifted_pair_bound [CharZero K] [IsAlgClosed K] {q : ℕ}
    (U V : Fin q → F) (hU : Function.Injective U) (hUV : ∀ i, U i ≠ V i)
    (hq : shiftThreshold ≤ q) :
    ∃ C : ℤ, ∀ f : F, (∀ i, IsSquare ((f - U i) * (f - V i))) → height0 H f ≤ C := by
  classical
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨T, hcard, hT⟩ := strong_simple_subsample H U hU (d := 20) (by decide) hq
  let S := allOrderSupport H (fun i => U i - V i)
  obtain ⟨C, hC⟩ := hT S
  refine ⟨C, ?_⟩
  intro f hsq
  by_contra! hf
  have empty_hits (i) : simpleHits H (f - U i) S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨hout, h₁⟩ := (mem_simpleHits H _ _ _).mp hP
    exact not_simple_of_square_pair P (hUV i) (ord_eq_zero_outside H hout i) (hsq i) h₁
  have h := hC f hf
  simp only [empty_hits, card_empty, Nat.cast_zero, sum_const_zero, zero_add] at h
  have hsize : (441 : ℤ) ≤ T.card := by exact_mod_cast hcard
  have hcoef : (1 : ℤ) ≤ (T.card : ℤ) - (12 * 20 + 7) := by omega
  exact hf.not_ge ((le_mul_of_one_le_left (height0_nonneg H f) hcoef).trans h)

/-- Descend a pair bound from a fixed finite extension. At `x = a i` the
square factor we would like to cancel may vanish; these heights are fixed. -/
private theorem lifted_pair_bound [CharZero K] [IsAlgClosed K]
    {L : Type*} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [FiniteDimensional F L] {q : ℕ} (a : Fin q → F) (U V : Fin q → L)
    (hU : Function.Injective U) (hUV : ∀ i, U i ≠ V i) (hq : shiftThreshold ≤ q) :
    ∃ C : ℤ, ∀ x : F, (∀ i, x ≠ a i → IsSquare
      ((algebraMap F L x - U i) * (algebraMap F L x - V i))) → height0 H x ≤ C := by
  classical
  obtain ⟨C, hC⟩ := shifted_pair_bound (H.finite_extension (E := L)) U V hU hUV hq
  refine ⟨max (∑ i, height0 H (a i)) C, ?_⟩
  intro x hsq
  by_cases hpin : ∃ i, x = a i
  · obtain ⟨i, rfl⟩ := hpin
    exact (single_le_sum (f := fun j => height0 H (a j)) (fun j _ => height0_nonneg H _)
      (mem_univ i)).trans (le_max_left ..)
  · have h := hC _ (fun i => hsq i (fun hi => hpin ⟨i, hi⟩))
    exact ((height0_le_height0_algebraMap H (L := L) x).trans h).trans (le_max_right ..)

private theorem sqrtFieldRoot_ne_zero {r : F} (hr : r ≠ 0) : sqrtFieldRoot r ≠ 0 :=
  (pow_ne_zero_iff two_ne_zero).1 ((sqrtFieldRoot_sq r).trans_ne ((map_ne_zero _).2 hr))

private theorem isSquare_of_sq_mul {E : Type*} [Field E] {t z : E} (ht : t ≠ 0)
    (h : IsSquare (t^2 * z)) : IsSquare z := by
  simpa only [mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)] using h.div (IsSquare.sq t)

private theorem line_pair_square {E : Type*} [Field E] {x y a b m s : E}
    (hm : m ≠ 0) (hs : s^2 * m = 4) (hdiff : y - b = m * (x - a)) (hxa : x ≠ a)
    (hsq : IsSquare ((x-a)*(y-b) * ((x-a)*(y-b)-4))) :
    IsSquare ((x - (a+s)) * (x - (a-s))) := by
  have he : (x-a)*(y-b) * ((x-a)*(y-b)-4) =
      (m*(x-a))^2 * ((x - (a+s)) * (x - (a-s))) := by rw [hdiff, ← hs]; ring
  apply isSquare_of_sq_mul (mul_ne_zero hm (sub_ne_zero.mpr hxa))
  rwa [← he]

/-- For fixed pins on a line of nonzero slope, the square-lens conditions
bound the height of the first coordinate of every test point on that line. -/
theorem line_height_bounded [CharZero K] [IsAlgClosed K] {q : ℕ}
    (a b : Fin q → F) (ha : Function.Injective a) (hq : shiftThreshold ≤ q)
    (m c : F) (hm : m ≠ 0) (hb : ∀ i, b i = m * a i + c) :
    ∃ C : ℤ, ∀ x y : F, y = m*x+c →
      (∀ i, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) → height0 H x ≤ C := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let L := sqrtField (4 / m)
  let e := algebraMap F L
  let s : L := sqrtFieldRoot (4 / m)
  have hm' : e m ≠ 0 := (map_ne_zero e).2 hm
  have hs₀ : s ≠ 0 := sqrtFieldRoot_ne_zero (div_ne_zero (by norm_num) hm)
  have hs : s^2 * e m = 4 := by
    dsimp only [s]
    rw [sqrtFieldRoot_sq, map_div₀, map_ofNat, div_mul_cancel₀ _ hm']
  let U (i : Fin q) := e (a i) + s
  let V (i : Fin q) := e (a i) - s
  have hU : Function.Injective U := fun _ _ h => ha (e.injective (add_right_cancel h))
  have hUV (i) : U i ≠ V i := by
    intro he
    change e (a i) + s = e (a i) - s at he
    exact (mul_ne_zero (by norm_num : (2 : L) ≠ 0) hs₀) (by linear_combination he)
  obtain ⟨C, hC⟩ := lifted_pair_bound H a U V hU hUV hq
  refine ⟨C, ?_⟩
  intro x y hxy hsq
  apply hC x
  intro i hxa
  apply line_pair_square (y := e y) (b := e (b i)) hm' hs
  · have hd : y - b i = m * (x - a i) := by rw [hxy, hb i]; ring
    simpa only [map_sub, map_mul] using congrArg e hd
  · exact e.injective.ne hxa
  · simpa only [map_mul, map_sub, map_ofNat] using (hsq i).map e

/-- Clearing `den = (x-o)*(a-o)` in each chord factor avoids divisions in
`D` and `D-4`. Their product then differs from the desired pair by squares. -/
private theorem circle_pair_square {E : Type*} [Field E] {x y a b o o' R u v : E}
    (hR : R ≠ 0) (hprod : u*v = 1) (hsum : R*(u+v) = 2*R-4)
    (hab : (a-o)*(b-o') = R) (hxy : (x-o)*(y-o') = R) (hxa : x ≠ a)
    (hsq : IsSquare ((x-a)*(y-b) * ((x-a)*(y-b)-4))) :
    IsSquare ((x - (o + u*(a-o))) * (x - (o + v*(a-o)))) := by
  let D := (x-a)*(y-b)
  let den := (x-o)*(a-o)
  let p := (x - (o + u*(a-o))) * (x - (o + v*(a-o)))
  have hd : D * den = -R * (x-a)^2 := by
    dsimp only [D, den]
    linear_combination (x-a)*(a-o)*hxy - (x-a)*(x-o)*hab
  have hp : R * p = R * (x-a)^2 + 4*den := by
    dsimp only [p, den]
    linear_combination (R*(a-o)^2)*hprod - ((x-o)*(a-o))*hsum
  have hd₄ : (D-4) * den = -R * p := by linear_combination hd + hp
  have he : D*(D-4)*den^2 = (R*(x-a))^2 * p := by
    calc D*(D-4)*den^2 = (D*den)*((D-4)*den) := by ring
      _ = _ := by rw [hd, hd₄]; ring
  apply isSquare_of_sq_mul (mul_ne_zero hR (sub_ne_zero.mpr hxa))
  rw [← he]
  exact hsq.mul (IsSquare.sq den)

/-- On a fixed circle of parameter neither zero nor one, the square-lens
conditions at the fixed pins bound the first-coordinate height. -/
theorem nonunit_circle_height_bounded [CharZero K] [IsAlgClosed K] {q : ℕ}
    (a b : Fin q → F) (ha : Function.Injective a) (hq : shiftThreshold ≤ q)
    (o o' ρ : F) (hρ : ρ ≠ 0) (hρ₁ : ρ ≠ 1) (hb : ∀ i, (a i-o)*(b i-o') = ρ) :
    ∃ C : ℤ, ∀ x y : F, (x-o)*(y-o') = ρ →
      (∀ i, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) → height0 H x ≤ C := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let L := sqrtField (1 - ρ)
  let e := algebraMap F L
  let R := e ρ
  let s : L := sqrtFieldRoot (1 - ρ)
  have hR : R ≠ 0 := (map_ne_zero e).2 hρ
  have hs₀ : s ≠ 0 := sqrtFieldRoot_ne_zero (sub_ne_zero.mpr hρ₁.symm)
  have hs : s^2 = 1 - R := by simpa only [map_sub, map_one] using sqrtFieldRoot_sq (1 - ρ)
  let u := (R - 2 + 2*s) / R
  let v := (R - 2 - 2*s) / R
  have hprod : u*v = 1 := by
    dsimp only [u, v]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hR hR)]
    linear_combination -4 * hs
  have hsum : R*(u+v) = 2*R-4 := by
    dsimp only [u, v]
    field_simp [hR]
    ring
  have huv : u ≠ v := by
    intro he
    have he' : R-2+2*s = R-2-2*s := (div_left_inj' hR).mp he
    exact (mul_ne_zero (by norm_num : (4 : L) ≠ 0) hs₀) (by linear_combination he')
  let U (i : Fin q) := e o + u*(e (a i) - e o)
  let V (i : Fin q) := e o + v*(e (a i) - e o)
  have hU : Function.Injective U := by
    intro i j he
    exact ha (e.injective (sub_left_inj.mp (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hprod)
      (add_left_cancel he))))
  have hUV (i) : U i ≠ V i := by
    have hai : e (a i) - e o ≠ 0 := by
      rw [← map_sub]
      exact (map_ne_zero e).2 (left_ne_zero_of_mul ((hb i).trans_ne hρ))
    intro he
    exact huv (mul_right_cancel₀ hai (add_left_cancel he))
  obtain ⟨C, hC⟩ := lifted_pair_bound H a U V hU hUV hq
  refine ⟨C, ?_⟩
  intro x y hxy hsq
  apply hC x
  intro i hxa
  apply circle_pair_square (y := e y) (b := e (b i)) (o' := e o') hR hprod hsum
  · simpa only [map_mul, map_sub] using congrArg e (hb i)
  · simpa only [map_mul, map_sub] using congrArg e hxy
  · exact e.injective.ne hxa
  · simpa only [map_mul, map_sub, map_ofNat] using (hsq i).map e

end Erdos104.Wronskian
