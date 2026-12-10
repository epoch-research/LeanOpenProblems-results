import Mathlib

/-! Two exact arithmetic kernels for the norm guide: interpolation of floor quotients
on equal grid cells, and strict-convexity exclusion of a repeated squared norm. -/

namespace Erdos138.Bootstrap

open Finset

/-- Weights `a,b` are positive integer distances between slot indices. A common mesh
cell of width `1/K` forces exact interpolation of integer floors. -/
theorem floor_interpolates {a b K : ℤ} (ha : 0<a) (hb : 0<b) (hK : a+b≤K)
    (x y z : ℝ) (hlin : (a:ℝ)*x+(b:ℝ)*z=(a+b:ℝ)*y)
    (hxy : ⌊(K:ℝ)*Int.fract x⌋=⌊(K:ℝ)*Int.fract y⌋)
    (hzy : ⌊(K:ℝ)*Int.fract z⌋=⌊(K:ℝ)*Int.fract y⌋) :
    a*⌊x⌋+b*⌊z⌋=(a+b)*⌊y⌋ := by
  let D : ℤ := a*⌊x⌋+b*⌊z⌋-(a+b)*⌊y⌋
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hK' : (a:ℝ)+b≤K := by exact_mod_cast hK
  have hK0 : (0:ℝ)≤K := by linarith
  have hid : (K:ℝ)*D = ((a:ℝ)+b)*(K*Int.fract y) - a*(K*Int.fract x)-b*(K*Int.fract z) := by
    dsimp only [D]; push_cast; simp only [Int.fract]; linear_combination (K:ℝ)*hlin
  have hx := Int.floor_le ((K:ℝ)*Int.fract x)
  have hy := Int.floor_le ((K:ℝ)*Int.fract y)
  have hz := Int.floor_le ((K:ℝ)*Int.fract z)
  have hx' := Int.lt_floor_add_one ((K:ℝ)*Int.fract x)
  have hy' := Int.lt_floor_add_one ((K:ℝ)*Int.fract y)
  have hz' := Int.lt_floor_add_one ((K:ℝ)*Int.fract z)
  rw [hxy] at hx hx'; rw [hzy] at hz hz'
  have hi : (K:ℝ)*D < (a:ℝ)+b := by
    linarith only [hid,mul_le_mul_of_nonneg_left hx ha'.le,mul_le_mul_of_nonneg_left hz hb'.le,
      mul_lt_mul_of_pos_left hy' (add_pos ha' hb')]
  have lo : -((a:ℝ)+b) < (K:ℝ)*D := by
    linarith only [hid,mul_lt_mul_of_pos_left hx' ha',mul_lt_mul_of_pos_left hz' hb',
      mul_le_mul_of_nonneg_left hy (add_pos ha' hb').le]
  have hu : D<1 := by
    by_contra! HH; have HH' : (1:ℝ)≤D := by exact_mod_cast HH
    linarith [mul_le_mul_of_nonneg_left HH' hK0]
  have hl : -1<D := by
    by_contra! HH; have HH' : (D:ℝ)≤-1 := by exact_mod_cast HH
    linarith [mul_le_mul_of_nonneg_left HH' hK0]
  change a*⌊x⌋+b*⌊z⌋=(a+b)*⌊y⌋; dsimp [D] at hu hl; omega

/-- Weighted affine interpolation in every integer coordinate is incompatible
with three equal squared norms unless the endpoint digit vectors coincide. -/
theorem norm_rigidity {a b : ℤ} (ha : 0<a) (hb : 0<b) {ι : Type*} (s : Finset ι) (X Y Z : ι → ℤ)
    (hlin : ∀ i∈s, a*X i+b*Z i=(a+b)*Y i)
    (hXY : ∑ i∈s, X i ^2 = ∑ i∈s, Y i ^2) (hZY : ∑ i∈s, Z i ^2 = ∑ i∈s, Y i ^2) :
    ∀ i∈s, X i=Z i := by
  have hid (i) (hi:i∈s) : (a*b)*(X i-Z i)^2 = (a+b)*a*(X i)^2 + (a+b)*b*(Z i)^2 - (a+b)^2*(Y i)^2 := by
    have h := congrArg (fun w : ℤ ↦ w^2) (hlin i hi)
    linear_combination -h
  have hs := sum_congr (s₁:=s) rfl hid
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,hXY,hZY] at hs
  have hzero : a*b*(∑ i∈s, (X i-Z i)^2)=0 := by linear_combination hs
  intro i hi
  by_contra! hdiff
  have hpos : 0 < ∑ j∈s, (X j-Z j)^2 :=
    sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i,hi,sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff)⟩
  exact (mul_pos (mul_pos ha hb) hpos).ne' hzero

private theorem telescope (R : ℤ) (F : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ range m, R^i*(F i-R*F (i+1)) = F 0 - R^m*F m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,pow_succ]; ring

noncomputable def quotient (T R : ℕ) (i : ℕ) : ℤ := ⌊(T:ℝ)/(R:ℝ)^i⌋
noncomputable def dig (T R : ℕ) (i : ℕ) : ℤ := quotient T R i - (R:ℤ)*quotient T R (i+1)
noncomputable def digitNorm (T R m : ℕ) : ℤ := ∑ i∈range m, dig T R i ^2
noncomputable def mesh (K T R : ℕ) (i : ℕ) : ℤ := ⌊(K:ℝ)*Int.fract ((T:ℝ)/(R:ℝ)^i)⌋

private theorem qtop {T R m : ℕ} (hR:0<R) (hT:T<R^m) : quotient T R m=0 := by
  apply Int.floor_eq_zero_iff.mpr
  have h : (0:ℝ)<R := by exact_mod_cast hR
  refine ⟨by positivity, (div_lt_one (pow_pos h m)).mpr ?_⟩; exact_mod_cast hT

/-- Full two-hit exclusion at three arbitrary integer-interpolated site addresses,
with actual canonical quotient digit norms and only the internal phases recorded. -/
theorem not_three_equal {K R m X Y Z a b : ℕ} (hR:0<R) (ha:0<a) (hb:0<b) (hw:a+b≤K)
    (hX:X<R^m) (hY:Y<R^m) (hZ:Z<R^m) (hne:X≠Z) (haff:a*X+b*Z=(a+b)*Y)
    (hxy : ∀ i : ℕ, 0 < i → i < m → mesh K X R i=mesh K Y R i)
    (hzy : ∀ i : ℕ, 0 < i → i < m → mesh K Z R i=mesh K Y R i) :
    ¬ (digitNorm X R m = digitNorm Y R m ∧ digitNorm Z R m = digitNorm Y R m) := by
  rintro ⟨hNX,hNZ⟩
  have ha' : (0:ℤ)<a := by exact_mod_cast ha
  have hb' : (0:ℤ)<b := by exact_mod_cast hb
  have hw' : (a:ℤ)+b≤K := by exact_mod_cast hw
  have hi := (by exact_mod_cast haff : (a:ℤ)*X+b*Z=(a+b:ℤ)*Y)
  have hi' := (by exact_mod_cast haff : (a:ℝ)*X+b*Z=(a+b:ℝ)*Y)
  have hq (i : ℕ) (him : i ≤ m) : (a:ℤ)*quotient X R i+b*quotient Z R i=(a+b:ℤ)*quotient Y R i := by
    by_cases h0:i=0
    · simpa [h0,quotient] using hi
    by_cases h1:i=m
    · simp [h1,qtop hR hX,qtop hR hY,qtop hR hZ]
    apply floor_interpolates ha' hb' hw' _ _ _
    · push_cast; linear_combination hi' / (R:ℝ)^i
    · simpa [mesh] using hxy i (by omega) (by omega)
    · simpa [mesh] using hzy i (by omega) (by omega)
  have hd (i : ℕ) (hi0:i∈range m) : (a:ℤ)*dig X R i+b*dig Z R i=(a+b:ℤ)*dig Y R i := by
    have hi1:= mem_range.mp hi0; dsimp [dig]
    linear_combination hq i (by omega) - (R:ℤ) * hq (i+1) (by omega)
  have hD := norm_rigidity ha' hb' (range m) _ _ _ hd hNX hNZ
  have hs : (∑ i∈range m, (R:ℤ)^i*dig X R i) = ∑ i∈range m, (R:ℤ)^i*dig Z R i :=
    sum_congr rfl fun i hi ↦ by rw [hD _ hi]
  dsimp [dig] at hs
  rw [telescope,telescope,qtop hR hX,qtop hR hZ] at hs
  apply hne; exact_mod_cast (by simpa [quotient] using hs : (X:ℤ)=Z)

end Erdos138.Bootstrap
