import Submission.E773.TriangleFilter15
import Submission.E773.TernaryLattice
import Submission.E773.Fiber15

/-! # The primitive signed chart of a physical axis

The finite register chart uses *positive* factors; the physical equation, gaps
and Fourier frequencies are *signed*.  Only the third sign changes when the
primes are interchanged. All three derivative waves retain the same parity tag.
-/

noncomputable section
namespace E773.Chart7
open Finset TrianglePeaks15

abbrev a (m n : ℕ) : ℕ := m*n
abbrev b (m n : ℕ) : ℕ := (m^2+n^2)/2
abbrev c (m n : ℕ) : ℕ := ((m:ℤ)^2-(n:ℤ)^2).natAbs/2

def flip (m n : ℕ) : Fin 3 → Bool := ![false, true, decide (0 ≤ (m:ℤ)^2-(n:ℤ)^2)]
abbrev input (f h k : Wave) : Fin 3 → Wave := ![f,h,k]

def shift (m n : ℕ) (d : ℤ) : Fin 3 → ℤ :=
  ![2*(m:ℤ)*n*d, ((m:ℤ)^2+(n:ℤ)^2)*d, ((n:ℤ)^2-(m:ℤ)^2)*d]

/-- Division by two in both non-product frequencies is on `ℤ`, *before* casting. -/
def signed (m n : ℕ) : Fin 3 → ℤ :=
  ![(m:ℤ)*n, -(((m:ℤ)^2+(n:ℤ)^2)/2), -(((m:ℤ)^2-(n:ℤ)^2)/2)]

/-- Arithmetic witnesses are inputs, not free chart parameters: all three
factors, signs, gaps and input waves have already been fixed. -/
def ofAxis (m n : ℕ) (d : ℤ) (f h k : Wave)
    (ha : 0 < a m n) (hb : 0 < b m n) (hc : 0 < c m n)
    (hab : (a m n).Coprime (b m n)) (hac : (a m n).Coprime (c m n))
    (hbc : (b m n).Coprime (c m n)) : Chart :=
  derivativeChart _ _ _ ha hb hc hab hac hbc (flip m n) (input f h k) (shift m n d)

private theorem odd_sq {m : ℕ} (hm : Odd m) : Odd ((m:ℤ)^2) := ((Int.odd_coe_nat _).mpr hm).pow

private theorem signed_abs_half (z : ℤ) (hz : Even z) :
    (if decide (0 ≤ z) then -((z.natAbs / 2 : ℕ) : ℤ) else ((z.natAbs / 2 : ℕ) : ℤ)) = -(z/2) := by
  rw [Int.natCast_div, Int.natCast_natAbs, Nat.cast_ofNat]
  by_cases h : 0 ≤ z
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h), Int.neg_ediv_of_dvd hz.two_dvd]

theorem shift_even {m n : ℕ} (d : ℤ) (hom : Odd m) (hon : Odd n) (i : Fin 3) :
    Even (shift m n d i) := by
  fin_cases i
  · exact ((even_two_mul (m:ℤ)).mul_right n).mul_right d
  · exact ((odd_sq hom).add_odd (odd_sq hon)).mul_right d
  · exact ((odd_sq hon).sub_odd (odd_sq hom)).mul_right d

/-- Any bounded-leg square summand has the `8N` shift bound separately. -/
theorem sq_shift_le {Y n : ℕ} {d : ℤ} (hn : n ≤ Y) (hd : d ∈ intBox (8*gapH Y)) :
    |(n:ℤ)^2*d| ≤ 8*(rootN Y:ℤ) := by
  have hd' : |d| ≤ 8*(gapH Y:ℤ) := by
    simpa only [intBox, mem_Icc, ← abs_le, Nat.cast_mul, Nat.cast_ofNat] using hd
  have hn' : (n:ℤ)^2 ≤ (Y:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hn 2
  calc |(n:ℤ)^2*d| = (n:ℤ)^2 * |d| := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ (Y:ℤ)^2 * (8*(gapH Y:ℤ)) := mul_le_mul hn' hd' (abs_nonneg _) (sq_nonneg _)
    _ = 8*(rootN Y:ℤ) := by simp only [gapH, rootN, Nat.cast_pow]; ring

/-- No primality or ordering is needed for the signed shift window. -/
theorem shift_mem {Y m n : ℕ} {d : ℤ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hd : d ∈ intBox (8*gapH Y)) (i : Fin 3) : shift m n d i ∈ intBox (16*rootN Y) := by
  have hmY := (mem_Icc.mp (mem_filter.mp hm).1).2
  have hnY := (mem_Icc.mp (mem_filter.mp hn).1).2
  have hd' : |d| ≤ 8*(gapH Y:ℤ) := by
    simpa only [intBox, mem_Icc, ← abs_le, Nat.cast_mul, Nat.cast_ofNat] using hd
  have hmn : (m:ℤ) * n ≤ (Y:ℤ)^2 := by exact_mod_cast (by simpa [pow_two] using Nat.mul_le_mul hmY hnY : m*n ≤ Y^2)
  have hm' := sq_shift_le hmY hd
  have hn' := sq_shift_le hnY hd
  simp only [intBox, mem_Icc, ← abs_le, Nat.cast_mul, Nat.cast_ofNat]
  fin_cases i
  · change |2*(m:ℤ)*n*d| ≤ _
    calc |2*(m:ℤ)*n*d| = 2*((m:ℤ)*n) * |d| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(m:ℤ)*n)]; ring
      _ ≤ (2*(Y:ℤ)^2) * (8*(gapH Y:ℤ)) := mul_le_mul (by linarith only [hmn]) hd' (abs_nonneg _) (by positivity)
      _ = _ := by simp only [gapH, rootN, Nat.cast_pow]; ring
  · change |((m:ℤ)^2+(n:ℤ)^2)*d| ≤ _
    rw [add_mul]; linarith only [abs_add_le ((m:ℤ)^2*d) ((n:ℤ)^2*d), hm', hn']
  · change |((n:ℤ)^2-(m:ℤ)^2)*d| ≤ _
    rw [sub_mul]; linarith only [abs_sub ((n:ℤ)^2*d) ((m:ℤ)^2*d), hm', hn']

variable {m n : ℕ} {d : ℤ} {f h k : Wave}
variable (ha : 0 < a m n) (hb : 0 < b m n) (hc : 0 < c m n)
variable (hab : (a m n).Coprime (b m n)) (hac : (a m n).Coprime (c m n))
variable (hbc : (b m n).Coprime (c m n))
local notation "F" => ofAxis m n d f h k ha hb hc hab hac hbc

/-- Each complementary modulus is the product of the other two positive factors. -/
theorem q_eq (i : Fin 3) : (F).q i = ![b m n*c m n,a m n*c m n,a m n*b m n] i := rfl

theorem coeffZ_eq (hom : Odd m) (hon : Odd n) (i : Fin 3) : (F).coeffZ i = signed m n i := by
  fin_cases i
  · exact Nat.cast_mul m n
  · change -(((m^2+n^2)/2 : ℕ) : ℤ) = -(((m:ℤ)^2+(n:ℤ)^2)/2)
    rw [Int.natCast_div, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  · exact signed_abs_half _ ((odd_sq hom).sub_odd (odd_sq hon))

theorem carrier_eq (hom : Odd m) (hon : Odd n) (i : Fin 3) : (F).carrier i = (signed m n i : ℝ) := by
  rw [← (F).coe_coeffZ, coeffZ_eq ha hb hc hab hac hbc hom hon]

/-- The physical orientation of the register step is not dropped in converting
from a `1/q` frequency to the primitive coefficient times `1/P`. -/
theorem signed_mul_q (hom : Odd m) (hon : Odd n) (i : Fin 3) :
    signed m n i * ((F).q i : ℤ) = if (F).flip i then -((F).P:ℤ) else ((F).P:ℤ) := by
  have eqn : ((F).factor i:ℤ)*((F).q i:ℤ) = (F).P := by exact_mod_cast (F).factor_mul_q i
  rw [← coeffZ_eq ha hb hc hab hac hbc hom hon, Chart.coeffZ]
  cases hflip : (F).flip i <;> simp [eqn]

/-- Actual weights, with the untranslated parity test on the *physical* derivative. -/
theorem weight_eq (i : Fin 3) (p : Fin 2) :
    (F).w i p = TernaryLattice.parityPart p (Fiber15.delta (shift m n d i) (input f h k i)) := rfl

/-- For two-wave pairing, put the *entire* parity mask on the untranslated
factor. This form needs no evenness assumption. -/
theorem weight_untranslated (i : Fin 3) (p : Fin 2) (z : ℤ) :
    (F).w i p z = input f h k i (z+shift m n d i) * star (part p (input f h k i) z) := by
  rw [weight_eq]
  by_cases hz : z%2 = (p.val:ℤ) <;> simp [TernaryLattice.parityPart, Fiber15.delta, part, hz]

/-- Equivalently we may take the derivative of the same original parity wave. -/
theorem weight_eq_delta_part (hom : Odd m) (hon : Odd n) (i : Fin 3) (p : Fin 2) :
    (F).w i p = Fiber15.delta (shift m n d i) (part p (input f h k i)) :=
  funext (part_derivative p _ (shift_even d hom hon i))

/-- The true Wigner coefficient on the original parity wave, at the literal
signed gap and signed primitive frequency; `mean` is `1/rootN`, not `1/#box`. -/
theorem W_eq (Y : ℕ) (hom : Odd m) (hon : Odd n) (i : Fin 3) (p : Fin 2) (u : ℝ) :
    (F).W (rootN Y) (rootBox Y) i p u = mean Y (fun z =>
      part p (input f h k i) (z+shift m n d i) * star (part p (input f h k i) z) *
      e (((signed m n i:ℝ)*u) * (z:ℝ))) := by
  rw [← carrier_eq (d:=d) (f:=f) (h:=h) (k:=k) ha hb hc hab hac hbc hom hon]
  exact derivativeChart_W _ _ _ ha hb hc hab hac hbc _ _ _ Y i p u (shift_even d hom hon i)

/-- Exact conversion of the table's signed `x/qᵢ` to the physical carrier
at the common coordinate `x/P` (in particular `x=θ+j`). -/
theorem frequency_eq (hom : Odd m) (hon : Odd n) (i : Fin 3) (x : ℝ) :
    CombLift.frequency ((F).q i) ((F).flip i) x = (signed m n i:ℝ)*(x/(F).P) := by
  rw [← carrier_eq (d:=d) (f:=f) (h:=h) (k:=k) ha hb hc hab hac hbc hom hon]
  simpa only [Chart.carrier, mul_div_assoc] using
    CombLift.frequency_eq_carrier ((F).factor_mul_q i) ((F).flip i) x

/-- The unscaled lattice equation is exactly twice the signed chart equation. -/
theorem twice_plane (hom : Odd m) (hon : Odd n) (x y z : ℤ) :
    2*((F).coeffZ 0*x+(F).coeffZ 1*y+(F).coeffZ 2*z) =
      2*(m:ℤ)*n*x - ((m:ℤ)^2+(n:ℤ)^2)*y - ((m:ℤ)^2-(n:ℤ)^2)*z := by
  simp only [coeffZ_eq ha hb hc hab hac hbc hom hon]
  change 2*((m:ℤ)*n*x + -(((m:ℤ)^2+(n:ℤ)^2)/2)*y + -(((m:ℤ)^2-(n:ℤ)^2)/2)*z) = _
  have hp := Int.mul_ediv_cancel' ((odd_sq hom).add_odd (odd_sq hon)).two_dvd
  have hm := Int.mul_ediv_cancel' ((odd_sq hom).sub_odd (odd_sq hon)).two_dvd
  linear_combination -y*hp - z*hm

theorem relation_iff (hom : Odd m) (hon : Odd n) (x y z : ℤ) :
    TernaryLattice.Relation m n x y z ↔ (F).coeffZ 0*x+(F).coeffZ 1*y+(F).coeffZ 2*z = 0 := by
  unfold TernaryLattice.Relation
  rw [← twice_plane (d:=d) (f:=f) (h:=h) (k:=k) ha hb hc hab hac hbc hom hon]
  omega

/-- The unshifted factor alone gives support of the derivative, for every signed gap. -/
theorem delta_supported {Y : ℕ} {v : Wave} (t : ℤ) (hv : Supported Y v) :
    Supported Y (Fiber15.delta t v) := by
  intro z hz
  simp [Fiber15.delta, hv z hz]

/-- The actual normalized complex physical response; there is no `L2` condition,
extra index, parity multiplicity, conjugation, or missing power of `longU`. -/
theorem S_eq_planeSum {Y : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hmn : m ≠ n) (hom : Odd m) (hon : Odd n)
    (hf : Supported Y f) (hh : Supported Y h) (hk : Supported Y k) :
    Fiber15.S Y m n d f h k = (F).planeSum (rootBox Y) (longU Y : ℝ) := by
  unfold Fiber15.S
  rw [TernaryLattice.sum_chart_parity hm hn hmn hom hon (delta_supported _ hf)
    (delta_supported _ hh) (delta_supported _ hk)]
  simp only [Chart.planeSum, Chart.plane, Complex.ofReal_natCast]
  simp_rw [relation_iff (d:=d) (f:=f) (h:=h) (k:=k) ha hb hc hab hac hbc hom hon]
  rfl

/-- All three heights on original waves at the *same* `p,u`. The local `W` is
literally the public Wigner mean (definitionally `Wig.W` and `WigCut.W`). -/
theorem triad_of_peaks {Y : ℕ} {s B H u : ℝ} {p : Fin 2} (hom : Odd m) (hon : Odd n)
    (hp : (F).Peaks (rootN Y) (rootBox Y) s B H p u) :
    let W (v : Wave) (t : ℤ) (ξ : ℝ) := mean Y (fun z => v (z+t)*star (v z)*e (ξ*(z:ℝ)))
    H ≤ ‖W (part p f) (2*(m:ℤ)*n*d) ((m:ℝ)*n*u)‖ ∧
    H ≤ ‖W (part p h) (((m:ℤ)^2+(n:ℤ)^2)*d) (((-(((m:ℤ)^2+(n:ℤ)^2)/2):ℤ):ℝ)*u)‖ ∧
    H ≤ ‖W (part p k) (((n:ℤ)^2-(m:ℤ)^2)*d) (((-(((m:ℤ)^2-(n:ℤ)^2)/2):ℤ):ℝ)*u)‖ := by
  intro W
  have all := hp.2.2.2
  simp only [W_eq ha hb hc hab hac hbc Y hom hon] at all
  refine ⟨?_, all 1, all 2⟩
  have hzero : (signed m n 0 : ℝ) = (m:ℝ)*n := by
    change (((m:ℤ)*n:ℤ):ℝ) = _
    push_cast; rfl
  have h0 := all 0
  rw [hzero] at h0
  exact h0

/-- A nonzero physical derivative forces both of its ends into the root box. -/
theorem mem_two_of_delta_ne {Y : ℕ} {v : Wave} {t z : ℤ} (hv : Supported Y v)
    (hne : Fiber15.delta t v z ≠ 0) : t ∈ intBox (2*rootN Y) := by
  have hz : z ∈ rootBox Y := by
    by_contra h'; exact hne (by simp [Fiber15.delta, hv _ h'])
  have hzt : z+t ∈ rootBox Y := by
    by_contra h'; exact hne (by simp [Fiber15.delta, hv _ h'])
  have hz' := mem_Icc.mp (mem_of_mem_erase hz)
  have hzt' := mem_Icc.mp (mem_of_mem_erase hzt)
  simpa only [intBox, mem_Icc, Nat.cast_mul, Nat.cast_ofNat] using
    (show -(2*(rootN Y:ℤ)) ≤ t ∧ t ≤ 2*(rootN Y:ℤ) by omega)

/-- For the actual rich labels the sharp support window is `2N`, not `16N`.
There are no size, prime, ordering, oddness, or gap-window hypotheses here. -/
theorem shift_mem_two_of_S_ne {Y : ℕ} (hf : Supported Y f) (hh : Supported Y h)
    (hk : Supported Y k) (hS : Fiber15.S Y m n d f h k ≠ 0) (i : Fin 3) :
    shift m n d i ∈ intBox (2*rootN Y) := by
  have hv : Supported Y (input f h k i) := by fin_cases i <;> assumption
  by_contra ht
  have hz (z : ℤ) : Fiber15.delta (shift m n d i) (input f h k i) z = 0 :=
    not_ne_iff.mp (fun ne => ht (mem_two_of_delta_ne hv ne))
  apply hS
  fin_cases i
  · change ∀ z, Fiber15.delta (2*(m:ℤ)*n*d) f z = 0 at hz
    simp [Fiber15.S, hz]
  · change ∀ z, Fiber15.delta (((m:ℤ)^2+(n:ℤ)^2)*d) h z = 0 at hz
    simp [Fiber15.S, hz]
  · change ∀ z, Fiber15.delta (((n:ℤ)^2-(m:ℤ)^2)*d) k z = 0 at hz
    simp [Fiber15.S, hz]

end E773.Chart7
