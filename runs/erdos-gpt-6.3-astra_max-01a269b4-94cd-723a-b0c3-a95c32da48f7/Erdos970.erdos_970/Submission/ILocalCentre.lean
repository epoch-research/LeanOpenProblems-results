import Submission.Base
import Submission.LocDef
import Submission.Col

/-!
# Pulling back a rational centre along the progression modulo `s*p`

Write `a = s*p*b + t` with `t = rem a (s*p)`. If `a` aligns with `U/V`
at `s`, then `W = (U - V*t)/s` is integral. The centre for `b` is the
reduction of `W/(V*p)`. In particular, its denominator need not pay a
factor of `s`. We check the congruence also after reduction.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Loc.LocalAux
open Real Inc

private lemma cancel_small {r d : ℕ} {k : ℤ} (hr : r.Prime) (hd : 0 < d) (hlt : d < r)
    (h : (r:ℤ) ∣ (d:ℤ) * k) : (r:ℤ) ∣ k := by
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at h
  exact Int.natCast_dvd.mpr ((hr.dvd_mul.mp h).resolve_left fun hrd ↦
    hlt.not_ge (Nat.le_of_dvd hd hrd))

/-- Reduction cannot increase either height. At primes larger than the
original denominator the residue is unchanged. -/
private lemma reduce_fraction (W : ℤ) {D : ℕ} (hD : 0 < D) :
    ∃ q : ℚ, q.den ≤ D ∧ |(q.num:ℝ)| ≤ |(W:ℝ)| ∧
      ∀ (r : ℕ) (b : ℤ), r.Prime → D < r → (r:ℤ) ∣ (D:ℤ)*b - W →
        (r:ℤ) ∣ (q.den:ℤ)*b - q.num := by
  let q := Rat.divInt W (D:ℤ)
  have hden : q.den ≤ D := Nat.le_of_dvd hD
    (Int.natCast_dvd_natCast.mp (Rat.den_dvd W D))
  have he : q.num * (D:ℤ) = W * (q.den:ℤ) :=
    (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr q.den_ne_zero)
      (Int.natCast_ne_zero.mpr hD.ne')).mp (Rat.num_divInt_den q)
  refine ⟨q, hden, ?_, ?_⟩
  · have h := congrArg (fun n : ℤ ↦ |(n:ℝ)|) he
    simp only [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast] at h
    apply (mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr hD : (0:ℝ) < D)).mp
    rw [h]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hden) (abs_nonneg _)
  · intro r b hr hlt h
    apply cancel_small hr hD hlt
    rw [show (D:ℤ) * ((q.den:ℤ)*b - q.num) = (q.den:ℤ) * ((D:ℤ)*b - W) by
      linear_combination -he]
    exact dvd_mul_of_dvd_right h _

/-- The sign of the chosen remainder lets us use the shifted endpoint
`x - rem` itself in bounding the numerator. -/
private lemma numerator_bound {x : ℝ} {a W : ℤ} {s p : ℕ} {c : Centre}
    (hs : 0 < s) (hp : 0 < p) (hc : sizeOK x (J x) c)
    (hw : (s:ℤ)*W = c.1 - (c.2:ℤ)*rem a (s*p)) :
    |(W:ℝ)| ≤ (x - rem a (s*p))/s * J x ^ 14 := by
  have ht : (rem a (s*p):ℝ) ≤ 0 := by exact_mod_cast rem_le a (s*p) (Nat.mul_pos hs hp)
  have h := congrArg (fun n : ℤ ↦ |(n:ℝ)|) hw
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, abs_mul, Nat.abs_cast] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos.mpr hs), h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Nat.abs_cast]
  calc
    _ ≤ x * J x ^ 14 + J x ^ 14 * |(rem a (s*p):ℝ)| :=
      add_le_add hc.2.2 (mul_le_mul_of_nonneg_right hc.2.1 (abs_nonneg _))
    _ = _ := by rw [abs_of_nonpos ht]; ring

/-- A single reduced centre works for every aligned `r` in the first block. -/
lemma pull_centre {x R S P : ℝ} {a : ℤ} {s p : ℕ} {c : Centre}
    (w : Window x R S P) (hs : s ∈ block S) (hp : p ∈ block P)
    (hc : sizeOK x (J x) c) (hcs : aligns a c s)
    (hV : J x ^ 14 * (p:ℝ) ≤ R ^ (0.01:ℝ))
    (hU : (x - rem a (s*p))/s * J x ^ 14 ≤ R ^ (1.03:ℝ)) :
    ∃ q : ℚ, (q.den:ℝ) ≤ R ^ (0.01:ℝ) ∧ |(q.num:ℝ)| ≤ R ^ (1.03:ℝ) ∧
      ∀ r ∈ block R, aligns a c r → (r:ℤ) ∣ (q.den:ℤ)*shift a (s*p) - q.num := by
  have hs0 := (mem_pr.mp hs).1.pos
  have hp0 := (mem_pr.mp hp).1.pos
  obtain ⟨k, hk⟩ := hcs
  let D := c.2*p
  let W := (D:ℤ)*shift a (s*p) - k
  -- Here `k = (V*a - U)/s`, so `s*W = U - V*t` exactly.
  have hw : (s:ℤ)*W = c.1 - (c.2:ℤ)*rem a (s*p) := by
    dsimp only [W, D, rem]
    rw [Nat.cast_mul, Nat.cast_mul]
    linear_combination hk
  have hD : (D:ℝ) ≤ R ^ (0.01:ℝ) := by
    rw [show (D:ℝ) = (c.2:ℝ)*p from Nat.cast_mul _ _]
    exact (mul_le_mul_of_nonneg_right hc.2.1 (Nat.cast_nonneg p)).trans hV
  obtain ⟨q, hden, hnum, htrans⟩ := reduce_fraction W (Nat.mul_pos hc.1 hp0)
  refine ⟨q, (Nat.cast_le.mpr hden).trans hD,
    hnum.trans ((numerator_bound hs0 hp0 hc hw).trans hU), ?_⟩
  intro r hr hcr
  obtain ⟨hr', hRr, -⟩ := mem_pr.mp hr
  have hsr : s < r := Nat.cast_lt.mp ((mem_pr.mp hs).2.2.trans_lt (w.hR.trans hRr))
  have hR : 1 < R := by linarith only [w.hS, w.hR]
  have hDr : D < r := by
    have h : R ^ (0.01:ℝ) < R := by
      simpa using rpow_lt_rpow_of_exponent_lt hR (by norm_num : (0.01:ℝ) < 1)
    exact Nat.cast_lt.mp (hD.trans_lt (h.trans hRr))
  apply htrans r _ hr' hDr
  rw [show (D:ℤ)*shift a (s*p) - W = k by dsimp only [W]; ring]
  apply cancel_small hr' hs0 hsr
  rw [← hk]
  exact hcr

end E970.Loc.LocalAux
