import Submission.E138.Common

/-! # Integer checksums with increasing periods

The digits themselves need not be small compared to the radix.  The
no-cancellation lemma below instead uses divisibility by the period in
each coordinate and a bound *relative* to that period.
-/

namespace E138.Checksum

/-- Radix for a block of `k` slots. Coordinates are numbered from zero. -/
def base (k : ℕ) : ℕ := 10 * k^2 + 10

/-- The checksum of a single (possibly signed) vector. -/
def value {m : ℕ} (B : ℕ) (z : Fin m → ℤ) : ℤ := ∑ j, (B : ℤ)^j.val * z j

/-- Ordered checksum schedule, evaluated with the radix for the block length. -/
def word {m k : ℕ} (z : Fin k → Fin m → ℤ) : Fin k → ℤ := fun i => value (base k) (z i)

/-- Canonical digit representatives in their respective periods. -/
def InBox {m : ℕ} (q : Fin m → ℕ) (z : Fin m → ℤ) : Prop :=
  ∀ j, 0 ≤ z j ∧ z j < (q j : ℤ)

/-- The signed affine lifts may be completely arbitrary in size. -/
def ModAffine {m k : ℕ} (q : Fin m → ℕ) (z : Fin k → Fin m → ℤ) : Prop :=
  ∃ a e : Fin m → ℤ, ∀ i j, z i j ≡ a j + (i.val : ℤ) * e j [ZMOD (q j : ℤ)]

theorem value_add {m : ℕ} (B : ℕ) (x y : Fin m → ℤ) :
    value B (fun j => x j + y j) = value B x + value B y := by
  simp only [value, mul_add, Finset.sum_add_distrib]

theorem value_sub {m : ℕ} (B : ℕ) (x y : Fin m → ℤ) :
    value B (fun j => x j - y j) = value B x - value B y := by
  simp only [value, mul_sub, Finset.sum_sub_distrib]

theorem value_mul {m : ℕ} (B : ℕ) (t : ℤ) (x : Fin m → ℤ) :
    value B (fun j => t * x j) = t * value B x := by
  simp only [value, Finset.mul_sum, mul_left_comm t]

/-- A geometric-series bound. This also estimates the absolute value of a
prefix without paying a factor depending on the dimension. -/
theorem abs_value_le_geom {m B : ℕ} {x : Fin m → ℤ} {Q : ℤ}
    (h : ∀ j, |x j| ≤ ((B : ℤ) - 1) * Q) :
    |value B x| ≤ ((B : ℤ)^m - 1) * Q := by
  calc
    |value B x| ≤ ∑ j, |(B : ℤ)^j.val * x j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j : Fin m, (B : ℤ)^j.val * (((B : ℤ) - 1) * Q) := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (B : ℤ)^j.val by positivity)]
      exact mul_le_mul_of_nonneg_left (h j) (by positivity)
    _ = ((B : ℤ)^m - 1) * Q := by
      rw [← Finset.sum_mul, ← mul_assoc, Fin.sum_univ_eq_sum_range (fun n => (B : ℤ)^n), geom_sum_mul]

/-- No cancellation in a weighted zero sum of bounded multiples of ordered
periods. Nondecreasing (not necessarily strictly increasing) positive periods
suffice. The last nonzero term would dominate the entire preceding prefix. -/
theorem eq_zero_of_value_eq_zero {m B : ℕ} {q : Fin m → ℕ} {d : Fin m → ℤ}
    (hB : 0 < B) (hq : ∀ j, 0 < q j) (hmono : Monotone q)
    (hdvd : ∀ j, (q j : ℤ) ∣ d j) (hbnd : ∀ j, |d j| ≤ ((B : ℤ) - 1) * q j)
    (hzero : value B d = 0) : ∀ j, d j = 0 := by
  induction m with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    let l := Fin.last n
    let d' := fun j : Fin n => d j.castSucc
    have hsplit : value B d' + (B : ℤ)^n * d l = 0 := by
      rwa [value, Fin.sum_univ_castSucc] at hzero
    have hsmall : |value B d'| < (B : ℤ)^n * (q l : ℤ) := by
      have hprefix (j : Fin n) : |d' j| ≤ ((B : ℤ) - 1) * (q l : ℤ) :=
        (hbnd j.castSucc).trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hmono (Fin.castSucc_lt_last j).le) (by omega))
      apply (abs_value_le_geom hprefix).trans_lt
      have hpos : 0 < (q l : ℤ) := by exact_mod_cast hq l
      linarith only [hpos]
    have hlast : d l = 0 := by
      by_contra hn
      have hle := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr (hdvd l))
      rw [show value B d' = -((B : ℤ)^n * d l) by omega, abs_neg, abs_mul,
        abs_of_nonneg (show 0 ≤ (B : ℤ)^n by positivity)] at hsmall
      exact hsmall.not_ge (mul_le_mul_of_nonneg_left hle (by positivity))
    have hrec : ∀ j, d' j = 0 := ih (q := fun j => q j.castSucc) (fun j => hq j.castSucc)
      (hmono.comp Fin.strictMono_castSucc.monotone) (fun j => hdvd j.castSucc)
      (fun j => hbnd j.castSucc) (by simpa only [hlast, mul_zero, add_zero] using hsplit)
    exact Fin.lastCases hlast hrec

end E138.Checksum
