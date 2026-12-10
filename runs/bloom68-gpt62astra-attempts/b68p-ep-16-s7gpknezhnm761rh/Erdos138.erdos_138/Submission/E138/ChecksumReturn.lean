import Submission.E138.ChecksumBasic

/-! # Return arithmetic for the checksum

For two displacements, their cross-difference in coordinate `j` is a
multiple of `q j`: the affine part cancels modulo the period. Its absolute
value is at most `2*k*q j` directly from the digit and slot bounds. Two
checksum returns give weighted sum zero; the dominance lemma then makes
every cross-difference zero. No ordering or equal-spacing of slots is used.
-/

namespace E138.Checksum

variable {m k : ℕ} {q : Fin m → ℕ} {z : Fin k → Fin m → ℤ}

/-- Returns need not even be at the same level. The slope of *each*
coordinate, cross-multiplied in the original slot variable, is the same
for both displacements. The base can be chosen independently of `q`. -/
theorem return_pairs {B : ℕ} (hB : 2*k+1 ≤ B) (hq : Monotone q)
    (hz : ∀ i, InBox q (z i)) (haff : ModAffine q z) {u v r s : Fin k}
    (h₁ : value B (z u) = value B (z v)) (h₂ : value B (z r) = value B (z s)) :
    ∀ j, ((v.val : ℤ) - u.val) * (z s j - z r j) = ((s.val : ℤ) - r.val) * (z v j - z u j) := by
  obtain ⟨a, e, ha⟩ := haff
  let h := (v.val : ℤ) - u.val
  let g := (s.val : ℤ) - r.val
  let D (j : Fin m) := h * (z s j - z r j) - g * (z v j - z u j)
  have hdvd (j : Fin m) : (q j : ℤ) ∣ D j := by
    apply Int.modEq_zero_iff_dvd.mp
    calc D j ≡ h * ((a j + (s.val : ℤ)*e j) - (a j + r.val*e j)) -
          g * ((a j + (v.val : ℤ)*e j) - (a j + u.val*e j)) [ZMOD (q j : ℤ)] :=
            (((ha s j).sub (ha r j)).mul_left h).sub (((ha v j).sub (ha u j)).mul_left g)
         _ = 0 := by dsimp [h,g]; ring
  have hslot (i l : Fin k) : |(l.val : ℤ) - i.val| ≤ (k : ℤ) := by
    rw [abs_sub_le_iff]; have := i.isLt; have := l.isLt; omega
  have hdigit (i l : Fin k) (j : Fin m) : |z l j - z i j| ≤ (q j : ℤ) := by
    rw [abs_sub_le_iff]; obtain ⟨_, _⟩ := hz i j; obtain ⟨_, _⟩ := hz l j; omega
  have hbnd (j : Fin m) : |D j| ≤ ((B : ℤ) - 1) * q j := by
    calc |D j| ≤ |h * (z s j - z r j)| + |g * (z v j - z u j)| := abs_sub ..
         _ ≤ (k : ℤ)*q j + (k : ℤ)*q j := by
              simp only [abs_mul]
              exact add_le_add (mul_le_mul (hslot u v) (hdigit r s j) (abs_nonneg _) (by positivity))
                (mul_le_mul (hslot r s) (hdigit u v j) (abs_nonneg _) (by positivity))
         _ = (2*(k : ℤ)) * q j := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hzero : value B D = 0 := by
    dsimp only [D]
    rw [value_sub, value_mul, value_mul, value_sub, value_sub, h₁, h₂]
    ring
  have hqpos (j : Fin m) : 0 < q j := by
    obtain ⟨_, _⟩ := hz u j; omega
  exact fun j => sub_eq_zero.mp (eq_zero_of_value_eq_zero (by omega) hqpos hq hdvd hbnd hzero j)

theorem large_base (k : ℕ) : 2*k+1 ≤ base k := by
  cases k <;> simp only [base] <;> nlinarith

/-- Integer collinearity identity on any three checksum hits. In particular
`c` can be on either side of `a,b`, or between them, at an arbitrary gap. -/
theorem triple (hq : Monotone q) (hz : ∀ i, InBox q (z i)) (haff : ModAffine q z)
    {a b c : Fin k} (hb : word z a = word z b) (hc : word z a = word z c) :
    ∀ j, ((b.val : ℤ) - a.val) * (z c j - z a j) = ((c.val : ℤ) - a.val) * (z b j - z a j) :=
  return_pairs (large_base k) hq hz haff hb hc

/-- Every checksum level has a single affine parametrization in original
time, also for empty and singleton levels. Use `𝕂 := ℚ` for rational slopes
or `𝕂 := ℝ` for a real chord. -/
theorem exists_affine_on_level (𝕂 : Type*) [Field 𝕂] [CharZero 𝕂]
    (hq : Monotone q) (hz : ∀ i, InBox q (z i)) (haff : ModAffine q z) (t : ℤ) :
    ∃ a v : Fin m → 𝕂, ∀ i, word z i = t → ∀ j, (z i j : 𝕂) = a j + (i.val : 𝕂)*v j := by
  classical
  by_cases h : ∃ b c : Fin k, b ≠ c ∧ word z b = t ∧ word z c = t
  · obtain ⟨b, c, hbc, hb, hc⟩ := h
    have hn : (c.val : 𝕂) - b.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne hbc.symm))
    let v (j : Fin m) := ((z c j : 𝕂) - z b j) / ((c.val : 𝕂) - b.val)
    refine ⟨fun j => (z b j : 𝕂) - b.val*v j, v, fun i hi j => ?_⟩
    have he : ((c.val : 𝕂) - b.val) * ((z i j : 𝕂) - z b j) =
        ((i.val : 𝕂) - b.val) * ((z c j : 𝕂) - z b j) := by
      exact_mod_cast triple hq hz haff (hb.trans hc.symm) (hb.trans hi.symm) j
    dsimp [v]; field_simp [hn]; linear_combination he
  · by_cases hhit : ∃ b, word z b = t
    · obtain ⟨b, hb⟩ := hhit
      refine ⟨fun j => (z b j : 𝕂), fun _ => 0, fun i hi j => ?_⟩
      have hib : i = b := by by_contra hn; exact h ⟨i,b,hn,hi,hb⟩
      simp [hib]
    · exact ⟨0,0, fun i hi => (hhit ⟨i,hi⟩).elim⟩

/-- Ready-to-use line for the normalized real representatives used in a
secondary address; neither the intercept nor the slope depends on the slot. -/
theorem exists_normalized_affine_on_level (hq : Monotone q) (hz : ∀ i, InBox q (z i))
    (haff : ModAffine q z) (t : ℤ) :
    ∃ a v : Fin m → ℝ, ∀ i, word z i = t → ∀ j, (z i j : ℝ) / q j = a j + (i.val : ℝ)*v j := by
  obtain ⟨a,v,H⟩ := exists_affine_on_level ℝ hq hz haff t
  exact ⟨fun j => a j / q j, fun j => v j / q j, fun i hi j => by rw [H i hi j]; ring⟩

end E138.Checksum
