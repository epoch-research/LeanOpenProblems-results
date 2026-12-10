import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Changes of level in the weak Siegel estimate

We use complex Dirichlet characters, `χ ^ 2 = 1` for a real character, and the
norm of the continued `LFunction` at `1`. All analytic levels are positive.
The product character lives at `q * r`; no coprimality or primitivity of the
two characters is needed. In particular, `1` at this level is the principal
*character*, not the function constant `1` on nonunits.

* `productChar_eq_one_iff` identifies the diagonal by equality of lifts.
* `exists_euler_product_lower` and `norm_LFunction_changeLevel_one` control
  the cost of changing levels using only primes dividing the index.
* `weakSiegel_of_primitive` transfers a primitive bound without exponent loss.
* `diagonal_lower` gives the unconditional estimate on the diagonal;
  `combined_modulus_cases` leaves only a nonprincipal product off the diagonal.
-/

namespace SiegelLevel

open DirichletCharacter

variable {q r Q : ℕ}

section Characters

variable {R : Type*} [CommMonoidWithZero R]

/-- The two characters multiplied after lifting to their product modulus. -/
noncomputable def productChar (χ : DirichletCharacter R q) (ψ : DirichletCharacter R r) :
    DirichletCharacter R (q * r) :=
  changeLevel (q.dvd_mul_right r) χ * changeLevel (r.dvd_mul_left q) ψ

private lemma apply_intCast_of_not_coprime {d : ℕ} (χ : DirichletCharacter R d) {n : ℤ}
    (h : ¬ IsCoprime n (d : ℤ)) : χ n = 0 :=
  χ.map_nonunit fun hu ↦ h ((ZMod.coe_int_isUnit_iff_isCoprime n d).mp hu).symm

/-- Pointwise equality, including on integers that are not units at the new level. -/
@[simp] theorem productChar_intCast (χ : DirichletCharacter R q) (ψ : DirichletCharacter R r)
    (n : ℤ) : productChar χ ψ n = χ n * ψ n := by
  by_cases h : IsCoprime n ((q * r : ℕ) : ℤ)
  · rw [productChar, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h,
      changeLevel_eq_cast_of_dvd' _ _ h]
  · rw [apply_intCast_of_not_coprime _ h]
    rw [Nat.cast_mul, IsCoprime.mul_right_iff] at h
    rcases not_and_or.mp h with hq | hr
    · rw [apply_intCast_of_not_coprime χ hq, zero_mul]
    · rw [apply_intCast_of_not_coprime ψ hr, mul_zero]

@[simp] theorem productChar_natCast (χ : DirichletCharacter R q) (ψ : DirichletCharacter R r)
    (n : ℕ) : productChar χ ψ n = χ n * ψ n := by
  simpa only [Int.cast_natCast] using productChar_intCast χ ψ (n : ℤ)

theorem productChar_sq {χ : DirichletCharacter R q} {ψ : DirichletCharacter R r}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) : productChar χ ψ ^ 2 = 1 := by
  simp only [productChar, mul_pow, ← map_pow, hχ, hψ, map_one, one_mul]

/-- Only the seed needs to be self-inverse for the diagonal criterion. -/
theorem productChar_eq_one_iff (χ : DirichletCharacter R q) {ψ : DirichletCharacter R r}
    (hψ : ψ ^ 2 = 1) : productChar χ ψ = 1 ↔
      changeLevel (q.dvd_mul_right r) χ = changeLevel (r.dvd_mul_left q) ψ := by
  have hinv : ψ⁻¹ = ψ := (eq_inv_of_mul_eq_one_left (by simpa only [sq] using hψ)).symm
  rw [productChar, mul_eq_one_iff_eq_inv, ← map_inv, hinv]

end Characters

theorem productChar_isQuadratic {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) : (productChar χ ψ).IsQuadratic :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr (productChar_sq hχ.sq_eq_one hψ.sq_eq_one)

section PrimeProducts

private lemma half_le_local {p : ℕ} (hp : p.Prime) : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp₂]

private lemma local_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ 1 - 1 / (p : ℝ) :=
  (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_local hp)

/-- Uniform elementary Euler-product bound. For `p ≥ 2^(1/ε)` the weighted
factor `(1-1/p) p^ε` is at least `1`. The finitely many smaller primes cost at
most a fixed power of `1/2`, and the product of the distinct primes divides `q`. -/
theorem exists_euler_product_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (-ε) ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ ε⁻¹)
  refine ⟨(1 / 2 : ℝ) ^ N, by positivity, ?_⟩
  intro q hq
  let s := q.primeFactors.filter (· < N)
  let w (p : ℕ) := (1 - 1 / (p : ℝ)) * (p : ℝ) ^ ε
  have hsub : s ⊆ q.primeFactors := Finset.filter_subset ..
  have hcard : s.card ≤ N := calc
    s.card ≤ (Finset.range N).card := Finset.card_le_card fun p hp ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    _ = N := Finset.card_range _
  have hsmall (p : ℕ) (hp : p ∈ q.primeFactors) : 1 / 2 ≤ w p := by
    have h := Nat.prime_of_mem_primeFactors hp
    exact (half_le_local h).trans (le_mul_of_one_le_right (local_nonneg h)
      (Real.one_le_rpow (by exact_mod_cast h.one_le) hε.le))
  have hprod : (1 / 2 : ℝ) ^ N ≤ ∏ p ∈ q.primeFactors, w p := calc
    _ ≤ (1 / 2 : ℝ) ^ s.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    _ = ∏ _p ∈ s, (1 / 2 : ℝ) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ s, w p := Finset.prod_le_prod (fun _ _ ↦ by norm_num) fun p hp ↦ hsmall p (hsub hp)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun p hp ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hsmall p (hsub hp)))
      intro p hp hps
      have hNp : N ≤ p := le_of_not_gt fun h ↦ hps (Finset.mem_filter.mpr ⟨hp, h⟩)
      have hpow : 2 ≤ (p : ℝ) ^ ε :=
        (Real.rpow_inv_le_iff_of_pos (by norm_num) (by positivity) hε).mp
          (hN.trans (by exact_mod_cast hNp))
      calc
        (1 : ℝ) = 1 / 2 * 2 := by norm_num
        _ ≤ w p := mul_le_mul (half_le_local (Nat.prime_of_mem_primeFactors hp)) hpow
          (by norm_num) (local_nonneg (Nat.prime_of_mem_primeFactors hp))
  have hrad : (∏ p ∈ q.primeFactors, (p : ℝ) ^ ε) ≤ (q : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _) _, ← Nat.cast_prod]
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)) hε.le
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hq) _)]
  simp only [w, Finset.prod_mul_distrib] at hprod
  exact hprod.trans <| mul_le_mul_of_nonneg_left hrad <|
    Finset.prod_nonneg fun _ hp ↦ local_nonneg (Nat.prime_of_mem_primeFactors hp)

/-- Norm of the Euler factor removed at a prime when raising the level, at `s = 1`. -/
noncomputable def eulerFactorNorm (χ : DirichletCharacter ℂ q) (p : ℕ) : ℝ :=
  ‖1 - χ p / (p : ℂ)‖

private lemma norm_char_div_le (χ : DirichletCharacter ℂ q) (p : ℕ) :
    ‖χ p / (p : ℂ)‖ ≤ 1 / (p : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (χ.norm_le_one _) (Nat.cast_nonneg _)

theorem local_le_eulerFactorNorm (χ : DirichletCharacter ℂ q) (p : ℕ) :
    1 - 1 / (p : ℝ) ≤ eulerFactorNorm χ p := calc
  _ ≤ 1 - ‖χ p / (p : ℂ)‖ := sub_le_sub_left (norm_char_div_le χ p) _
  _ ≤ _ := by simpa only [eulerFactorNorm, norm_one] using norm_sub_norm_le (1 : ℂ) (χ p / (p : ℂ))

theorem eulerFactorNorm_le_two (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) :
    eulerFactorNorm χ p ≤ 2 := calc
  _ ≤ ‖(1 : ℂ)‖ + ‖χ p / (p : ℂ)‖ := norm_sub_le ..
  _ ≤ 2 := by rw [norm_one]; linarith [norm_char_div_le χ p, half_le_local hp]

theorem prod_local_le_prod_eulerFactorNorm (χ : DirichletCharacter ℂ q) (r : ℕ) :
    (∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))) ≤ ∏ p ∈ r.primeFactors, eulerFactorNorm χ p :=
  Finset.prod_le_prod (fun _ hp ↦ local_nonneg (Nat.prime_of_mem_primeFactors hp))
    fun p _ ↦ local_le_eulerFactorNorm χ p

theorem prod_eulerFactorNorm_le (χ : DirichletCharacter ℂ q) (r : ℕ) :
    (∏ p ∈ r.primeFactors, eulerFactorNorm χ p) ≤ (2 : ℝ) ^ r.primeFactors.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun _ hp ↦
    eulerFactorNorm_le_two χ (Nat.prime_of_mem_primeFactors hp)

end PrimeProducts

section ChangeLevel

variable [NeZero q] [NeZero Q]

private lemma levelIndex_pos (h : q ∣ Q) : 0 < Q / q :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos Q) h) (NeZero.pos q)

/-- Change of level at `1` in norms, with factors indexed just by the primes of
`Q / q`. Even when `q` and `Q / q` overlap, every prime of `q` has factor `1`. -/
theorem norm_LFunction_changeLevel_one (h : q ∣ Q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖(changeLevel h χ).LFunction 1‖ = ‖χ.LFunction 1‖ *
      ∏ p ∈ (Q / q).primeFactors, eulerFactorNorm χ p := by
  have hprimes : Q.primeFactors = q.primeFactors ∪ (Q / q).primeFactors :=
    (congrArg Nat.primeFactors (Nat.mul_div_cancel' h).symm).trans
      (Nat.primeFactors_mul (NeZero.ne q) (levelIndex_pos h).ne')
  calc
    _ = ‖χ.LFunction 1‖ * ∏ p ∈ Q.primeFactors, eulerFactorNorm χ p := by
      rw [LFunction_changeLevel h χ (.inl hχ)]
      simp only [norm_mul, norm_prod, Complex.cpow_neg_one, eulerFactorNorm, div_eq_mul_inv]
    _ = _ := by
      rw [hprimes]
      apply congrArg (‖χ.LFunction 1‖ * ·)
      symm
      apply Finset.prod_subset Finset.subset_union_right
      intro p hp hp'
      have hpq := (Finset.mem_union.mp hp).resolve_right hp'
      have hz : χ p = 0 := χ.map_nonunit fun hu ↦
        (ZMod.isUnit_prime_iff_not_dvd (Nat.prime_of_mem_primeFactors hpq)).mp hu
          (Nat.dvd_of_mem_primeFactors hpq)
      simp [eulerFactorNorm, hz]

/-- The upper bound on the lift from `q` to `q * r` costs only the fixed
factor `∏ p ∈ r.primeFactors, 2`, regardless of `q`. -/
theorem norm_LFunction_lift_le [NeZero r] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖(changeLevel (q.dvd_mul_right r) χ).LFunction 1‖ ≤
      ‖χ.LFunction 1‖ * (2 : ℝ) ^ r.primeFactors.card := by
  rw [norm_LFunction_changeLevel_one _ hχ, Nat.mul_div_cancel_left _ (NeZero.pos q)]
  exact mul_le_mul_of_nonneg_left (prod_eulerFactorNorm_le χ r) (norm_nonneg _)

/-- In the other direction the norm of the lift costs at most an arbitrarily
small power of the *index* of the old level, uniformly in the character. -/
theorem exists_changeLevel_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (h : q ∣ Q)
      (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖χ.LFunction 1‖ * (c * ((Q / q : ℕ) : ℝ) ^ (-ε)) ≤ ‖(changeLevel h χ).LFunction 1‖ := by
  obtain ⟨c, hc, hl⟩ := exists_euler_product_lower hε
  refine ⟨c, hc, ?_⟩
  intro q Q _ _ h χ hχ
  rw [norm_LFunction_changeLevel_one h hχ]
  exact mul_le_mul_of_nonneg_left
    ((hl _ (levelIndex_pos h)).trans (prod_local_le_prod_eulerFactorNorm χ _)) (norm_nonneg _)

end ChangeLevel

section Primitive

/-- A nonprincipal character has nonprincipal primitive associate. -/
theorem primitiveCharacter_ne_one {R : Type*} [CommMonoidWithZero R] {χ : DirichletCharacter R q}
    (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h
  exact hχ <| by rw [← χ.changeLevel_primitiveCharacter, h, map_one]

/-- Reality descends along the injective change of level. -/
theorem primitiveCharacter_sq {R : Type*} [CommMonoidWithZero R] [NeZero q]
    {χ : DirichletCharacter R q} (hχ : χ ^ 2 = 1) : χ.primitiveCharacter ^ 2 = 1 := by
  apply changeLevel_injective χ.conductor_dvd_level
  rw [map_pow, χ.changeLevel_primitiveCharacter, hχ, map_one]

/-- A uniform weak Siegel bound for primitive real nonprincipal characters
implies the same bound for all real nonprincipal characters. There is **no
change of exponent**: the two powers are of the conductor and its complementary
index, whose product is `q`. Only the positive constant changes. -/
theorem weakSiegel_of_primitive {ε : ℝ} (hε : 0 < ε)
    (hprim : ∃ A > (0 : ℝ), ∀ {f : ℕ} [NeZero f] (θ : DirichletCharacter ℂ f),
      θ.IsPrimitive → θ ≠ 1 → θ ^ 2 = 1 → A * (f : ℝ) ^ (-ε) ≤ ‖θ.LFunction 1‖) :
    ∃ c > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨A, hA, hθ⟩ := hprim
  obtain ⟨B, hB, hlevel⟩ := exists_changeLevel_lower hε
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro q _ χ hχ hχ₂
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hn := primitiveCharacter_ne_one hχ
  have h₁ := hθ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hn (primitiveCharacter_sq hχ₂)
  have h₂ := hlevel χ.conductor_dvd_level χ.primitiveCharacter hn
  rw [χ.changeLevel_primitiveCharacter] at h₂
  have he : (χ.conductor : ℝ) * ((q / χ.conductor : ℕ) : ℝ) = q := by
    exact_mod_cast Nat.mul_div_cancel' χ.conductor_dvd_level
  calc
    _ = (A * (χ.conductor : ℝ) ^ (-ε)) * (B * ((q / χ.conductor : ℕ) : ℝ) ^ (-ε)) := by
      rw [← he, Real.mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₁
      (mul_nonneg hB.le (Real.rpow_nonneg (by positivity) _))).trans h₂

end Primitive

section Diagonal

variable [NeZero r] {ψ : DirichletCharacter ℂ r}

/-- Finite-product comparison for characters with the same lift. Both sides
are compared to the *same* L-value at level `q * r`; no identification of
primitive characters or conductors is used. -/
theorem commonLift_comparison [NeZero q] {χ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1)
    (h : changeLevel (q.dvd_mul_right r) χ = changeLevel (r.dvd_mul_left q) ψ) :
    ‖ψ.LFunction 1‖ * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) ≤
      ‖χ.LFunction 1‖ * (2 : ℝ) ^ r.primeFactors.card := by
  have hχ : χ ≠ 1 := by
    intro hχ
    apply hψ ((changeLevel_eq_one_iff (r.dvd_mul_left q)).mp ?_)
    rw [← h, hχ, map_one]
  calc
    _ ≤ ‖(changeLevel (r.dvd_mul_left q) ψ).LFunction 1‖ := by
      rw [norm_LFunction_changeLevel_one _ hψ, Nat.mul_div_cancel _ (NeZero.pos r)]
      exact mul_le_mul_of_nonneg_left (prod_local_le_prod_eulerFactorNorm ψ q) (norm_nonneg _)
    _ = ‖(changeLevel (q.dvd_mul_right r) χ).LFunction 1‖ := by rw [h]
    _ ≤ _ := norm_LFunction_lift_le hχ

/-- The diagonal weak Siegel estimate, uniformly in `q` and `χ`, for any fixed
quadratic seed and any `ε > 0`. For a principal seed the diagonal is empty. -/
theorem diagonal_lower (hψ₂ : ψ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → productChar χ ψ = 1 → c * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  by_cases hψ : ψ = 1
  · subst ψ
    refine ⟨1, zero_lt_one, ?_⟩
    intro q _ χ hχ h
    exact False.elim <| hχ <| by simpa [productChar] using h
  obtain ⟨c, hc, hl⟩ := exists_euler_product_lower hε
  have hL : 0 < ‖ψ.LFunction 1‖ := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)
  let D := (2 : ℝ) ^ r.primeFactors.card
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨‖ψ.LFunction 1‖ * c / D, div_pos (mul_pos hL hc) hD, ?_⟩
  intro q _ χ _ hd
  have h := commonLift_comparison hψ ((productChar_eq_one_iff χ hψ₂).mp hd)
  calc
    _ = (‖ψ.LFunction 1‖ * (c * (q : ℝ) ^ (-ε))) / D := by ring
    _ ≤ _ := (div_le_iff₀ hD).mpr <|
      (mul_le_mul_of_nonneg_left (hl q (NeZero.pos q)) hL.le).trans h

/-- At the combined modulus either the diagonal is already bounded, or the
product is a nonprincipal real character and the two lifts are distinct. -/
theorem combined_modulus_cases (hψ₂ : ψ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      (productChar χ ψ = 1 ∧ c * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖) ∨
      (productChar χ ψ ≠ 1 ∧ productChar χ ψ ^ 2 = 1 ∧
        changeLevel (q.dvd_mul_right r) χ ≠ changeLevel (r.dvd_mul_left q) ψ) := by
  obtain ⟨c, hc, hd⟩ := diagonal_lower hψ₂ hε
  refine ⟨c, hc, ?_⟩
  intro q _ χ hχ hχ₂
  rcases eq_or_ne (productChar χ ψ) 1 with he | hn
  · exact .inl ⟨he, hd χ hχ he⟩
  · exact .inr ⟨hn, productChar_sq hχ₂ hψ₂, (productChar_eq_one_iff χ hψ₂).not.mp hn⟩

/-- An off-diagonal estimate for the **lift** of `χ`, stated entirely at the
combined modulus `q*r`, suffices for the estimate for `χ` at its own level.
The seed and `ε` are fixed before choosing the uniform constant. -/
theorem weakSiegel_of_combined_offDiagonal (hψ₂ : ψ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε)
    (hoff : ∃ A > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → productChar χ ψ ≠ 1 →
      A * ((q * r : ℕ) : ℝ) ^ (-ε) ≤ ‖(changeLevel (q.dvd_mul_right r) χ).LFunction 1‖) :
    ∃ c > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨A, hA, ha⟩ := hoff
  obtain ⟨B, hB, hd⟩ := diagonal_lower hψ₂ hε
  let D := (2 : ℝ) ^ r.primeFactors.card
  have hD : 0 < D := by dsimp [D]; positivity
  let K := A * (r : ℝ) ^ (-ε) / D
  have hK : 0 < K := div_pos
    (mul_pos hA (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos r)) _)) hD
  refine ⟨min B K, lt_min hB hK, ?_⟩
  intro q _ χ hχ hχ₂
  have hq : 0 ≤ (q : ℝ) ^ (-ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases he : productChar χ ψ = 1
  · exact (mul_le_mul_of_nonneg_right (min_le_left B K) hq).trans (hd χ hχ he)
  calc
    _ ≤ K * (q : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_right (min_le_right B K) hq
    _ = (A * ((q * r : ℕ) : ℝ) ^ (-ε)) / D := by
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]; dsimp [K]; ring
    _ ≤ _ := (div_le_iff₀ hD).mpr ((ha χ hχ hχ₂ he).trans (norm_LFunction_lift_le hχ))

end Diagonal

end SiegelLevel
