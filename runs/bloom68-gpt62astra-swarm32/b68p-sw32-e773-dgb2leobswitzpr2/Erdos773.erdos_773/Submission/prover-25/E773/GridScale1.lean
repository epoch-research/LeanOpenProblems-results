import Submission.E773.CoherentGrid

/-! # Coherent grid comparisons at the polynomial scale

At `N = M^50000`, use the common slide width `M^4322` and smoothness budget `M^3000`.
Even after paying the lattice index and the two comparisons in a single mean, the error
is at most `N^2 / M`. All sums retain their original integer boxes and normalizations.
-/

namespace E773.Grid1

open scoped ComplexConjugate

/-- A lift smooth at a smaller budget is also smooth at a larger one. -/
theorem smoothOk.mono {N : ℕ} {A B : ℝ} {v : Smooth} (hv : smoothOk N A v) (hAB : A ≤ B) :
    smoothOk N B v :=
  ⟨hv.1.trans (div_le_div_of_nonneg_right hAB (sq_nonneg _)),
   hv.2.1.trans (div_le_div_of_nonneg_right hAB (Nat.cast_nonneg N)),
   hv.2.2.trans (div_le_div_of_nonneg_right hAB (Nat.cast_nonneg N))⟩

/-- Bounding the box side by `7N` and the flip-strip width by `3AW` makes the slide cost
linear in `N`, rather than quadratic. -/
private theorem slideBound_le {N W M : ℕ} {A : ℝ}
    (hN : 1 ≤ (N : ℝ)) (hMW : 1 ≤ (M : ℝ) * W) (hMA : (M : ℝ) ≤ A) :
    slideBound N W M A ≤ 50000 * (N : ℝ) * A * W := by
  have hN0 : 0 < (N : ℝ) := by linarith
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans hMA
  have hbox : 6 * (N : ℝ) + 1 ≤ 7 * N := by linarith
  have hspan : 2 * (M : ℝ) * W + 1 ≤ 3 * (A * W) := by
    linarith [mul_le_mul_of_nonneg_right hMA (Nat.cast_nonneg W)]
  unfold slideBound
  calc
    _ ≤ (7 * (N : ℝ))^2 * (1000 * A * W / N) + 8 * (7 * (N : ℝ)) * (3 * (A * W)) := by
      gcongr
    _ = 49168 * (N : ℝ) * A * W := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

/-- The full slide cost, including the largest index and a factor of two, fits inside the
unnormalized error budget. -/
theorem slideBound_scale {N M : ℕ} (hM : 128 ≤ M) (hNM : N = M^50000) :
    2 * (M : ℝ)^2 * slideBound N (M^4322) M ((M : ℝ)^3000) ≤ (N : ℝ)^2 / M := by
  have hm128 : (128 : ℝ) ≤ M := by exact_mod_cast hM
  have hm : (1 : ℝ) ≤ M := by linarith
  have hNr : (N : ℝ) = (M : ℝ)^50000 := by exact_mod_cast hNM
  have hN : (1 : ℝ) ≤ N := hNr ▸ one_le_pow₀ hm
  have hW : (1 : ℝ) ≤ ((M^4322 : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact one_le_pow₀ hm
  have hA : (M : ℝ) ≤ (M : ℝ)^3000 := le_self_pow₀ hm (by decide)
  have hs := slideBound_le hN (one_le_mul_of_one_le_of_one_le hm hW) hA
  -- The constant costs only three powers of M. The remaining exponent is 7328, well below 50000.
  have hconst : (100000 : ℝ) ≤ (M : ℝ)^3 := calc
    (100000 : ℝ) ≤ (128 : ℝ)^3 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hm128 _
  have hscale : 100000 * (M : ℝ)^3 * (M : ℝ)^3000 * ((M^4322 : ℕ) : ℝ) ≤ N := calc
    _ ≤ (M : ℝ)^3 * (M : ℝ)^3 * (M : ℝ)^3000 * ((M^4322 : ℕ) : ℝ) := by gcongr
    _ = (M : ℝ)^7328 := by rw [Nat.cast_pow, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ (M : ℝ)^50000 := pow_le_pow_right₀ hm (by decide)
    _ = (N : ℝ) := hNr.symm
  apply (le_div_iff₀ (by linarith : 0 < (M : ℝ))).mpr
  calc
    _ ≤ 2 * (M : ℝ)^2 * (50000 * (N : ℝ) * (M : ℝ)^3000 * ((M^4322 : ℕ) : ℝ)) * M := by
      gcongr
    _ = (100000 * (M : ℝ)^3 * (M : ℝ)^3000 * ((M^4322 : ℕ) : ℝ)) * N := by ring
    _ ≤ (N : ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg N)

/-- The slide width covers both the one- and two-index strides. -/
private theorem scale_width {N M q : ℕ} {d : ℤ} (hM : 1 ≤ M) (hNM : N = M^50000)
    (hqM : q ≤ M^4320) (hdM : d ≤ (M : ℤ)^2) :
    1 ≤ N ∧ q * d.toNat ≤ M^4322 ∧ M^4322 ≤ N := by
  subst N
  refine ⟨one_le_pow₀ hM, ?_, pow_le_pow_right₀ hM (by decide)⟩
  have hd : d.toNat ≤ M^2 := Int.toNat_le.mpr (by exact_mod_cast hdM)
  rw [show (4322 : ℕ) = 4320 + 2 by decide, pow_add]
  exact Nat.mul_le_mul hqM hd

private theorem weighted_slideBound_scale {N M : ℕ} {C : ℝ} (hM : 128 ≤ M) (hNM : N = M^50000)
    (hC : C ≤ 2 * (M : ℝ)^2) :
    C * slideBound N (M^4322) M ((M : ℝ)^3000) ≤ (N : ℝ)^2 / M :=
  (mul_le_mul_of_nonneg_right hC (by unfold slideBound; positivity)).trans (slideBound_scale hM hNM)

/-- Pair comparison on the common grid, with no width or slide-error hypothesis. -/
theorem pair_grid_scale {N q M : ℕ} {b c : ℤ × ℤ} {p p' : Lift} {r : AddCircle (1 : ℝ)}
    {g : ℝ} (hM : 128 ≤ M) (hNM : N = M^50000) (hqM : q ≤ M^4320)
    (hp : rationalOk p) (hp' : rationalOk p')
    (hv : smoothOk N ((M : ℝ)^3000) p.sm) (hv' : smoothOk N ((M : ℝ)^3000) p'.sm)
    (hd : p.den ∣ q) (hd' : p'.den ∣ q)
    (hrad : p.rad - p'.rad = r + (g : AddCircle (1 : ℝ))) (hr : (q : ℤ) • r = 0)
    (hg : |g| ≤ (M : ℝ)^3000 / (N : ℝ)^2)
    (hbp : IsCoprime (gNorm b) (p.den : ℤ)) (hcp : IsCoprime (gNorm c) (p'.den : ℤ))
    (hbpos : 0 < gNorm b) (hcpos : 0 < gNorm c) (hb : gNorm b ≤ M) (hc : gNorm c ≤ M)
    (hprim : IsCoprime (gMult (gBar b) (gBar c)).1 (gMult (gBar b) (gBar c)).2)
    (hlow : 32 ≤ gNorm b * gNorm c) (hq : IsCoprime (q : ℤ) (gNorm b * gNorm c)) :
    ‖(∑ z ∈ iSquare (2*N), model N p b z * conj (model N p' c z)) - (gNorm b * gNorm c : ℂ) *
      (∑ w ∈ iSquare N, physical N p (gMult (gMult b (gBar c)) w) *
        conj (physical N p' (gMult (gMult c (gBar b)) w)))‖ ≤ (N : ℝ)^2 / M := by
  have hbc : gNorm b * gNorm c ≤ (M : ℤ)^2 := by
    rw [sq]; exact mul_le_mul hb hc hcpos.le (Int.natCast_nonneg M)
  obtain ⟨hN, hW, hWN⟩ := scale_width ((by decide : 1 ≤ 128).trans hM) hNM hqM hbc
  apply (pair_grid (A := (M : ℝ)^3000) hN (by positivity) hp hp' hv hv' hd hd' hrad hr hg
    hbp hcp hbpos hcpos hb hc hprim hlow hq hW hWN).trans
  apply weighted_slideBound_scale hM hNM
  have hbc' : (gNorm b : ℝ) * (gNorm c : ℝ) ≤ (M : ℝ)^2 := by exact_mod_cast hbc
  linarith only [hbc', sq_nonneg (M : ℝ)]

/-- Single model versus physical sum, with the cost of both comparisons absorbed. -/
theorem single_physical_scale {N q M : ℕ} {b : ℤ × ℤ} {p : Lift} {r : AddCircle (1 : ℝ)}
    {g : ℝ} (hM : 128 ≤ M) (hNM : N = M^50000) (hqM : q ≤ M^4320)
    (hp : rationalOk p) (hv : smoothOk N ((M : ℝ)^3000) p.sm) (hd : p.den ∣ q)
    (hrad : p.rad = r + (g : AddCircle (1 : ℝ))) (hr : (q : ℤ) • r = 0)
    (hg : |g| ≤ (M : ℝ)^3000 / (N : ℝ)^2)
    (hc : IsCoprime (gNorm b) (p.den : ℤ)) (hb : gNorm b ≤ M) (hu : IsCoprime b.1 b.2)
    (hun : 32 ≤ gNorm b) (hq : IsCoprime (q : ℤ) (gNorm b)) :
    ‖(∑ z ∈ iSquare (2*N), model N p b z) - (∑ z ∈ iSquare (2*N), physical N p z)‖ ≤
      (N : ℝ)^2 / M := by
  have hm : 1 ≤ M := (by decide : 1 ≤ 128).trans hM
  have hm' : (1 : ℤ) ≤ M := by exact_mod_cast hm
  have hb2 : gNorm b ≤ (M : ℤ)^2 := hb.trans (le_self_pow₀ hm' (by decide))
  obtain ⟨hN, hW, hWN⟩ := scale_width hm hNM hqM hb2
  apply (single_physical (A := (M : ℝ)^3000) hN (by positivity) hp hv hd hrad hr hg hc hb hu hun
    hq hW hWN).trans
  apply weighted_slideBound_scale hM hNM
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb2 : (gNorm b : ℝ) ≤ (M : ℝ)^2) (by norm_num)

end E773.Grid1
