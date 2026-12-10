import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# Elementary quantitative inverse estimates for quadratic phases on an interval

`phase x` is the usual `exp (2π i x)`. The estimates are unnormalised, with `X` an
upper bound on interval length, not a restriction on the location of the interval.

* `quadratic_inverse_log_Ico`: if `1 ≤ M`, `0 < X`, `256 M² log(2X) ≤ X` and the
  sum has norm at least `X/M`, then `0 < q ≤ 128 M²` and `|qt-a| ≤ 256 M² log(2X)/X²`.
* `quadratic_inverse_Ico`: with `256 M⁴ ≤ X`, the error can instead be bounded by
  `256 M⁴/X²`, removing the logarithm. `quadratic_inverse_log_circle` is the
  version for chirps with coefficients on `AddCircle 1`.
* `bilinear_rational_bound`, `bilinear_form_rational_bound`, `bilinear_form_inverse_log`:
  the rational operator bound and inverse for `e(θxy)` with arbitrary complex ℓ² inputs.

Both inverses use Dirichlet approximation of `2*t` and one exact differencing step.
For the log-free version one counts near-integral frequencies at a single cutoff;
for the sharper version one sums over all frequency cells using the harmonic bound.
-/

namespace WeylSlice9

open Finset
open scoped ComplexConjugate Classical

noncomputable section

/-- `exp (2π i x)`, using Mathlib's Fourier character. -/
def phase (x : ℝ) : ℂ := Real.fourierChar x

@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Circle.norm_coe _

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, AddChar.map_add_eq_mul]

lemma phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma phase_sub (x y : ℝ) : phase (x - y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

@[simp] lemma phase_intCast (z : ℤ) : phase (z : ℝ) = 1 := by
  simp [phase, Real.fourierChar_apply', Circle.exp_two_pi_mul_int]

lemma phase_nat_mul (n : ℕ) (x : ℝ) : phase (n * x) = phase x ^ n := by
  simp [phase, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

/-- Distance to the closest integer. -/
def intDist (x : ℝ) : ℝ := |x - round x|

/-- Jordan's inequality for the Fourier character, with distance taken modulo one. -/
lemma four_mul_intDist_le (x : ℝ) : 4 * intDist x ≤ ‖phase x - 1‖ := by
  let u : ℝ := x - round x
  have hu : |u| ≤ 1 / 2 := abs_sub_round x
  have hp : phase x = phase u := by rw [show x = u + round x by simp [u], phase_add]; simp [u]
  rw [hp]
  change 4 * |u| ≤ ‖Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) - 1‖
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  have h := Real.le_sin_mul (show 0 ≤ 2 * |u| by positivity) (show 2 * |u| ≤ 1 by linarith)
  rw [show Real.pi / 2 * (2 * |u|) = |Real.pi * u| by rw [abs_mul, abs_of_pos Real.pi_pos]; ring,
    ← Real.abs_sin_eq_sin_abs_of_abs_le_pi] at h
  · linarith
  · rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hu Real.pi_pos.le]

/-- Geometric sums, with no exception at integral frequencies in this multiplicative form. -/
lemma norm_linear_sum_mul_intDist_le (x : ℝ) (L : ℕ) :
    ‖∑ n ∈ range L, phase (n * x)‖ * (2 * intDist x) ≤ 1 := by
  simp_rw [phase_nat_mul]
  have he := congrArg norm (geom_sum_mul (phase x) L)
  rw [norm_mul] at he
  have hb : ‖phase x ^ L - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by simp; norm_num)
  nlinarith [mul_le_mul_of_nonneg_left (four_mul_intDist_le x)
    (norm_nonneg (∑ n ∈ range L, phase x ^ n))]

lemma norm_linear_sum_le_length (x : ℝ) (L : ℕ) :
    ‖∑ n ∈ range L, phase (n * x)‖ ≤ L := by
  simpa using norm_sum_le (range L) (fun n : ℕ => phase (n * x))

/-- An exact triangle expansion. The real part is outside each autocorrelation,
so that this also works for arbitrary weights. -/
lemma norm_sum_sq_add_diagonal (f : ℕ → ℂ) (L : ℕ) :
    ‖∑ n ∈ range L, f n‖ ^ 2 + (∑ n ∈ range L, ‖f n‖ ^ 2) =
      2 * ∑ h ∈ range L, ∑ n ∈ range (L-h), (f (n+h) * conj (f n)).re := by
  have hrow : ‖∑ n ∈ range L, f n‖ ^ 2 + (∑ n ∈ range L, ‖f n‖ ^ 2) =
      2 * ∑ i ∈ range L, ∑ j ∈ range (i+1), (f i * conj (f j)).re := by
    induction L with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ (f := fun n => ‖f n‖^2), sum_range_succ (n := k)
        (f := fun i => ∑ j ∈ range (i+1), (f i * conj (f j)).re), sum_range_succ]
      rw [add_comm (∑ n ∈ range k, f n) _, Complex.sq_norm, Complex.normSq_add,
        ← Complex.sq_norm, ← Complex.sq_norm, map_sum, mul_sum, Complex.re_sum,
        Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
      linarith
  rw [hrow, ← sum_range_diag_flip L (fun h n => (f (n+h) * conj (f n)).re)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ h ∈ range (i+1), (f i * conj (f (i-h))).re := by
      simpa using (sum_range_reflect (fun n => (f i * conj (f n)).re) (i+1)).symm
    _ = _ := sum_congr rfl fun h hh => by rw [Nat.sub_add_cancel (by simpa using mem_range.mp hh : h ≤ i)]

/-- The positive-lag differencing bound, keeping a complex sum at each lag. -/
lemma norm_sum_sq_le_twice_lags (f : ℕ → ℂ) (L : ℕ) :
    ‖∑ n ∈ range L, f n‖ ^ 2 ≤
      2 * ∑ h ∈ range L, (∑ n ∈ range (L-h), f (n+h) * conj (f n)).re := by
  simp_rw [Complex.re_sum]
  linarith [norm_sum_sq_add_diagonal f L,
    sum_nonneg (s := range L) (fun n _ => sq_nonneg ‖f n‖)]

/-- Shifts `0 ≤ h < X` whose linear frequency is close to an integer. -/
def resonances (X : ℕ) (θ δ : ℝ) : Finset ℕ :=
  (range X).filter (fun h : ℕ => intDist (h * θ) ≤ δ)

/-- A reduced fraction separates equal residuals in each block of its denominator. -/
private lemma div_residual_injective (r : ℚ) (b : ℕ → ℤ) :
    Function.Injective (fun h : ℕ => (h / r.den, r.num * h - r.den * b h)) := by
  intro i j hij
  have hdiv : i / r.den = j / r.den := congrArg Prod.fst hij
  have hres : r.num * i - r.den * b i = r.num * j - r.den * b j := congrArg Prod.snd hij
  have hdvd : (r.den : ℤ) ∣ r.num * ((j : ℤ) - i) := ⟨b j - b i, by linarith only [hres]⟩
  have hm : (i : ℤ) ≡ j [ZMOD r.den] := Int.modEq_of_dvd (r.isCoprime_num_den.symm.dvd_of_dvd_mul_left hdvd)
  have hmod : i % r.den = j % r.den := by
    apply Int.natCast_inj.mp
    simpa only [Int.ModEq, Int.natCast_emod] using hm
  calc
    i = i % r.den + r.den * (i / r.den) := (Nat.mod_add_div ..).symm
    _ = j := by rw [hmod, hdiv, Nat.mod_add_div]

/-- Count resonances using a reduced rational `r` approximating the frequency `θ`.
The integer residual `r.num*h - r.den*round(h*θ)` lies in a short interval, and it
and `h / r.den` together determine `h`. This estimate includes the zero shift. -/
theorem card_resonances_le (X : ℕ) (θ δ : ℝ) (r : ℚ) (hδ : 0 ≤ δ)
    (happrox : |(r.den : ℝ) * θ - r.num| * X ≤ 1) :
    ((resonances X θ δ).card : ℝ) ≤ (X / (r.den : ℝ) + 1) * (2 * r.den * δ + 3) := by
  let b (h : ℕ) := round ((h : ℝ) * θ)
  let f (h : ℕ) := (h / r.den, r.num * h - r.den * b h)
  let R : ℤ := ⌊(r.den : ℝ) * δ + 1⌋
  have hR : 0 ≤ R := Int.floor_nonneg.mpr (by positivity)
  have hmap : Set.MapsTo f (resonances X θ δ : Set ℕ)
      (range (X / r.den + 1) ×ˢ Icc (-R) R : Finset (ℕ × ℤ)) := by
    intro h hh
    obtain ⟨hh₁,hh₂⟩ := mem_filter.mp hh
    have hhX := (mem_range.mp hh₁).le
    have hcast : (h : ℝ) ≤ X := by exact_mod_cast hhX
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hhX)), ?_⟩
    have he : |(r.num : ℝ) * h - r.den * (b h : ℝ)| ≤ r.den * δ + 1 := calc
      _ = |-(r.den * θ - r.num) * h + r.den * ((h : ℝ) * θ - b h)| := by congr 1; ring
      _ ≤ |-(r.den * θ - r.num) * h| + |r.den * ((h : ℝ) * θ - b h)| := abs_add_le ..
      _ = |(r.den : ℝ) * θ - r.num| * h + r.den * intDist ((h : ℝ) * θ) := by
        simp only [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), intDist, b]
      _ ≤ 1 + r.den * δ := add_le_add
        ((mul_le_mul_of_nonneg_left hcast (abs_nonneg _)).trans happrox)
        (mul_le_mul_of_nonneg_left hh₂ (by positivity))
      _ = _ := add_comm ..
    have he' : |(f h).2| ≤ R := Int.le_floor.mpr (by simpa [f] using he)
    exact mem_Icc.mpr (abs_le.mp he')
  have hc := card_le_card_of_injOn f hmap (div_residual_injective r b).injOn
  rw [card_product, card_range, Int.card_Icc] at hc
  have hc' : ((resonances X θ δ).card : ℝ) ≤ ((X / r.den : ℕ) + 1 : ℕ) * ((R+1- -R).toNat : ℝ) := by
    exact_mod_cast hc
  have hk : (((R+1- -R).toNat : ℕ) : ℝ) = (R : ℝ) + 1 - -R := by
    have ht : (↑(R+1- -R).toNat : ℤ) = R + 1 - -R := Int.toNat_of_nonneg (by omega)
    exact_mod_cast ht
  push_cast at hc'
  rw [hk] at hc'
  apply hc'.trans
  apply mul_le_mul (add_le_add_left (Nat.cast_div_le (m := X) (n := r.den)) 1) _ (by linarith [show (0 : ℝ) ≤ R by exact_mod_cast hR]) (by positivity)
  linarith [Int.floor_le ((r.den : ℝ) * δ + 1)]

/-- A common bound for linear sums at successive frequencies. It permits varying the
length separately at every lag (needed at the two ends of a differenced interval). -/
theorem linear_sum_budget {L X : ℕ} (hLX : L ≤ X) (K : ℕ → ℕ) (hK : ∀ h, K h ≤ X)
    (θ H : ℝ) (hH : 0 < H) :
    (∑ h ∈ range L, ‖∑ n ∈ range (K h), phase (n * (h * θ))‖) ≤
      (resonances X θ (1/H)).card * (X : ℝ) + X * H / 2 := by
  calc
    _ ≤ ∑ h ∈ range X, ‖∑ n ∈ range (K h), phase (n * (h * θ))‖ :=
      sum_le_sum_of_subset_of_nonneg (range_mono hLX) (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ h ∈ range X, ((if intDist (h * θ) ≤ 1/H then (X : ℝ) else 0) + H/2) := by
      apply sum_le_sum
      intro h _
      split_ifs with hc
      · have h₁ := norm_linear_sum_le_length (h * θ) (K h)
        have h₂ : (K h : ℝ) ≤ X := by exact_mod_cast hK h
        linarith
      · rw [zero_add]
        have hu := lt_of_not_ge hc
        have hd := (one_div_pos.mpr hH).trans hu
        have hb := norm_linear_sum_mul_intDist_le (h * θ) (K h)
        calc
          _ ≤ 1 / (2 * intDist (h * θ)) := (le_div_iff₀ (by positivity)).mpr hb
          _ ≤ H / 2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by
            linarith [(div_le_iff₀ hH).mp hu.le])
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [resonances]; ring

/-- A translated quadratic exponential sum. For integral `s` this is the sum on
`[s, s+L)`; in fact the estimates are uniform in arbitrary real `s` and `l`. -/
def quadSum (t l s : ℝ) (L : ℕ) : ℂ :=
  ∑ n ∈ range L, phase (t * (s + n)^2 + l * (s + n))

/-- Weyl differencing with the natural overlap length `L-h` at every lag. -/
theorem quadSum_sq_le_lags (L : ℕ) (t l s : ℝ) :
    ‖quadSum t l s L‖^2 ≤ 2 * ∑ h ∈ range L, ‖∑ n ∈ range (L-h), phase (n * (h * (2*t)))‖ := by
  let f (n : ℕ) := phase (t * (s + n)^2 + l * (s+n))
  have hdiff (h n : ℕ) : f (n+h) * conj (f n) =
      phase (t * h^2 + 2*t*s*h + l*h) * phase (n * (h * (2*t))) := by
    unfold f
    rw [← phase_sub, ← phase_add]
    congr 1
    push_cast
    ring
  have hlag (h : ℕ) : (∑ n ∈ range (L-h), f (n+h) * conj (f n)).re ≤
      ‖∑ n ∈ range (L-h), phase (n * (h * (2*t)))‖ := by
    apply (Complex.re_le_norm _).trans_eq
    simp only [hdiff, ← mul_sum, norm_mul, norm_phase, one_mul]
  calc
    _ ≤ 2 * ∑ h ∈ range L, (∑ n ∈ range (L-h), f (n+h) * conj (f n)).re := norm_sum_sq_le_twice_lags f L
    _ ≤ 2 * ∑ h ∈ range L, ‖∑ n ∈ range (L-h), phase (n * (h * (2*t)))‖ := by
      gcongr with h; exact hlag h

/-- One differencing step and a single cutoff at frequency distance `1/H`. -/
theorem quadSum_sq_le {L X : ℕ} (hLX : L ≤ X) (t l s H : ℝ) (hH : 0 < H) :
    ‖quadSum t l s L‖^2 ≤ 2 * (resonances X (2*t) (1/H)).card * (X : ℝ) + X * H := by
  apply (quadSum_sq_le_lags L t l s).trans
  linarith only [linear_sum_budget hLX (fun h => L-h) (fun h => (Nat.sub_le ..).trans hLX) (2*t) H hH]

private lemma abs_den_mul_sub_num (θ : ℝ) (r : ℚ) :
    |(r.den : ℝ) * θ - r.num| = |θ - (r : ℝ)| * r.den := by
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  calc
    _ = |(θ - (r : ℝ)) * r.den| := by rw [Rat.cast_def, sub_mul, div_mul_cancel₀ _ hq.ne', mul_comm θ]
    _ = _ := by rw [abs_mul, abs_of_pos hq]

/-- Reduced Dirichlet approximation with a real denominator cutoff. -/
lemma dirichlet_at (θ R : ℝ) (hR : 1 ≤ R) :
    ∃ r : ℚ, (r.den : ℝ) ≤ R ∧ |(r.den : ℝ) * θ - r.num| ≤ 1 / R := by
  have hR₀ : 0 < R := by linarith
  obtain ⟨r, hr, hqR⟩ := Real.exists_rat_abs_sub_le_and_den_le θ (Nat.floor_pos.mpr hR)
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  refine ⟨r, (show (r.den : ℝ) ≤ ⌊R⌋₊ by exact_mod_cast hqR).trans (Nat.floor_le hR₀.le), ?_⟩
  rw [← div_div] at hr
  rw [abs_den_mul_sub_num]
  calc
    _ ≤ 1 / ((⌊R⌋₊ : ℝ) + 1) := (le_div_iff₀ hq).mp hr
    _ ≤ 1 / R := one_div_le_one_div_of_le hR₀ (Nat.lt_floor_add_one _).le

/-- Inverse for a dense return set at resolution `1/H`. Dirichlet is applied at
`⌊H²/16⌋`, not merely at the length of the interval. -/
theorem rat_of_many_resonances {X : ℕ} (hX : 0 < X) (θ H : ℝ) (hH : 16 ≤ H)
    (hHX : 16 * (X : ℝ) ≤ H^2) (hmany : H ≤ (resonances X θ (1/H)).card) :
    ∃ r : ℚ, (r.den : ℝ) ≤ 16 * X / H ∧ |(r.den : ℝ)*θ - r.num| ≤ 16 / H^2 := by
  have hH₀ : 0 < H := by linarith
  have hXR : (X : ℝ) ≤ H^2 / 16 := by linarith
  obtain ⟨r, hrQ', herr⟩ := dirichlet_at θ (H^2 / 16) ((show (1 : ℝ) ≤ X by exact_mod_cast hX).trans hXR)
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hres := hmany.trans (card_resonances_le X θ (1/H) r (by positivity)
    ((mul_le_mul_of_nonneg_left hXR (abs_nonneg _)).trans ((le_div_iff₀ (by positivity)).mp herr)))
  refine ⟨r, ?_, herr.trans_eq (by field_simp)⟩
  by_contra! hlarge
  have h1 : 2 * X / H ≤ H / 8 := (div_le_iff₀ hH₀).mpr (by nlinarith only [hHX])
  have h2 : 3 * X / (r.den : ℝ) ≤ 3 * H / 16 := (div_le_iff₀ hq).mpr (by
    linarith only [(div_lt_iff₀ hH₀).mp hlarge])
  have h3 : 2 * r.den / H ≤ H / 8 := (div_le_iff₀ hH₀).mpr (by nlinarith only [hrQ'])
  have he : ((X : ℝ) / r.den + 1) * (2 * r.den * (1/H) + 3) =
      2*X/H + 3*X/r.den + 2*r.den/H + 3 := by field_simp; ring
  rw [he] at hres
  linarith only [hres, h1, h2, h3, hH]

/-- Common inverse for any square estimate with the above cutoff budget. -/
theorem rat_of_large_budget {X : ℕ} {M θ : ℝ} (hM : 1 ≤ M) (hX : 256 * M^4 ≤ X)
    (hbudget : ∀ H : ℝ, 0 < H → ((X : ℝ)/M)^2 ≤
      2 * (resonances X θ (1/H)).card * (X : ℝ) + X * H) :
    ∃ r : ℚ, (r.den : ℝ) ≤ 64 * M^2 ∧ |(r.den : ℝ)*θ - r.num| ≤ 256 * M^4 / X^2 := by
  have hM₀ : 0 < M := by linarith
  have hX₀ : (0 : ℝ) < X := (by positivity : 0 < 256 * M^4).trans_le hX
  let H := (X : ℝ) / (4 * M^2)
  have hH₀ : 0 < H := by dsimp [H]; positivity
  have hH : 16 ≤ H := (le_div_iff₀ (by positivity)).mpr (by
    nlinarith [one_le_pow₀ hM (n := 2), sq_nonneg (M^2-1)])
  have hHX : 16 * (X : ℝ) ≤ H^2 := by
    dsimp [H]
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hX hX₀.le]
  have hlarge := hbudget H hH₀
  have he : ((X : ℝ)/M)^2 = 4 * X * H := by dsimp [H]; field_simp
  rw [he] at hlarge
  have hmany : H ≤ (resonances X θ (1/H)).card := by
    by_contra! hh
    nlinarith only [hlarge, mul_lt_mul_of_pos_right hh hX₀, mul_nonneg hH₀.le hX₀.le]
  obtain ⟨r, hden, herr⟩ := rat_of_many_resonances (Nat.cast_pos.mp hX₀) θ H hH hHX hmany
  refine ⟨r, hden.trans_eq ?_, herr.trans_eq ?_⟩ <;> dsimp [H] <;> field_simp <;> ring

/-- **Quadratic inverse theorem on translated intervals.** No logarithmic loss.
The conclusion is an estimate on `q*t - a` (not just on `t - a/q`). -/
theorem quadratic_inverse {L X : ℕ} (hLX : L ≤ X) (t l s M : ℝ)
    (hM : 1 ≤ M) (hX : 256 * M^4 ≤ X) (hlarge : (X : ℝ)/M ≤ ‖quadSum t l s L‖) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ (q : ℝ) ≤ 128 * M^2 ∧ |(q : ℝ)*t - a| ≤ 256 * M^4 / X^2 := by
  have hM₀ : 0 < M := by linarith
  obtain ⟨r, hden, herr⟩ := rat_of_large_budget hM hX (θ := 2*t) (fun H hH =>
    (pow_le_pow_left₀ (by positivity) hlarge 2).trans (quadSum_sq_le hLX t l s H hH))
  refine ⟨2 * r.den, r.num, Nat.mul_pos (by decide) r.den_pos, ?_, ?_⟩
  · push_cast; linarith
  · convert herr using 2
    push_cast
    ring

/-- Integer-interval interface; neither endpoint has a size restriction. -/
theorem quadratic_inverse_Ico {X : ℕ} (u v : ℤ) (t l M : ℝ) (hM : 1 ≤ M)
    (hX : 256 * M^4 ≤ X) (hI : (Ico u v).card ≤ X)
    (hlarge : (X : ℝ)/M ≤ ‖∑ n ∈ Ico u v, phase (t * n^2 + l*n)‖) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ (q : ℝ) ≤ 128 * M^2 ∧ |(q : ℝ)*t - a| ≤ 256 * M^4 / X^2 := by
  rw [Int.card_Ico] at hI
  apply quadratic_inverse hI t l u M hM hX
  simpa [quadSum, Int.Ico_eq_finset_map] using hlarge

/-- One output coordinate of the translated rectangular matrix with entries
`e (θ * (u+x) * (v+y))`. The input `f` is arbitrary, not assumed bounded. -/
def bilinearRow (θ u v : ℝ) (L : ℕ) (f : ℕ → ℂ) (x : ℕ) : ℂ :=
  ∑ y ∈ range L, f y * phase (θ * (u+x) * (v+y))

private lemma lag_prod_norm_le (f : ℕ → ℂ) (L h : ℕ) :
    (∑ n ∈ range (L-h), ‖f (n+h)‖ * ‖f n‖) ≤ ∑ n ∈ range L, ‖f n‖^2 := by
  have h0 : (∑ n ∈ range (L-h), ‖f n‖^2) ≤ ∑ n ∈ range L, ‖f n‖^2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) (fun _ _ _ => sq_nonneg _)
  have h1 : (∑ n ∈ range (L-h), ‖f (n+h)‖^2) ≤ ∑ n ∈ range L, ‖f n‖^2 := calc
    _ = ∑ n ∈ Ico h L, ‖f n‖^2 := by rw [sum_Ico_eq_sum_range]; simp only [Nat.add_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_Ico.mp hn).2)
      (fun _ _ _ => sq_nonneg _)
  have ha : (∑ n ∈ range (L-h), 2 * (‖f (n+h)‖ * ‖f n‖)) ≤
      ∑ n ∈ range (L-h), (‖f (n+h)‖^2 + ‖f n‖^2) := by
    apply sum_le_sum; intro n _; nlinarith [sq_nonneg (‖f (n+h)‖ - ‖f n‖)]
  rw [← mul_sum, sum_add_distrib] at ha
  linarith

/-- Squared ℓ² operator estimate in terms of the successive linear sums. Both
matrix dimensions and both translations are independent. -/
theorem bilinear_energy_le_lags (θ u v : ℝ) (K L : ℕ) (f : ℕ → ℂ) :
    (∑ x ∈ range K, ‖bilinearRow θ u v L f x‖^2) ≤
      (2 * ∑ h ∈ range L, ‖∑ x ∈ range K, phase (x * (h * θ))‖) * ∑ n ∈ range L, ‖f n‖^2 := by
  let F (x n : ℕ) := f n * phase (θ * (u+x) * (v+n))
  let c (h n : ℕ) := f (n+h) * conj (f n) * phase (u * (h * θ))
  let k (h : ℕ) := ∑ x ∈ range K, phase (x * (h * θ))
  have hd (x n h : ℕ) : F x (n+h) * conj (F x n) = c h n * phase (x * (h * θ)) := by
    have hp : phase (θ * (u+x) * (v + ((n+h : ℕ) : ℝ))) * conj (phase (θ * (u+x) * (v+n))) =
        phase (u * (h*θ)) * phase (x * (h*θ)) := by
      rw [← phase_sub, ← phase_add]; congr 1; push_cast; ring
    simp only [F, c, map_mul]
    linear_combination (norm := ring_nf) f (n+h) * conj (f n) * hp
  have hline (h : ℕ) : (∑ n ∈ range (L-h), (c h n * k h).re) ≤
      ‖k h‖ * (∑ n ∈ range L, ‖f n‖^2) := calc
    _ ≤ ∑ n ∈ range (L-h), (‖f (n+h)‖ * ‖f n‖) * ‖k h‖ := by
      exact sum_le_sum fun n _ => (Complex.re_le_norm _).trans_eq (by simp [c])
    _ = (∑ n ∈ range (L-h), ‖f (n+h)‖ * ‖f n‖) * ‖k h‖ := (sum_mul ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right (lag_prod_norm_le f L h) (norm_nonneg _)).trans_eq (mul_comm ..)
  calc
    _ ≤ ∑ x ∈ range K, 2 * ∑ h ∈ range L, (∑ n ∈ range (L-h), F x (n+h) * conj (F x n)).re :=
      sum_le_sum fun x _ => norm_sum_sq_le_twice_lags (F x) L
    _ = 2 * ∑ h ∈ range L, ∑ n ∈ range (L-h), (c h n * k h).re := by
      rw [← mul_sum]
      congr 1
      simp only [k, hd, mul_sum, Complex.re_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ 2 * ∑ h ∈ range L, ‖k h‖ * (∑ n ∈ range L, ‖f n‖^2) := by
      gcongr with h; exact hline h
    _ = _ := by rw [← sum_mul, mul_assoc]

/-- A log-free one-cutoff bound for the squared matrix norm. -/
theorem bilinear_energy_le {K L X : ℕ} (hK : K ≤ X) (hL : L ≤ X) (θ u v H : ℝ)
    (hH : 0 < H) (f : ℕ → ℂ) :
    (∑ x ∈ range K, ‖bilinearRow θ u v L f x‖^2) ≤
      (2 * (resonances X θ (1/H)).card * (X : ℝ) + X * H) * ∑ y ∈ range L, ‖f y‖^2 := by
  apply (bilinear_energy_le_lags θ u v K L f).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [linear_sum_budget hL (fun _ => K) (fun _ => hK) θ H hH]

/-- A large output/input ℓ² ratio forces a small denominator at precision `X⁻²`.
The positivity hypothesis only rules out the zero input. -/
theorem bilinear_inverse {K L X : ℕ} (hK : K ≤ X) (hL : L ≤ X) (θ u v M : ℝ)
    (hM : 1 ≤ M) (hX : 256 * M^4 ≤ X) (f : ℕ → ℂ) (hf : 0 < ∑ y ∈ range L, ‖f y‖^2)
    (hlarge : ((X : ℝ)/M)^2 * (∑ y ∈ range L, ‖f y‖^2) ≤ ∑ x ∈ range K, ‖bilinearRow θ u v L f x‖^2) :
    ∃ r : ℚ, (r.den : ℝ) ≤ 64 * M^2 ∧ |(r.den : ℝ)*θ - r.num| ≤ 256 * M^4 / X^2 := by
  apply rat_of_large_budget hM hX
  intro H hH
  exact (mul_le_mul_iff_left₀ hf).mp (hlarge.trans (bilinear_energy_le hK hL θ u v H hH f))

/-! ### The harmonic bound for an arbitrary reduced rational approximant

In a block of `q` consecutive lags, sort the signed distances `hθ-round(hθ)` into
cells of width `1/q`. Each cell has at most four points: its signed integer residual
is determined by its residue modulo 4. This gives the usual `q log q` estimate.
-/

private def cell (q : ℕ) (x : ℝ) : ℤ := round ((q : ℝ) * (x - round x))

private lemma abs_cell_le (q : ℕ) (x : ℝ) :
    |(cell q x : ℝ)| ≤ q * intDist x + 1/2 := by
  have h₁ : |(q : ℝ) * (x-round x) - cell q x| ≤ 1/2 := abs_sub_round _
  have h₂ := abs_sub_le (cell q x : ℝ) (q * (x - round x)) (0 : ℝ)
  rw [sub_zero, sub_zero, abs_sub_comm (cell q x : ℝ), abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at h₂
  dsimp [intDist]; linarith

private lemma cell_mem (q : ℕ) (hq : 0 < q) (x : ℝ) : cell q x ∈ Icc (-q : ℤ) q := by
  have h := abs_cell_le q x
  have hh := mul_le_mul_of_nonneg_left (abs_sub_round x) (Nat.cast_nonneg (α := ℝ) q)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ha : |(cell q x : ℝ)| ≤ (q : ℝ) := by dsimp [intDist] at h; linarith
  exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast ha : |cell q x| ≤ (q : ℤ)))

private def cellWeight (X q : ℕ) (j : ℤ) : ℝ := if j = 0 then X else q / |(j : ℝ)|

private lemma cellWeight_nonneg (X q : ℕ) (j : ℤ) : 0 ≤ cellWeight X q j := by
  unfold cellWeight; split <;> positivity

private lemma norm_linear_sum_le_cell {K X : ℕ} (hK : K ≤ X) (q : ℕ) (x : ℝ) :
    ‖∑ n ∈ range K, phase (n * x)‖ ≤ cellWeight X q (cell q x) := by
  unfold cellWeight
  split_ifs with hj
  · exact (norm_linear_sum_le_length x K).trans (by exact_mod_cast hK)
  · have hj' : (1 : ℝ) ≤ |(cell q x : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    apply (le_div_iff₀ (by linarith : 0 < |(cell q x : ℝ)|)).mpr
    have ha : |(cell q x : ℝ)| ≤ (2 * intDist x) * q := by linarith [abs_cell_le q x]
    calc
      _ ≤ ‖∑ n ∈ range K, phase (n * x)‖ * ((2 * intDist x) * q) := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; simpa using mul_le_mul_of_nonneg_right (norm_linear_sum_mul_intDist_le x K) (Nat.cast_nonneg (α := ℝ) q)

private def residual (r : ℚ) (θ : ℝ) (h : ℕ) : ℤ :=
  r.num * h - r.den * round ((h : ℝ) * θ)

private def cellAddress (r : ℚ) (θ : ℝ) (h : ℕ) : ℕ × ℤ × ℤ :=
  (h / r.den, cell r.den (h * θ), residual r θ h % 4)

private lemma abs_sub_le_of_div_eq {i j q : ℕ} (hq : 0 < q) (hd : i/q = j/q) :
    |(i : ℝ) - j| ≤ (q : ℝ) := by
  have hi := Nat.mod_add_div i q
  rw [hd] at hi
  have hj := Nat.mod_add_div j q
  have hi' := Nat.mod_lt i hq
  have hj' := Nat.mod_lt j hq
  exact_mod_cast (show |(i : ℤ) - j| ≤ (q : ℤ) by rw [abs_le]; omega)

private lemma cellAddress_injective (r : ℚ) (θ : ℝ)
    (ha : |(r.den : ℝ) * θ - r.num| * r.den ≤ 1) : Function.Injective (cellAddress r θ) := by
  intro i j hij
  have hd : i / r.den = j / r.den := congrArg Prod.fst hij
  have hs : cell r.den (i * θ) = cell r.den (j * θ) := congrArg (fun p => p.2.1) hij
  have hm : residual r θ i % 4 = residual r θ j % 4 := congrArg (fun p => p.2.2) hij
  let d (n : ℕ) := (r.den : ℝ) * (n * θ - round (n * θ))
  have hi : |d i - cell r.den (i * θ)| ≤ 1/2 := abs_sub_round _
  have hj : |d j - cell r.den (j * θ)| ≤ 1/2 := abs_sub_round _
  rw [hs, abs_le] at hi
  rw [abs_le] at hj
  have hds : |d i - d j| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hde : |((r.den : ℝ) * θ - r.num) * ((i : ℝ) - j)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le_of_div_eq r.den_pos hd) (abs_nonneg _)).trans ha
  have he : ((residual r θ i - residual r θ j : ℤ) : ℝ) =
      (d i - d j) - ((r.den : ℝ)*θ - r.num) * ((i : ℝ) - j) := by simp [residual, d]; ring
  have hr : |((residual r θ i - residual r θ j : ℤ) : ℝ)| ≤ 2 := by
    rw [he]
    exact (show |(d i - d j) - ((r.den : ℝ)*θ - r.num) * ((i : ℝ) - j)| ≤
        |d i - d j| + |((r.den : ℝ)*θ - r.num) * ((i : ℝ) - j)| by
      simpa using norm_sub_le (d i - d j) (((r.den : ℝ)*θ - r.num) * ((i : ℝ) - j))).trans (by linarith)
  have hr' : |residual r θ i - residual r θ j| ≤ (2 : ℤ) := by exact_mod_cast hr
  have hre : residual r θ i = residual r θ j := by rw [abs_le] at hr'; omega
  exact div_residual_injective r (fun h => round ((h : ℝ) * θ)) (Prod.ext hd hre)

private lemma sum_cellWeight (X q : ℕ) :
    ∑ j ∈ Icc (-q : ℤ) q, cellWeight X q j = (X : ℝ) + 2 * q * (harmonic q : ℝ) := by
  have heven : Function.Even (cellWeight X q) := by intro j; simp [cellWeight]
  rw [sum_Icc_of_even_eq_range heven, sum_range_succ']
  have hh : (∑ k ∈ range q, cellWeight X q ((k+1 : ℕ) : ℤ)) = q * (harmonic q : ℝ) := by
    simp [cellWeight, harmonic, mul_sum, div_eq_mul_inv]
    apply sum_congr rfl
    intro k _
    rw [if_neg (by omega), abs_of_nonneg (by positivity)]
  rw [hh]
  simp [cellWeight]; ring

/-- Conversion from a reduced-fraction error to the multiplicative hypothesis used below. -/
lemma rational_error_iff (θ : ℝ) (r : ℚ) :
    |(r.den : ℝ)*θ-r.num| * r.den ≤ 1 ↔ |θ - (r : ℝ)| ≤ 1 / (r.den : ℝ)^2 := by
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  rw [abs_den_mul_sub_num, le_div_iff₀ (by positivity), sq, mul_assoc]

/-- Explicit rational Weyl row-sum bound. `K h` may be any integer length at most
`X` for each lag. The hypothesis is the usual `|θ - r| ≤ 1 / r.den²`, in
multiplicative form. -/
theorem linear_sum_rational_bound {L X : ℕ} (hL : L ≤ X) (K : ℕ → ℕ) (hK : ∀ h, K h ≤ X)
    (θ : ℝ) (r : ℚ) (ha : |(r.den : ℝ) * θ - r.num| * r.den ≤ 1) :
    (∑ h ∈ range L, ‖∑ n ∈ range (K h), phase (n * (h * θ))‖) ≤
      4 * ((X : ℝ)/r.den + 1) * (X + 2*r.den*(1 + Real.log r.den)) := by
  let T := range (X/r.den + 1) ×ˢ (Icc (-r.den : ℤ) r.den ×ˢ Ico (0 : ℤ) 4)
  let w (p : ℕ × ℤ × ℤ) := cellWeight X r.den p.2.1
  have hmaps : (range L).image (cellAddress r θ) ⊆ T := by
    intro p hp
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hp
    have hhX := (mem_range.mp hh).le.trans hL
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hhX)),
      mem_product.mpr ⟨cell_mem _ r.den_pos _, ?_⟩⟩
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hq₁ : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hlog := Real.log_nonneg hq₁
  calc
    _ ≤ ∑ h ∈ range L, w (cellAddress r θ h) := sum_le_sum fun h _ => norm_linear_sum_le_cell (hK h) ..
    _ = ∑ p ∈ (range L).image (cellAddress r θ), w p := (sum_image (cellAddress_injective r θ ha).injOn).symm
    _ ≤ ∑ p ∈ T, w p := sum_le_sum_of_subset_of_nonneg hmaps (fun p _ _ => cellWeight_nonneg ..)
    _ = (((X/r.den : ℕ) : ℝ) + 1) * (4 * (X + 2*r.den*(harmonic r.den : ℝ))) := by
      simp [T, w, sum_product, ← mul_sum, nsmul_eq_mul, sum_cellWeight]
    _ ≤ _ := by
      rw [show 4 * ((X : ℝ)/r.den + 1) * (X + 2*r.den*(1 + Real.log r.den)) =
        ((X : ℝ)/r.den + 1) * (4 * (X + 2*r.den*(1 + Real.log r.den))) by ring]
      have hh : (0 : ℝ) ≤ harmonic r.den := by simp [harmonic]; positivity
      gcongr
      · exact Nat.cast_div_le
      · exact harmonic_le_one_add_log _

/-- The standard rational quadratic Weyl bound on arbitrary subintervals. -/
theorem quadSum_rational_bound {L X : ℕ} (hL : L ≤ X) (t l s : ℝ) (r : ℚ)
    (ha : |(r.den : ℝ) * (2*t) - r.num| * r.den ≤ 1) :
    ‖quadSum t l s L‖^2 ≤ 8 * ((X : ℝ)/r.den + 1) * (X + 2*r.den*(1 + Real.log r.den)) := by
  apply (quadSum_sq_le_lags L t l s).trans
  linarith only [linear_sum_rational_bound hL (fun h => L-h) (fun h => (Nat.sub_le ..).trans hL) (2*t) r ha]

/-- The standard rational **squared matrix norm** bound for `e(θxy)`, on
independently translated rectangles. No bound on the entries of `f` is required. -/
theorem bilinear_rational_bound {K L X : ℕ} (hK : K ≤ X) (hL : L ≤ X)
    (θ u v : ℝ) (r : ℚ) (ha : |(r.den : ℝ) * θ - r.num| * r.den ≤ 1) (f : ℕ → ℂ) :
    (∑ x ∈ range K, ‖bilinearRow θ u v L f x‖^2) ≤
      (8 * ((X : ℝ)/r.den + 1) * (X + 2*r.den*(1 + Real.log r.den))) * ∑ y ∈ range L, ‖f y‖^2 := by
  apply (bilinear_energy_le_lags θ u v K L f).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [linear_sum_rational_bound hL (fun _ => K) (fun _ => hK) θ r ha]

/-- Sharp-scale inverse for either application of the rational Weyl bound. -/
theorem rat_of_large_rational_bound {X : ℕ} (hX : 0 < X) (M θ : ℝ) (hM : 1 ≤ M)
    (hsize : 256 * M^2 * Real.log (2 * X) ≤ X)
    (hbudget : ∀ r : ℚ, |(r.den : ℝ) * θ - r.num| * r.den ≤ 1 →
      ((X : ℝ)/M)^2 ≤ 8 * (X / (r.den : ℝ) + 1) * (X + 2*r.den*(1 + Real.log r.den))) :
    ∃ r : ℚ, (r.den : ℝ) ≤ 64 * M^2 ∧
      |(r.den : ℝ)*θ - r.num| ≤ 256 * M^2 * Real.log (2*X) / X^2 := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hm : 0 < M := by linarith
  let W := Real.log (2 * (X : ℝ))
  have htwo : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hW : 1 / 2 ≤ W := by dsimp [W]; rw [Real.log_mul (by norm_num) hx.ne']; linarith [Real.log_nonneg hx₁]
  have hw : 0 < W := by linarith
  let D := 256 * M^2 * W
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₁ : 1 ≤ D := by
    dsimp [D]; nlinarith only [hW, mul_le_mul_of_nonneg_right (one_le_pow₀ hM (n := 2)) hw.le]
  have hDX : D ≤ X := hsize
  have hDR : (X : ℝ) ≤ X^2/D := (le_div_iff₀ hD).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hDX hx.le])
  obtain ⟨r, hrden, herr⟩ := dirichlet_at θ (X^2/D) (hx₁.trans hDR)
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have ha : |(r.den : ℝ)*θ-r.num| * r.den ≤ 1 :=
    (mul_le_mul_of_nonneg_left hrden (abs_nonneg _)).trans ((le_div_iff₀ (by positivity)).mp herr)
  refine ⟨r, ?_, herr.trans_eq (by change 1 / ((X : ℝ)^2 / D) = D/X^2; field_simp)⟩
  by_contra! hbig
  have hqr := hrden.trans (div_le_self (sq_nonneg _) hD₁)
  have hl := Real.log_le_log hq hqr
  rw [Real.log_pow] at hl
  have hlog : 1 + Real.log r.den ≤ 2*W := by
    dsimp [W]; rw [Real.log_mul (by norm_num) hx.ne']; norm_num at hl; linarith
  have hb : ((X : ℝ)/M)^2 ≤ 8*X^2/r.den + 8*X + 32*X*W + 32*r.den*W := calc
    _ ≤ _ := hbudget r ha
    _ ≤ 8*(X/(r.den : ℝ)+1)*(X+2*r.den*(2*W)) := by gcongr
    _ = _ := by field_simp; ring
  have h₁ : (8*(X : ℝ)^2/r.den)*M^2 ≤ X^2/8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hq (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_right hbig.le (sq_nonneg (X : ℝ))]
  have h₂ : (8*X + 32*X*W)*M^2 ≤ (X : ℝ)^2/4 := by
    have hh := mul_le_mul_of_nonneg_right hDX hx.le
    dsimp [D] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_right hW (show 0 ≤ (X : ℝ)*M^2 by positivity), sq_nonneg (X : ℝ)]
  have h₃ : 32*r.den*W*M^2 ≤ (X : ℝ)^2/8 := by
    have hh := (le_div_iff₀ hD).mp hrden
    dsimp [D] at hh
    linarith only [hh]
  have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg M)
  rw [div_pow, div_mul_cancel₀ _ (by positivity)] at hb'
  nlinarith only [hb', h₁, h₂, h₃, sq_pos_of_pos hx]

/-- Sharp logarithmic quadratic inverse on a translated interval. -/
theorem quadratic_inverse_log {L X : ℕ} (hLX : L ≤ X) (hX : 0 < X) (t l s M : ℝ)
    (hM : 1 ≤ M) (hsize : 256 * M^2 * Real.log (2*X) ≤ X) (hlarge : (X : ℝ)/M ≤ ‖quadSum t l s L‖) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ (q : ℝ) ≤ 128 * M^2 ∧
      |(q : ℝ)*t - a| ≤ 256 * M^2 * Real.log (2*X) / X^2 := by
  have hM₀ : 0 < M := by linarith
  obtain ⟨r, hden, herr⟩ := rat_of_large_rational_bound hX M (2*t) hM hsize (fun r ha =>
    (pow_le_pow_left₀ (by positivity) hlarge 2).trans (quadSum_rational_bound hLX t l s r ha))
  refine ⟨2*r.den, r.num, Nat.mul_pos (by decide) r.den_pos, ?_, ?_⟩
  · push_cast; linarith
  · convert herr using 2
    push_cast
    ring

/-- Sharp inverse, directly for sums over integer intervals `[u,v)`. -/
theorem quadratic_inverse_log_Ico {X : ℕ} (hX : 0 < X) (u v : ℤ) (t l M : ℝ) (hM : 1 ≤ M)
    (hsize : 256 * M^2 * Real.log (2*X) ≤ X) (hI : (Ico u v).card ≤ X)
    (hlarge : (X : ℝ)/M ≤ ‖∑ n ∈ Ico u v, phase (t * n^2 + l*n)‖) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ (q : ℝ) ≤ 128 * M^2 ∧
      |(q : ℝ)*t - a| ≤ 256 * M^2 * Real.log (2*X) / X^2 := by
  rw [Int.card_Ico] at hI
  apply quadratic_inverse_log hI hX t l u M hM hsize
  simpa [quadSum, Int.Ico_eq_finset_map] using hlarge

/-- The sharp minor-arc inverse for the matrix `e(θxy)`, in energy form. -/
theorem bilinear_inverse_log {K L X : ℕ} (hK : K ≤ X) (hL : L ≤ X) (hX : 0 < X)
    (θ u v M : ℝ) (hM : 1 ≤ M) (hsize : 256 * M^2 * Real.log (2*X) ≤ X) (f : ℕ → ℂ)
    (hf : 0 < ∑ y ∈ range L, ‖f y‖^2)
    (hlarge : ((X : ℝ)/M)^2 * (∑ y ∈ range L, ‖f y‖^2) ≤ ∑ x ∈ range K, ‖bilinearRow θ u v L f x‖^2) :
    ∃ r : ℚ, (r.den : ℝ) ≤ 64 * M^2 ∧
      |(r.den : ℝ)*θ - r.num| ≤ 256 * M^2 * Real.log (2*X) / X^2 := by
  apply rat_of_large_rational_bound hX M θ hM hsize
  intro r ha
  exact (mul_le_mul_iff_left₀ hf).mp (hlarge.trans (bilinear_rational_bound hK hL θ u v r ha f))

private lemma norm_pairing_sq_le (K : ℕ) (g z : ℕ → ℂ) :
    ‖∑ x ∈ range K, g x * z x‖^2 ≤ (∑ x ∈ range K, ‖g x‖^2) * ∑ x ∈ range K, ‖z x‖^2 := by
  have h := norm_sum_le (range K) (fun x => g x * z x)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq ..)

/-- Bilinear-form version with two arbitrary inputs. Separable twists (including
conjugation on either input) are allowed implicitly by the quantification over `f,g`. -/
theorem bilinear_form_rational_bound {K L X : ℕ} (hK : K ≤ X) (hL : L ≤ X)
    (θ u v : ℝ) (r : ℚ) (ha : |(r.den : ℝ) * θ - r.num| * r.den ≤ 1) (f g : ℕ → ℂ) :
    ‖∑ x ∈ range K, g x * bilinearRow θ u v L f x‖^2 ≤
      (∑ x ∈ range K, ‖g x‖^2) * ((8 * ((X : ℝ)/r.den + 1) * (X + 2*r.den*(1 + Real.log r.den))) *
        ∑ y ∈ range L, ‖f y‖^2) :=
  (norm_pairing_sq_le ..).trans (mul_le_mul_of_nonneg_left (bilinear_rational_bound hK hL θ u v r ha f)
    (sum_nonneg fun _ _ => sq_nonneg _))

/-- Large bilinear correlation of two nonzero ℓ² inputs forces a sharp major arc. -/
theorem bilinear_form_inverse_log {K L X : ℕ} (hK : K ≤ X) (hL : L ≤ X) (hX : 0 < X)
    (θ u v M : ℝ) (hM : 1 ≤ M) (hsize : 256 * M^2 * Real.log (2*X) ≤ X) (f g : ℕ → ℂ)
    (hf : 0 < ∑ y ∈ range L, ‖f y‖^2) (hg : 0 < ∑ x ∈ range K, ‖g x‖^2)
    (hlarge : (∑ x ∈ range K, ‖g x‖^2) * (((X : ℝ)/M)^2 * ∑ y ∈ range L, ‖f y‖^2) ≤
      ‖∑ x ∈ range K, g x * bilinearRow θ u v L f x‖^2) :
    ∃ r : ℚ, (r.den : ℝ) ≤ 64 * M^2 ∧
      |(r.den : ℝ)*θ - r.num| ≤ 256 * M^2 * Real.log (2*X) / X^2 :=
  bilinear_inverse_log hK hL hX θ u v M hM hsize f hf
    ((mul_le_mul_iff_right₀ hg).mp (hlarge.trans (norm_pairing_sq_le ..)))

/-- Compatibility with the unit-additive-circle character used for integer chirps. -/
lemma toCircle_addChar_coe (x : ℝ) :
    (AddCircle.toCircle_addChar (x : UnitAddCircle) : ℂ) = phase x := by
  change (AddCircle.toCircle (x : UnitAddCircle) : ℂ) = (Real.fourierChar x : ℂ)
  rw [AddCircle.toCircle_apply_mk, Real.fourierChar_apply', div_one]

/-- Torus formulation with the same character and chirp convention as the integer application. -/
theorem quadratic_inverse_log_circle {X : ℕ} (hX : 0 < X) (u v : ℤ) (α β : UnitAddCircle)
    (M : ℝ) (hM : 1 ≤ M) (hsize : 256 * M^2 * Real.log (2*X) ≤ X) (hI : (Ico u v).card ≤ X)
    (hlarge : (X : ℝ)/M ≤ ‖∑ n ∈ Ico u v, (AddCircle.toCircle_addChar ((n^2) • α + n • β) : ℂ)‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 128 * M^2 ∧ ‖q • α‖ ≤ 256 * M^2 * Real.log (2*X) / X^2 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective α
  obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective β
  have he (n : ℤ) : (AddCircle.toCircle_addChar ((n^2) • (t : UnitAddCircle) + n • (l : UnitAddCircle)) : ℂ) =
      phase (t * n^2 + l*n) := by
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, toCircle_addChar_coe]
    simp only [zsmul_eq_mul, Int.cast_pow, mul_comm t, mul_comm l]
  simp_rw [he] at hlarge
  obtain ⟨q, a, hq, hden, herr⟩ := quadratic_inverse_log_Ico hX u v t l M hM hsize hI hlarge
  refine ⟨q, hq, hden, ?_⟩
  rw [← AddCircle.coe_nsmul, UnitAddCircle.norm_eq, nsmul_eq_mul]
  exact (round_le _ a).trans herr

end

end WeylSlice9
