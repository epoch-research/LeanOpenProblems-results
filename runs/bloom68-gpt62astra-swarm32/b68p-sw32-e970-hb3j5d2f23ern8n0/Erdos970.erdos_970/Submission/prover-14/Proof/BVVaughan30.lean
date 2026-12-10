import FormalConjecturesUtil

/-!
# Vaughan's identity on twisted prefixes

`ArithmeticFunction` multiplication is Dirichlet convolution. Its `zeta` is the
constant-one function on positive integers, **not** the convolution unit. We
use a common cutoff `U` in the Möbius and von Mangoldt variables. Sums are on
`Finset.Ioc`: a prefix with endpoint `t` includes `t` and excludes zero.

* `vaughan` is the arithmetic-function identity; `twistSum_vaughan_typeII`
  keeps the same bilinear box on every prefix up to `Y`.
* `norm_twistSum_sub_typeII_le` bounds the entire Type I error from character
  prefix bounds; `typeII_eq_sum_dyadic` breaks the remaining term into blocks.
* `card_divisors_sq_le_tau4` and `sum_card_divisors_sq_le` give the pointwise
  and summatory divisor estimates behind the block energy bounds.
-/

namespace BVVaughan30

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable section

/-- Keep the coefficients at indices `n ≤ U`. -/
def lo (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ U then f n else 0, by simp⟩

/-- Keep the coefficients at indices `U < n`. -/
def hi (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if U < n then f n else 0, by simp⟩

@[simp] theorem lo_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    lo U f n = if n ≤ U then f n else 0 := rfl

@[simp] theorem hi_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    hi U f n = if U < n then f n else 0 := rfl

theorem hi_eq_sub (U : ℕ) (f : ArithmeticFunction ℝ) : hi U f = f - lo U f := by
  ext n
  by_cases h : n ≤ U <;> simp [sub_eq_add_neg, h, not_lt.mpr, lt_of_not_ge]

/-- The short von Mangoldt term. -/
def A (U : ℕ) := lo U vonMangoldt
/-- The Möbius-logarithm convolution. -/
def B (U : ℕ) := lo U moebius * ArithmeticFunction.log
/-- The twice-truncated correction. -/
def C (U : ℕ) := (lo U moebius * lo U vonMangoldt) * (zeta : ArithmeticFunction ℝ)
/-- The remaining long-long convolution. -/
def D (U : ℕ) := (hi U moebius * (zeta : ArithmeticFunction ℝ)) * hi U vonMangoldt

/-- Vaughan's identity in the ring of real-valued arithmetic functions. -/
theorem vaughan (U : ℕ) : vonMangoldt = A U + B U - C U + D U := by
  unfold A B C D
  rw [hi_eq_sub, hi_eq_sub, ← vonMangoldt_mul_zeta, sub_mul, coe_moebius_mul_coe_zeta,
    sub_mul, one_mul]
  ring

variable {q : ℕ}

/-- Weights `f n` twisted by a complex Dirichlet character, zero-extended on nonunits. -/
def twist (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ (f n : ℂ) * χ (n : ZMod q), by simp⟩

@[simp] theorem twist_apply (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) (n : ℕ) :
    twist χ f n = (f n : ℂ) * χ (n : ZMod q) := rfl

/-- Multiplicativity of the twist for Dirichlet convolution. -/
theorem twist_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) :
    twist χ (f * g) = twist χ f * twist χ g := by
  ext n
  simp only [twist_apply, mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, map_mul]
  ring

/-- Twisted sum over the positive integers up through `t`. -/
def twistSum (χ : DirichletCharacter ℂ q) (t : ℕ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 t, (f n : ℂ) * χ (n : ZMod q)

/-- The character-twisted Chebyshev ψ-sum. -/
abbrev psi (χ : DirichletCharacter ℂ q) (t : ℕ) : ℂ := twistSum χ t vonMangoldt

/-- `range (t+1)` gives the same prefix because every arithmetic function vanishes at zero. -/
theorem twistSum_eq_sum_range (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) (t : ℕ) :
    twistSum χ t f = ∑ n ∈ range (t + 1), (f n : ℂ) * χ (n : ZMod q) := by
  rw [twistSum, ← Ico_add_one_add_one_eq_Ioc, sum_range_eq_add_Ico _ (Nat.zero_lt_succ t)]
  simp

/-- Exact decomposition for every character and every prefix, including the empty prefix. -/
theorem twistSum_vaughan (χ : DirichletCharacter ℂ q) (U t : ℕ) :
    twistSum χ t vonMangoldt = twistSum χ t (A U) + twistSum χ t (B U) -
      twistSum χ t (C U) + twistSum χ t (D U) := by
  rw [vaughan U]
  simp only [twistSum, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    Complex.ofReal_add, Complex.ofReal_neg, add_mul, neg_mul, sum_add_distrib, sum_neg_distrib]

/-- Twisted convolution summed with the inner endpoint `t / m`. -/
theorem twistSum_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (t : ℕ) :
    twistSum χ t (f * g) =
      ∑ m ∈ Ioc 0 t, ((f m : ℂ) * χ (m : ZMod q)) * twistSum χ (t / m) g := by
  change ∑ n ∈ Ioc 0 t, twist χ (f * g) n = _
  rw [twist_mul, sum_Ioc_mul_eq_sum_sum]
  rfl

/-- Padded hyperbola form of a twisted convolution: the rectangle is independent of `t ≤ Y`. -/
theorem twistSum_mul_box (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ)
    {t Y : ℕ} (ht : t ≤ Y) : twistSum χ t (f * g) =
      ∑ m ∈ Ioc 0 Y, ∑ n ∈ Ioc 0 Y, if m * n ≤ t then
        ((f m : ℂ) * χ (m : ZMod q)) * ((g n : ℂ) * χ (n : ZMod q)) else 0 := by
  change ∑ n ∈ Ioc 0 t, twist χ (f * g) n = _
  rw [twist_mul, sum_Ioc_mul_eq_sum_prod_filter]
  have hbox : {p ∈ Ioc 0 t ×ˢ Ioc 0 t | p.1 * p.2 ≤ t} =
      {p ∈ Ioc 0 Y ×ˢ Ioc 0 Y | p.1 * p.2 ≤ t} := by
    ext ⟨m,n⟩
    simp only [mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hm, hmt⟩, hn, hnt⟩, h⟩
      exact ⟨⟨⟨hm, hmt.trans ht⟩, hn, hnt.trans ht⟩, h⟩
    · rintro ⟨⟨⟨hm, _⟩, hn, _⟩, h⟩
      exact ⟨⟨⟨hm, (Nat.le_mul_of_pos_right m hn).trans h⟩, hn,
        (Nat.le_mul_of_pos_left n hm).trans h⟩, h⟩
  rw [hbox, sum_filter, sum_product]
  rfl

/-- Complex Type II coefficient in the Möbius variable. -/
def a (U m : ℕ) : ℂ := ((hi U moebius * (zeta : ArithmeticFunction ℝ)) m : ℝ)

/-- Complex Type II coefficient in the von Mangoldt variable. -/
def b (U n : ℕ) : ℂ := hi U vonMangoldt n

theorem a_eq_sum (U m : ℕ) : a U m = ∑ d ∈ m.divisors with U < d, (moebius d : ℂ) := by
  unfold a
  rw [coe_mul_zeta_apply]
  simp [sum_filter, apply_ite]

theorem b_eq_ite (U n : ℕ) : b U n = if U < n then (vonMangoldt n : ℂ) else 0 := by
  by_cases h : U < n <;> simp [b, h]

theorem a_eq_zero_of_le {U m : ℕ} (hm : m ≤ U) : a U m = 0 := by
  rw [a_eq_sum]
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd, h⟩ := mem_filter.mp hd
  exact (h.not_ge ((Nat.divisor_le hd).trans hm)).elim

/-- The bilinear sum. The cutoff `mn ≤ t` is exact, not a rectangular approximation. -/
def typeII (χ : DirichletCharacter ℂ q) (U t Y : ℕ) : ℂ :=
  ∑ m ∈ Ioc U Y, ∑ n ∈ Ioc U Y, if m * n ≤ t then
    (a U m * χ (m : ZMod q)) * (b U n * χ (n : ZMod q)) else 0

private theorem sum_cut {E : Type*} [AddCommMonoid E] (F : ℕ → E) (U Y : ℕ)
    (h : ∀ n ≤ U, F n = 0) : ∑ n ∈ Ioc 0 Y, F n = ∑ n ∈ Ioc U Y, F n := by
  symm
  refine sum_subset (fun n hn ↦ mem_Ioc.mpr ⟨(Nat.zero_le U).trans_lt (mem_Ioc.mp hn).1,
    (mem_Ioc.mp hn).2⟩) ?_
  intro n hn hn'
  apply h
  simp only [mem_Ioc] at hn hn'
  omega

/-- The Type II term is exactly `typeII`, uniformly for every prefix `t ≤ Y`. -/
theorem twistSum_D_eq_typeII (χ : DirichletCharacter ℂ q) (U : ℕ) {t Y : ℕ} (ht : t ≤ Y) :
    twistSum χ t (D U) = typeII χ U t Y := by
  rw [D, twistSum_mul_box χ _ _ ht]
  change (∑ m ∈ Ioc 0 Y, ∑ n ∈ Ioc 0 Y, if m * n ≤ t then
    (a U m * χ (m : ZMod q)) * (b U n * χ (n : ZMod q)) else 0) = _
  unfold typeII
  rw [sum_cut _ U Y (by intro m hm; simp [a_eq_zero_of_le hm])]
  apply sum_congr rfl
  intro m _
  exact sum_cut _ U Y (by intro n hn; simp [b_eq_ite, not_lt.mpr hn])

/- Type I and coefficient bounds. -/

/-- `log n` is nondecreasing even with mathlib's `log 0 = 0`, on natural arguments. -/
private theorem log_mono_nat : Monotone (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  intro n Y hn
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · simpa using Real.log_natCast_nonneg Y
  · exact Real.log_le_log (by exact_mod_cast hn') (by exact_mod_cast hn)

private theorem norm_coeff_mul_char_le (χ : DirichletCharacter ℂ q) (x : ℝ) (n : ℕ) :
    ‖(x : ℂ) * χ (n : ZMod q)‖ ≤ |x| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)

private theorem abs_moebius_real_le (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := n))

private theorem norm_moebius_complex_le (n : ℕ) : ‖(moebius n : ℂ)‖ ≤ 1 := by
  rcases moebius_eq_or n with h | h | h <;> simp [h]

/-- The long Möbius coefficient is controlled by the ordinary divisor count. -/
theorem norm_a_le (U m : ℕ) : ‖a U m‖ ≤ (m.divisors.card : ℝ) := calc
  _ ≤ ∑ d ∈ m.divisors with U < d, ‖(moebius d : ℂ)‖ := by rw [a_eq_sum]; exact norm_sum_le ..
  _ ≤ ∑ d ∈ m.divisors with U < d, (1 : ℝ) := sum_le_sum fun d _ ↦ norm_moebius_complex_le d
  _ ≤ (m.divisors.card : ℝ) := by
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_filter_le ..

/-- The second coefficient is at most `log Y` for every `n ≤ Y`. -/
theorem norm_b_le (U : ℕ) {n Y : ℕ} (hn : n ≤ Y) : ‖b U n‖ ≤ Real.log Y := by
  rw [b_eq_ite]
  split_ifs
  · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg] using
      vonMangoldt_le_log.trans (log_mono_nat hn)
  · simpa using Real.log_natCast_nonneg Y

/-- Only the character prefixes up to `Y` need to be bounded. For a nonprincipal
character this hypothesis is `BVChars30.nonprincipal_interval_Ioc 0 s χ hχ`. -/
def PrefixBound (χ : DirichletCharacter ℂ q) (Y : ℕ) : Prop :=
  ∀ s ≤ Y, ‖∑ n ∈ Ioc 0 s, χ (n : ZMod q)‖ ≤ (q : ℝ)

/-- A finite Abel bound for a monotone weight vanishing at the origin. -/
theorem norm_sum_weighted_prefix_le (w : ℕ → ℝ) (g : ℕ → ℂ) (t : ℕ) {Q : ℝ}
    (hw : Monotone w) (h0 : w 0 = 0)
    (hS : ∀ s ≤ t, ‖∑ n ∈ Ioc 0 s, g n‖ ≤ Q) :
    ‖∑ n ∈ Ioc 0 t, (w n : ℂ) * g n‖ ≤ 2 * Q * w t := by
  let S (s : ℕ) := ∑ n ∈ Ioc 0 s, g n
  have hid (s : ℕ) : ∑ n ∈ Ioc 0 s, (w n : ℂ) * g n =
      (w s : ℂ) * S s - ∑ j ∈ range s, ((w (j + 1) - w j : ℝ) : ℂ) * S j := by
    induction s with
    | zero => simp [S]
    | succ s ih =>
      have hstep : S (s + 1) = S s + g (s + 1) := sum_Ioc_succ_top (Nat.zero_le _) _
      rw [sum_Ioc_succ_top (Nat.zero_le _), ih, hstep, sum_range_succ, Complex.ofReal_sub]
      ring
  have hw0 (s : ℕ) : 0 ≤ w s := h0 ▸ hw (Nat.zero_le s)
  have hdiff (j : ℕ) : 0 ≤ w (j + 1) - w j := sub_nonneg.mpr (hw (Nat.le_succ j))
  rw [hid]
  calc
    _ ≤ ‖(w t : ℂ) * S t‖ + ‖∑ j ∈ range t, ((w (j+1) - w j : ℝ) : ℂ) * S j‖ := norm_sub_le ..
    _ ≤ w t * Q + ∑ j ∈ range t, (w (j+1) - w j) * Q := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 t)]
        exact mul_le_mul_of_nonneg_left (hS t le_rfl) (hw0 t)
      · refine (norm_sum_le ..).trans (sum_le_sum fun j hj ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdiff j)]
        exact mul_le_mul_of_nonneg_left (hS j (mem_range.mp hj).le) (hdiff j)
    _ = 2 * Q * w t := by rw [← sum_mul, sum_range_sub, h0]; ring

/-- Abel summation gives a logarithmic character sum with an explicit factor two. -/
theorem norm_twistSum_log_le (χ : DirichletCharacter ℂ q) {t Y : ℕ} (ht : t ≤ Y)
    (hχ : PrefixBound χ Y) : ‖twistSum χ t ArithmeticFunction.log‖ ≤ 2 * q * Real.log Y := by
  refine (norm_sum_weighted_prefix_le (fun n : ℕ ↦ Real.log n) (fun n : ℕ ↦ χ (n : ZMod q)) t
    log_mono_nat (by simp) (fun s hs ↦ hχ s (hs.trans ht))).trans ?_
  exact mul_le_mul_of_nonneg_left (log_mono_nat ht) (by positivity)

private theorem norm_twistSum_zeta_le (χ : DirichletCharacter ℂ q) {t Y : ℕ} (ht : t ≤ Y)
    (hχ : PrefixBound χ Y) : ‖twistSum χ t zeta‖ ≤ (q : ℝ) := by
  have h : twistSum χ t zeta = ∑ n ∈ Ioc 0 t, χ (n : ZMod q) := by
    apply sum_congr rfl
    intro n hn
    simp [zeta_apply_ne (mem_Ioc.mp hn).1.ne']
  rw [h]; exact hχ _ ht

private theorem sum_Ioc_restrict {E : Type*} [AddCommMonoid E] (F : ℕ → E) (U t : ℕ) :
    (∑ n ∈ Ioc 0 t, if n ≤ U then F n else 0) = ∑ n ∈ Ioc 0 (min U t), F n := by
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Ioc, le_min_iff]; tauto

/-- The first convolution variable of a truncated Type I sum stops at `min U t`. -/
theorem twistSum_lo_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (U t : ℕ) :
    twistSum χ t (lo U f * g) = ∑ m ∈ Ioc 0 (min U t),
      ((f m : ℂ) * χ (m : ZMod q)) * twistSum χ (t / m) g := by
  rw [twistSum_mul, ← sum_Ioc_restrict]
  apply sum_congr rfl
  intro m _
  by_cases h : m ≤ U <;> simp [h]

private theorem norm_sum_Ioc_min_le (F : ℕ → ℂ) (U t : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ n ∈ Ioc 0 (min U t), ‖F n‖ ≤ K) :
    ‖∑ n ∈ Ioc 0 (min U t), F n‖ ≤ U * K := calc
  _ ≤ ∑ n ∈ Ioc 0 (min U t), ‖F n‖ := norm_sum_le ..
  _ ≤ ∑ _ ∈ Ioc 0 (min U t), K := sum_le_sum hF
  _ = (min U t : ℕ) * K := by simp
  _ ≤ U * K := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left U t) hK

private theorem norm_twistSum_lo_mul_le (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ)
    (U t : ℕ) {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : ∀ n ≤ t, |f n| ≤ F)
    (hg : ∀ s ≤ t, ‖twistSum χ s g‖ ≤ G) :
    ‖twistSum χ t (lo U f * g)‖ ≤ U * (F * G) := by
  rw [twistSum_lo_mul]
  apply norm_sum_Ioc_min_le _ _ _ _ (mul_nonneg hF hG)
  intro n hn
  rw [norm_mul]
  exact mul_le_mul ((norm_coeff_mul_char_le ..).trans (hf n ((mem_Ioc.mp hn).2.trans (min_le_right ..))))
    (hg _ (Nat.div_le_self ..)) (norm_nonneg _) hF

/-- Type I, short term: no cancellation hypothesis is needed. -/
theorem norm_twistSum_A_le (χ : DirichletCharacter ℂ q) (U : ℕ) {t Y : ℕ} (ht : t ≤ Y) :
    ‖twistSum χ t (A U)‖ ≤ U * Real.log Y := by
  have h : twistSum χ t (A U) = ∑ n ∈ Ioc 0 (min U t), (vonMangoldt n : ℂ) * χ (n : ZMod q) := by
    rw [twistSum, ← sum_Ioc_restrict]
    apply sum_congr rfl
    intro n _
    by_cases hn : n ≤ U <;> simp [A, hn]
  rw [h]
  apply norm_sum_Ioc_min_le _ _ _ _ (Real.log_natCast_nonneg _)
  intro n hn
  refine (norm_coeff_mul_char_le ..).trans ?_
  rw [abs_of_nonneg vonMangoldt_nonneg]
  exact vonMangoldt_le_log.trans (log_mono_nat (((mem_Ioc.mp hn).2.trans (min_le_right ..)).trans ht))

/-- Type I, Möbius-log convolution, uniformly for `t ≤ Y`. -/
theorem norm_twistSum_B_le (χ : DirichletCharacter ℂ q) (U : ℕ) {t Y : ℕ} (ht : t ≤ Y)
    (hχ : PrefixBound χ Y) : ‖twistSum χ t (B U)‖ ≤ 2 * U * q * Real.log Y := by
  calc
    _ ≤ U * (1 * (2 * q * Real.log Y)) := norm_twistSum_lo_mul_le χ _ _ _ _ zero_le_one
      (by positivity) (fun n _ ↦ abs_moebius_real_le n) (fun _ hs ↦ norm_twistSum_log_le χ (hs.trans ht) hχ)
    _ = _ := by ring

/-- Type I, twice-truncated convolution, uniformly for `t ≤ Y`. -/
theorem norm_twistSum_C_le (χ : DirichletCharacter ℂ q) (U : ℕ) {t Y : ℕ} (ht : t ≤ Y)
    (hχ : PrefixBound χ Y) : ‖twistSum χ t (C U)‖ ≤ (U : ℝ) ^ 2 * q * Real.log Y := by
  have inner (s : ℕ) (hs : s ≤ Y) : ‖twistSum χ s (lo U vonMangoldt * (zeta : ArithmeticFunction ℝ))‖ ≤
      U * (Real.log Y * q) := by
    apply norm_twistSum_lo_mul_le χ _ _ _ _ (Real.log_natCast_nonneg Y) (Nat.cast_nonneg q)
    · intro n hn
      rw [abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans (log_mono_nat (hn.trans hs))
    · exact fun x hx ↦ norm_twistSum_zeta_le χ (hx.trans hs) hχ
  rw [C, mul_assoc]
  calc
    _ ≤ U * (1 * (U * (Real.log Y * q))) := norm_twistSum_lo_mul_le χ _ _ _ _ zero_le_one
      (by positivity) (fun n _ ↦ abs_moebius_real_le n) (fun s hs ↦ inner s (hs.trans ht))
    _ = _ := by ring

/- Dyadic blocks. -/

/-- The intersection of `(U,Y]` with the standard dyad `[2^i,2^(i+1))`. -/
def dyad (U Y i : ℕ) : Finset ℕ := (Ioc U Y).filter fun n ↦ n.log2 = i

/-- Endpoint form, usable directly with large squares on natural `Ioc` intervals. -/
theorem dyad_eq_Ioc (U Y i : ℕ) : dyad U Y i =
    Ioc (max U (2 ^ i - 1)) (min Y (2 ^ (i+1) - 1)) := by
  ext n
  simp only [dyad, mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
  have h₁ : 0 < 2 ^ i := by positivity
  have h₂ : 0 < 2 ^ (i + 1) := by positivity
  constructor
  · rintro ⟨⟨hU, hY⟩, rfl⟩
    have := Nat.log2_self_le (n := n) (by omega)
    have := Nat.lt_log2_self (n := n)
    omega
  · rintro ⟨⟨hU, hi⟩, hY, hi'⟩
    have hn : n ≠ 0 := by omega
    refine ⟨⟨hU, hY⟩, le_antisymm ?_ ((Nat.le_log2 hn).mpr (by omega))⟩
    by_contra! h
    have := (Nat.le_log2 hn).mp (show i + 1 ≤ n.log2 from h)
    omega

private theorem sum_dyad (U Y : ℕ) {E : Type*} [AddCommMonoid E] (F : ℕ → E) :
    ∑ i ∈ range (Y.log2 + 1), ∑ n ∈ dyad U Y i, F n = ∑ n ∈ Ioc U Y, F n := by
  apply sum_fiberwise_of_maps_to
  intro n hn
  apply mem_range.mpr
  simp only [Nat.log2_eq_log_two]
  exact Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp hn).2)

/-- A dyadic block; the exact product restriction is retained inside the block. -/
def typeIIBlock (χ : DirichletCharacter ℂ q) (U t Y i j : ℕ) : ℂ :=
  ∑ m ∈ dyad U Y i, ∑ n ∈ dyad U Y j, if m * n ≤ t then
    (a U m * χ (m : ZMod q)) * (b U n * χ (n : ZMod q)) else 0

/-- Exact dyadic partition, with a fixed collection of rectangles for all `t ≤ Y`. -/
theorem typeII_eq_sum_dyadic (χ : DirichletCharacter ℂ q) (U t Y : ℕ) : typeII χ U t Y =
    ∑ i ∈ range (Y.log2 + 1), ∑ j ∈ range (Y.log2 + 1), typeIIBlock χ U t Y i j := by
  symm
  unfold typeIIBlock typeII
  calc
    _ = ∑ i ∈ range (Y.log2 + 1), ∑ m ∈ dyad U Y i, ∑ n ∈ Ioc U Y, if m * n ≤ t then
        (a U m * χ (m : ZMod q)) * (b U n * χ (n : ZMod q)) else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun m _ ↦ sum_dyad U Y _
    _ = _ := sum_dyad U Y _

/-- One-step public form for the whole sum with a bilinear term in place of `D`. -/
theorem twistSum_vaughan_typeII (χ : DirichletCharacter ℂ q) (U : ℕ) {t Y : ℕ} (ht : t ≤ Y) :
    twistSum χ t vonMangoldt = twistSum χ t (A U) + twistSum χ t (B U) -
      twistSum χ t (C U) + typeII χ U t Y := by
  rw [twistSum_vaughan χ U t, twistSum_D_eq_typeII χ U ht]


/-- A form of the block suited to bounds for incomplete sums in the second
variable. The inner endpoint is the cutoff `t / m` clipped to the dyad. -/
theorem typeIIBlock_eq_prefixes (χ : DirichletCharacter ℂ q) (U t Y i j : ℕ) :
    typeIIBlock χ U t Y i j = ∑ m ∈ dyad U Y i, (a U m * χ (m : ZMod q)) *
      ∑ n ∈ Ioc (max U (2^j-1)) (min (min Y (2^(j+1)-1)) (t / m)), b U n * χ (n : ZMod q) := by
  unfold typeIIBlock
  refine sum_congr rfl fun m hm ↦ ?_
  have hm' : 0 < m := (Nat.zero_le U).trans_lt (mem_Ioc.mp (mem_filter.mp hm).1).1
  rw [← sum_filter, mul_sum]
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext n
  simp only [mem_filter, dyad_eq_Ioc, mem_Ioc, le_min_iff, Nat.le_div_iff_mul_le hm']
  rw [Nat.mul_comm n m]
  tauto

/-- Off the boundary hyperbola a whole block may be deleted. -/
theorem typeIIBlock_eq_zero (χ : DirichletCharacter ℂ q) (U t Y i j : ℕ)
    (h : t < 2^i * 2^j) : typeIIBlock χ U t Y i j = 0 := by
  unfold typeIIBlock
  refine sum_eq_zero fun m hm ↦ sum_eq_zero fun n hn ↦ ?_
  have hlo (x k : ℕ) (hx : x ∈ dyad U Y k) : 2 ^ k ≤ x := by
    have hpos := (mem_Ioc.mp (mem_filter.mp hx).1).1
    rw [← (mem_filter.mp hx).2]
    exact Nat.log2_self_le (by omega)
  exact if_neg ((h.trans_le (Nat.mul_le_mul (hlo _ _ hm) (hlo _ _ hn))).not_ge)

/-- A block completely below the hyperbola is the product of the two ordinary
one-dimensional character sums on its dyads. -/
theorem typeIIBlock_eq_mul (χ : DirichletCharacter ℂ q) (U t Y i j : ℕ)
    (h : (2^(i+1)-1) * (2^(j+1)-1) ≤ t) : typeIIBlock χ U t Y i j =
      (∑ m ∈ dyad U Y i, a U m * χ (m : ZMod q)) * ∑ n ∈ dyad U Y j, b U n * χ (n : ZMod q) := by
  unfold typeIIBlock
  rw [sum_mul]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn ↦ if_pos ?_
  have hhi (x k : ℕ) (hx : x ∈ dyad U Y k) : x ≤ 2^(k+1)-1 := by
    rw [dyad_eq_Ioc] at hx
    exact (mem_Ioc.mp hx).2.trans (min_le_right ..)
  exact (Nat.mul_le_mul (hhi _ _ hm) (hhi _ _ hn)).trans h

/-- After removing the exact bilinear term, the entire remaining error is Type I. -/
theorem norm_twistSum_sub_typeII_le (χ : DirichletCharacter ℂ q) (U : ℕ) {t Y : ℕ} (ht : t ≤ Y)
    (hχ : PrefixBound χ Y) : ‖twistSum χ t vonMangoldt - typeII χ U t Y‖ ≤
      (U + 2 * U * q + (U : ℝ)^2 * q) * Real.log Y := by
  rw [twistSum_vaughan_typeII χ U ht, add_sub_cancel_right]
  calc
    _ ≤ (‖twistSum χ t (A U)‖ + ‖twistSum χ t (B U)‖) + ‖twistSum χ t (C U)‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ (U * Real.log Y + 2 * U * q * Real.log Y) + (U : ℝ)^2 * q * Real.log Y :=
      add_le_add (add_le_add (norm_twistSum_A_le χ U ht) (norm_twistSum_B_le χ U ht hχ))
        (norm_twistSum_C_le χ U ht hχ)
    _ = _ := by ring

/- Divisor-square mean and block energies. -/

private theorem zeta_sq_eq_sigma_zero : zeta ^ 2 = sigma 0 := by
  rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta, pow_two]

private theorem tau_succ_prime_pow_step {p : ℕ} (hp : p.Prime) (r k : ℕ) :
    (zeta ^ (r + 1)) (p ^ (k + 1)) = (zeta ^ (r + 1)) (p ^ k) + (zeta ^ r) (p ^ (k + 1)) := by
  simp only [pow_succ zeta r, mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rw [sum_range_succ]

private theorem tau3_prime_pow_lower {p : ℕ} (hp : p.Prime) (k : ℕ) :
    2 * k + 1 ≤ (zeta ^ 3) (p ^ k) := by
  induction k with
  | zero => simp [(isMultiplicative_zeta.pow (k := 3)).map_one]
  | succ k ih =>
    rw [tau_succ_prime_pow_step hp 2 k, zeta_sq_eq_sigma_zero, sigma_zero_apply_prime_pow hp]
    change 2 * (k + 1) + 1 ≤ (zeta ^ 3) (p ^ k) + (k + 1 + 1)
    omega

private theorem tau4_prime_pow_lower {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k + 1) ^ 2 ≤ (zeta ^ 4) (p ^ k) := by
  induction k with
  | zero => simp [(isMultiplicative_zeta.pow (k := 4)).map_one]
  | succ k ih =>
    rw [tau_succ_prime_pow_step hp 3 k]
    calc
      (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (2 * (k + 1) + 1) := by ring
      _ ≤ _ := Nat.add_le_add ih (tau3_prime_pow_lower hp (k + 1))

/-- Pointwise `τ(n)^2 ≤ τ₄(n)`, where `τ₄ = ζ * ζ * ζ * ζ`. -/
theorem card_divisors_sq_le_tau4 (n : ℕ) : n.divisors.card ^ 2 ≤ (zeta ^ 4) n := by
  refine Nat.recOnPrimeCoprime (motive := fun m ↦ m.divisors.card ^ 2 ≤ (zeta ^ 4) m) ?_ ?_ ?_ n
  · simp
  · intro p k hp
    rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
    exact tau4_prime_pow_lower hp k
  · intro a b _ _ hab ha hb
    rw [hab.card_divisors_mul, mul_pow, (isMultiplicative_zeta.pow (k := 4)).map_mul_of_coprime hab]
    exact Nat.mul_le_mul ha hb

private theorem sum_recip_Ioc_le (M : ℕ) : ∑ n ∈ Ioc 0 M, (n : ℝ)⁻¹ ≤ 1 + Real.log M := by
  have hI : Ioc 0 M = Icc 1 M := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  simpa only [hI, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log M

/-- Count ordered `(r+1)`-factorizations on a prefix. The majorant `1+log Y`
may be fixed in advance uniformly over the endpoint `M ≤ Y`. -/
theorem sum_zeta_pow_le (r : ℕ) {M Y : ℕ} (hM : M ≤ Y) :
    ((∑ n ∈ Ioc 0 M, (zeta ^ (r+1)) n : ℕ) : ℝ) ≤ M * (1 + Real.log Y) ^ r := by
  have hlog (x : ℕ) : 0 ≤ 1 + Real.log x := by linarith [Real.log_natCast_nonneg x]
  induction r generalizing M with
  | zero => simp only [zero_add, pow_one, sum_Ioc_zeta, pow_zero, mul_one, le_refl]
  | succ r ih =>
    rw [pow_succ' zeta (r + 1), sum_Ioc_mul_eq_sum_sum, Nat.cast_sum]
    calc
      _ ≤ ∑ m ∈ Ioc 0 M, ((M : ℝ) / m) * (1 + Real.log Y) ^ r := by
        refine sum_le_sum fun m hm ↦ ?_
        rw [zeta_apply_ne (mem_Ioc.mp hm).1.ne', one_mul]
        exact (ih ((Nat.div_le_self M m).trans hM)).trans
          (mul_le_mul_of_nonneg_right Nat.cast_div_le (pow_nonneg (hlog _) _))
      _ = M * (∑ m ∈ Ioc 0 M, (m : ℝ)⁻¹) * (1 + Real.log Y) ^ r := by
        rw [← sum_mul, mul_sum]; simp only [div_eq_mul_inv]
      _ ≤ M * (1 + Real.log Y) * (1 + Real.log Y) ^ r := by
        have hmono := log_mono_nat hM
        gcongr
        exact (sum_recip_Ioc_le M).trans (by linarith)
      _ = _ := by ring

/-- Explicit elementary divisor-square mean bound, including `M = 0`. -/
theorem sum_card_divisors_sq_le (M : ℕ) :
    ∑ n ∈ Ioc 0 M, (n.divisors.card : ℝ) ^ 2 ≤ M * (1 + Real.log M) ^ 3 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 M, ((zeta ^ 4) n : ℝ) := by
      refine sum_le_sum fun n _ ↦ ?_
      exact_mod_cast card_divisors_sq_le_tau4 n
    _ ≤ _ := by simpa only [Nat.cast_sum] using sum_zeta_pow_le 3 (M := M) le_rfl

/-- Localized `ℓ²` bound for the first Type II coefficient, for any subset of a prefix. -/
theorem sum_norm_a_sq_le (U M : ℕ) (s : Finset ℕ) (hs : s ⊆ Ioc 0 M) :
    ∑ n ∈ s, ‖a U n‖ ^ 2 ≤ M * (1 + Real.log M) ^ 3 := by
  calc
    _ ≤ ∑ n ∈ s, (n.divisors.card : ℝ) ^ 2 :=
      sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_a_le U n) 2
    _ ≤ ∑ n ∈ Ioc 0 M, (n.divisors.card : ℝ) ^ 2 := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ _ := sum_card_divisors_sq_le M

/-- Length-sensitive `ℓ²` bound for the second Type II coefficient. -/
theorem sum_norm_b_sq_le (U Y : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ Y) :
    ∑ n ∈ s, ‖b U n‖ ^ 2 ≤ s.card * (Real.log Y) ^ 2 := calc
  _ ≤ ∑ _ ∈ s, (Real.log Y) ^ 2 := sum_le_sum fun n hn ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_b_le U (hs n hn)) 2
  _ = _ := by simp

/-- On the inclusive dyadic interval `[M,2M]` one may take the upper endpoint `2M`. -/
theorem sum_norm_a_sq_Icc_le (U M : ℕ) :
    ∑ n ∈ Icc M (2*M), ‖a U n‖ ^ 2 ≤ (2*M : ℕ) * (1 + Real.log (2*M : ℕ)) ^ 3 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [a_eq_zero_of_le (Nat.zero_le U)]
  · apply sum_norm_a_sq_le
    intro n hn
    exact mem_Ioc.mpr ⟨hM.trans_le (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩

/-- Block energy is controlled at the block scale, not at the ambient scale `Y`. -/
theorem dyad_a_energy_le (U Y i : ℕ) : ∑ n ∈ dyad U Y i, ‖a U n‖ ^ 2 ≤
    (2 ^ (i+1) : ℕ) * (1 + Real.log (2 ^ (i+1) : ℕ)) ^ 3 := by
  apply sum_norm_a_sq_le
  intro n hn
  rw [dyad_eq_Ioc] at hn
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
  apply mem_Ioc.mpr
  constructor
  · omega
  · omega

/-- The dyadic von Mangoldt coefficient has energy at most `2^j (log Y)^2`. -/
theorem dyad_b_energy_le (U Y j : ℕ) : ∑ n ∈ dyad U Y j, ‖b U n‖ ^ 2 ≤
    (2 ^ j : ℕ) * (Real.log Y) ^ 2 := by
  refine (sum_norm_b_sq_le U Y (dyad U Y j) (fun n hn ↦ (mem_Ioc.mp (mem_filter.mp hn).1).2)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Nat.cast_le.mpr
  rw [dyad_eq_Ioc, Nat.card_Ioc, pow_succ]
  have : 0 < 2 ^ j := by positivity
  omega

end
end BVVaughan30

