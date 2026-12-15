import Submission.ListDef

/-!
# Expanding the real Fourier moments

For each tuple of terms we form an *integer* numerator, using the product of
all the denominators, without reducing fractions. This can be evaluated both
over the rationals and modulo any prime for which the tuple is active. The
sum over a complete set of residues vanishes unless the prime divides this
integer.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.MomentAux
open Finset

variable {n : ℕ}

/-- Numerator over the common denominator `∏ i, (f i).1`. -/
def numer (f : Fin n → ℕ × ℤ) : ℤ :=
  ∑ i, (f i).2 * ∏ j ∈ univ.erase i, ((f j).1 : ℤ)

/-- Clearing denominators works over both fields used below. -/
private lemma cast_numer_eq_zero_iff {K : Type*} [Field K] (f : Fin n → ℕ × ℤ)
    (hm : ∀ i, ((f i).1 : K) ≠ 0) :
    (numer f : K) = 0 ↔ (∑ i, ((f i).2 : K) * ((f i).1 : K)⁻¹) = 0 := by
  have hM : (∏ i, ((f i).1 : K)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hm i
  suffices h : (numer f : K) = (∑ i, ((f i).2 : K) * ((f i).1 : K)⁻¹) *
      ∏ i, ((f i).1 : K) by rw [h, mul_eq_zero_iff_right hM]
  unfold numer
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_prod_erase univ (fun j ↦ ((f j).1 : K)) (mem_univ i),
    ← mul_assoc, mul_assoc _ _ ((f i).1 : K), inv_mul_cancel₀ (hm i), mul_one]

/-- Exact, rather than modular, cancellation describes the diagonal. -/
lemma numer_eq_zero_iff (f : Fin n → ℕ × ℤ) (hm : ∀ i, 0 < (f i).1) :
    numer f = 0 ↔ (∑ i, freq (f i)) = 0 := by
  have h : ∀ i, ((f i).1 : ℚ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hm i).ne'
  simpa only [Int.cast_eq_zero, freq, div_eq_mul_inv] using cast_numer_eq_zero_iff f h

private lemma char_sum {p : ℕ} [NeZero p] (a : Fin n → ZMod p) (s : Finset (Fin n)) :
    (∏ i ∈ s, ZMod.stdAddChar (a i)) = ZMod.stdAddChar (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, AddChar.map_add_eq_mul, ih]

/-- The complete sum of a product of phases, computed by orthogonality. -/
private lemma phase_sum {p : ℕ} (hp : p.Prime) (f : Fin n → ℕ × ℤ)
    (hm : ∀ i, ¬p ∣ (f i).1) :
    (∑ b ∈ range p, ∏ i, ph p b (f i)) =
      if p ∣ (numer f).natAbs then (p : ℂ) else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := ∑ i, ((f i).2 : ZMod p) * ((f i).1 : ZMod p)⁻¹
  have ha : p ∣ (numer f).natAbs ↔ a = 0 := by
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact cast_numer_eq_zero_iff f (fun i ↦ (ZMod.natCast_eq_zero_iff _ _).not.mpr (hm i))
  calc
    _ = ∑ b : ZMod p, ZMod.stdAddChar (b * a) := by
      refine sum_nbij' (fun b : ℕ ↦ (b : ZMod p)) ZMod.val (fun _ _ ↦ mem_univ _)
        (fun b _ ↦ mem_range.mpr (ZMod.val_lt b))
        (fun _ hb ↦ ZMod.val_natCast_of_lt (mem_range.mp hb))
        (fun b _ ↦ ZMod.natCast_zmod_val b) ?_
      intro b _
      simp only [ph, dif_neg hp.ne_zero]
      rw [char_sum, ← sum_mul, mul_comm]
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card,
        Nat.cast_ite, Nat.cast_zero]
      simp only [ha]

/-- Terms with a denominator divisible by the prime have zero coefficient.
For the other terms we use `phase_sum` before applying the triangle bound. -/
private lemma term_bound {p : ℕ} (hp : p.Prime) (v : ℕ → ℝ) (W : ℕ × ℤ → ℂ)
    (f : Fin n → ℕ × ℤ)
    (hw : ∀ i, ‖W (f i)‖ ≤ wt v (f i) ∧ (p ∣ (f i).1 → W (f i) = 0)) :
    ‖∑ b ∈ range p, ∏ i, W (f i) * ph p b (f i)‖ ≤
      if p ∣ (numer f).natAbs then (p : ℝ) * ∏ i, wt v (f i) else 0 := by
  simp only [prod_mul_distrib, ← mul_sum]
  have hprod : ‖∏ i, W (f i)‖ ≤ ∏ i, wt v (f i) := by
    rw [norm_prod]
    exact prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (hw i).1
  by_cases hm : ∀ i, ¬p ∣ (f i).1
  · rw [phase_sum hp f hm]
    split
    · rw [norm_mul, Complex.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg p)
    · simp
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    have h0 : (∏ i, W (f i)) = 0 := prod_eq_zero (mem_univ i) ((hw i).2 hi)
    rw [h0, zero_mul, norm_zero]
    split
    · exact mul_nonneg (Nat.cast_nonneg p) ((norm_nonneg _).trans hprod)
    · exact le_rfl

private lemma norm_pow_of_real (hn : Even n) (z : ℂ) (hz : z.im = 0) :
    ((‖z‖ ^ n : ℝ) : ℂ) = z ^ n := by
  have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz])
  calc
    _ = ((‖(z.re : ℂ)‖ ^ n : ℝ) : ℂ) := by rw [he]
    _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, hn.pow_abs, Complex.ofReal_pow, he]

/-- The moment for one prime. Reality and parity allow us to expand a plain
power, so the phase of a tuple is indexed by the sum of its frequencies. -/
lemma moment_prime {p : ℕ} (hp : p.Prime) (hn : Even n) (I : Finset (ℕ × ℤ))
    (v : ℕ → ℝ) (W : ℕ × ℤ → ℂ)
    (hw : ∀ i ∈ I, ‖W i‖ ≤ wt v i ∧ (p ∣ i.1 → W i = 0))
    (hr : ∀ b ∈ range p, (∑ i ∈ I, W i * ph p b i).im = 0) :
    ∑ b ∈ range p, ‖∑ i ∈ I, W i * ph p b i‖ ^ n ≤
      ∑ f ∈ tuple I n, if p ∣ (numer f).natAbs then (p : ℝ) * ∏ i, wt v (f i) else 0 := by
  have he : ((∑ b ∈ range p, ‖∑ i ∈ I, W i * ph p b i‖ ^ n : ℝ) : ℂ) =
      ∑ f ∈ tuple I n, ∑ b ∈ range p, ∏ i, W (f i) * ph p b (f i) := by
    rw [Complex.ofReal_sum, sum_comm (s := tuple I n)]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [norm_pow_of_real hn _ (hr b hb), sum_pow']
    rfl
  rw [← Complex.norm_of_nonneg (show 0 ≤ ∑ b ∈ range p, ‖∑ i ∈ I, W i * ph p b i‖ ^ n
    from sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _), he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf ↦ term_bound hp v W f ?_)
  exact fun i ↦ hw _ (Fintype.mem_piFinset.mp hf i)

end E970.Zip.MomentAux
