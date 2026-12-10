import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-!
# Reading a linear combination of jets from the jet of a square

For normalized coefficients `G`, put `hₙ = ∑_{i+j=n} Gᵢ Gⱼ`. Over any field
of characteristic different from two, `G₀ * (∑ j, cⱼ Gⱼ)` is rational in
`h₀, …, h_{N-1}`. The templates `numerator c` and `denominator N` are explicit
polynomials in exactly those `Fin N` variables. The common denominator is
`X₀ ^ (N - 2)` (natural subtraction); it is `1` when `N ≤ 2`, including `N = 0`.
The cleared identity needs *no* nonvanishing assumption on `G₀`.
-/

noncomputable section

namespace Erdos104.FFSquareReadout

open MvPolynomial

variable {Ω : Type*} [Field Ω] {N : ℕ}

/-- The normalized `n`-th coefficient of the square of a formal sequence. -/
def squareCoeff (G : ℕ → Ω) (n : ℕ) : Ω :=
  ∑ p ∈ Finset.antidiagonal n, G p.1 * G p.2

/-- The input to the readout: the truncation of the square, *not* of its root. -/
def squareJet (G : ℕ → Ω) (i : Fin N) : Ω := squareCoeff G i.val

@[simp] theorem squareCoeff_zero (G : ℕ → Ω) : squareCoeff G 0 = G 0 * G 0 := by
  simp [squareCoeff]

private theorem squareCoeff_one (G : ℕ → Ω) : squareCoeff G 1 = 2 * (G 0 * G 1) := by
  rw [squareCoeff, Finset.Nat.sum_antidiagonal_succ]
  simp [two_mul, mul_comm]

private theorem squareCoeff_add_two (G : ℕ → Ω) (n : ℕ) :
    squareCoeff G (n + 2) = 2 * (G 0 * G (n + 2)) +
      ∑ p : Finset.antidiagonal n, G (p.val.1 + 1) * G (p.val.2 + 1) := by
  rw [squareCoeff, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
    Finset.sum_coe_sort (Finset.antidiagonal n) (fun p : ℕ × ℕ => G (p.1 + 1) * G (p.2 + 1))]
  ring

/-- The square jet agrees with the coefficients in the power-series ring. -/
theorem squareJet_coeff (g : PowerSeries Ω) :
    squareJet (N := N) (fun n => PowerSeries.coeff n g) =
      fun i => PowerSeries.coeff i.val (g ^ 2) := by
  funext i
  rw [pow_two, PowerSeries.coeff_mul]
  rfl

/- Totalize the coordinates by zero. Readout formulas only use `j < N`;
this convention also gives a literal `MvPolynomial (Fin 0) Ω` for `N = 0`. -/
private def coord (N j : ℕ) : MvPolynomial (Fin N) Ω :=
  if hj : j < N then X ⟨j, hj⟩ else 0

private theorem eval_coord (h : Fin N → Ω) {j : ℕ} (hj : j < N) :
    eval h (coord N j) = h ⟨j, hj⟩ := by simp [coord, hj]

/-- Entry of index `n+1`, scaled by `h₀ ^ n`. Its recursion only uses indices
at most `n+1` and coefficients in `ℤ[1/2]`. -/
private def tailNum (N : ℕ) : ℕ → MvPolynomial (Fin N) Ω
  | 0 => C (2 : Ω)⁻¹ * coord N 1
  | n + 1 => C (2 : Ω)⁻¹ * (coord N 0 ^ (n + 1) * coord N (n + 2) -
      ∑ p : Finset.antidiagonal n, tailNum N p.val.1 * tailNum N p.val.2)
termination_by n => n
decreasing_by all_goals have hp := Finset.mem_antidiagonal.mp p.property; omega

/-- The `j`-th entry, with denominator `X₀ ^ (j - 1)` cleared (`j < N`). -/
def jetNumerator (N : ℕ) : ℕ → MvPolynomial (Fin N) Ω
  | 0 => coord N 0
  | n + 1 => tailNum N n

/-- The common denominator for the `N`-jet readout; independent of the weights. -/
def denominator (N : ℕ) : MvPolynomial (Fin N) Ω := coord N 0 ^ (N - 2)

/-- Weighted sum of single-jet numerators lifted to the common denominator. -/
def numerator (c : Fin N → Ω) : MvPolynomial (Fin N) Ω :=
  ∑ j, C (c j) * (coord N 0 ^ (N - 2 - (j.val - 1)) * jetNumerator N j.val)

@[simp] theorem denominator_zero : denominator (Ω := Ω) 0 = 1 := by simp [denominator]

@[simp] theorem numerator_zero (c : Fin 0 → Ω) : numerator c = 0 := by simp [numerator]

theorem denominator_eq (hN : 0 < N) : denominator (Ω := Ω) N = X ⟨0, hN⟩ ^ (N - 2) := by
  simp [denominator, coord, hN]

/-- In particular, *every* input with nonzero zeroth coordinate avoids the pole,
not just inputs already known to be square jets. -/
theorem eval_denominator_at (hN : 0 < N) (h : Fin N → Ω) :
    eval h (denominator N) = h ⟨0, hN⟩ ^ (N - 2) := by
  rw [denominator_eq hN, map_pow, eval_X]

/-- The value of the denominator on any square jet, even when `N = 0`. -/
theorem eval_denominator (N : ℕ) (G : ℕ → Ω) :
    eval (squareJet G) (denominator N) = squareCoeff G 0 ^ (N - 2) := by
  cases N with
  | zero => simp
  | succ n => exact eval_denominator_at (Nat.zero_lt_succ n) (squareJet G)

theorem eval_denominator_ne_zero (N : ℕ) (G : ℕ → Ω) (hG : G 0 ≠ 0) :
    eval (squareJet G) (denominator N) ≠ 0 := by
  rw [eval_denominator, squareCoeff_zero]
  exact pow_ne_zero _ (mul_ne_zero hG hG)

variable [NeZero (2 : Ω)]

private theorem eval_tailNum (G : ℕ → Ω) (n : ℕ) (hn : n + 1 < N) :
    eval (squareJet G) (tailNum N n) = squareCoeff G 0 ^ n * (G 0 * G (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [tailNum, map_mul, eval_C, eval_coord _ hn, squareJet, squareCoeff_one, ← mul_assoc,
        inv_mul_cancel₀ (NeZero.ne (2 : Ω)), pow_zero]
    | succ n =>
      have hs : (∑ p : Finset.antidiagonal n,
          eval (squareJet G) (tailNum N p.val.1) * eval (squareJet G) (tailNum N p.val.2)) =
          squareCoeff G 0 ^ (n + 1) *
            ∑ p : Finset.antidiagonal n, G (p.val.1 + 1) * G (p.val.2 + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        have hp := Finset.mem_antidiagonal.mp p.property
        rw [ih p.val.1 (by omega) (by omega), ih p.val.2 (by omega) (by omega)]
        calc
          _ = (squareCoeff G 0 ^ p.val.1 * squareCoeff G 0 ^ p.val.2 * squareCoeff G 0) *
              (G (p.val.1 + 1) * G (p.val.2 + 1)) := by rw [squareCoeff_zero]; ring
          _ = _ := by rw [← pow_add, hp, pow_succ]
      rw [tailNum]
      simp only [map_mul, map_sub, map_sum, map_pow, eval_C,
        eval_coord _ (show 0 < N by omega), eval_coord _ hn]
      rw [hs]
      change (2 : Ω)⁻¹ * (squareCoeff G 0 ^ (n + 1) * squareCoeff G (n + 2) - _) = _
      rw [squareCoeff_add_two, mul_add, add_sub_cancel_right, mul_left_comm _ 2,
        ← mul_assoc, inv_mul_cancel₀ (NeZero.ne (2 : Ω)), one_mul]

/-- Evaluation of a single cleared entry, valid even at `G₀ = 0`. -/
theorem eval_jetNumerator (G : ℕ → Ω) (j : ℕ) (hj : j < N) :
    eval (squareJet G) (jetNumerator N j) = squareCoeff G 0 ^ (j - 1) * (G 0 * G j) := by
  cases j with
  | zero => simp [jetNumerator, eval_coord _ hj, squareJet]
  | succ n => simpa only [jetNumerator, Nat.succ_sub_one] using eval_tailNum G n hj

/-- Uniform cleared readout identity. The square coefficients are the only inputs. -/
theorem eval_numerator (c : Fin N → Ω) (G : ℕ → Ω) :
    eval (squareJet G) (numerator c) =
      (G 0 * (∑ j, c j * G j.val)) * eval (squareJet G) (denominator N) := by
  simp only [numerator, map_sum, map_mul, map_pow, eval_C, Finset.mul_sum, Finset.sum_mul,
    eval_denominator]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_jetNumerator G _ j.isLt, eval_coord _ (Nat.zero_lt_of_lt j.isLt)]
  change c j * (squareCoeff G 0 ^ _ * _) = _
  calc
    _ = (G 0 * (c j * G j.val)) *
        (squareCoeff G 0 ^ (N - 2 - (j.val - 1)) * squareCoeff G 0 ^ (j.val - 1)) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (show j.val - 1 ≤ N - 2 by omega)]

/-- Evaluation as a quotient, in the order `(∑ cⱼ Gⱼ) * G₀`. -/
theorem readout (c : Fin N → Ω) (G : ℕ → Ω) (hG : G 0 ≠ 0) :
    (∑ j, c j * G j.val) * G 0 =
      eval (squareJet G) (numerator c) / eval (squareJet G) (denominator N) := by
  apply (eq_div_iff (eval_denominator_ne_zero N G hG)).mpr
  rw [eval_numerator, mul_comm (∑ j, _)]

/-- Snapshot interface with separately named square coordinates `h` and second value `b`.
The hypotheses are precisely the convolution identity and the given interpolation weights. -/
theorem eval_of_snapshot (c : Fin N → Ω) (G : ℕ → Ω) (h : Fin N → Ω) (b : Ω)
    (hh : ∀ i, h i = squareCoeff G i.val) (hb : b = ∑ j, c j * G j.val) (hG : G 0 ≠ 0) :
    eval h (numerator c) = (G 0 * b) * eval h (denominator N) ∧
      eval h (denominator N) ≠ 0 := by
  rw [show h = squareJet G from funext hh, hb]
  exact ⟨eval_numerator c G, eval_denominator_ne_zero N G hG⟩

/-- Existential interface: the same pair works for every formal coefficient sequence. -/
theorem exists_templates (c : Fin N → Ω) :
    ∃ P T : MvPolynomial (Fin N) Ω, ∀ G : ℕ → Ω, G 0 ≠ 0 →
      (∑ j, c j * G j.val) * G 0 = eval (squareJet G) P / eval (squareJet G) T ∧
      eval (squareJet G) T ≠ 0 :=
  ⟨numerator c, denominator N, fun G hG => ⟨readout c G hG, eval_denominator_ne_zero N G hG⟩⟩

/-- Cleared power-series identity; no condition on the constant coefficient. -/
theorem powerSeries_eval_numerator (c : Fin N → Ω) (g : PowerSeries Ω) :
    let v := fun i : Fin N => PowerSeries.coeff i.val (g ^ 2)
    eval v (numerator c) = (PowerSeries.coeff 0 g * (∑ j, c j * PowerSeries.coeff j.val g)) *
      eval v (denominator N) := by
  simpa only [squareJet_coeff] using eval_numerator c (fun n => PowerSeries.coeff n g)

/-- Power-series version, with input coordinates written directly as `coeff i (g ^ 2)`. -/
theorem powerSeries_readout (c : Fin N → Ω) (g : PowerSeries Ω) (hG : PowerSeries.coeff 0 g ≠ 0) :
    let v := fun i : Fin N => PowerSeries.coeff i.val (g ^ 2)
    (∑ j, c j * PowerSeries.coeff j.val g) * PowerSeries.coeff 0 g =
      eval v (numerator c) / eval v (denominator N) ∧ eval v (denominator N) ≠ 0 := by
  dsimp only
  rw [← squareJet_coeff]
  exact ⟨readout c (fun n => PowerSeries.coeff n g) hG,
    eval_denominator_ne_zero N (fun n => PowerSeries.coeff n g) hG⟩

end Erdos104.FFSquareReadout
