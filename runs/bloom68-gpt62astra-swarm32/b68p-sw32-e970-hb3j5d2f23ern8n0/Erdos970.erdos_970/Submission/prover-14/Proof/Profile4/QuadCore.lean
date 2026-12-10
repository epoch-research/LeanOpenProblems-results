import Submission.Proof.Profile4.Discrepancy
import Submission.Proof.Profile4.Profile
import Submission.Proof.Profile4.PrimeMass

/-! # Conventions for the logarithmic prime quadratures of both Rosser states
`L` is log of the current absolute level, `r` is the maximal admissible
log-prime divided by `L`; in applications `r = 1/max s (cut b)`.
Both choices of strictness at the last prime are permitted.
-/
set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Set Filter MeasureTheory Finset
open scoped Topology

/-- Dimensionless prime logarithm. -/
def vprime (L : ℝ) (p : ℕ) : ℝ := log p / L
/-- Rescaled Mertens quadrature. Point masses `log p/(p L)` for `log p ≤ L r` or strict. -/
def quad (closed : Bool) (L r : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primeCut closed (L*r), (log p / p / L) * f (vprime L p)
/-- Discrete operator at degree `j`, acting on the *opposite component*, passed as `h`. -/
def Q (j : ℕ) (closed : Bool) (L r : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primeCut closed (L*r), (1 / (p : ℝ)) * ((1-vprime L p)^j)⁻¹ * h ((vprime L p)⁻¹-1)
/-- Continuum integrand for `Q`; interpreted as zero at v=0. -/
def qtest (j : ℕ) (h : ℝ → ℝ) (v : ℝ) : ℝ := ((1-v)^j)⁻¹ * h (v⁻¹-1) / v
/-- The normalized continuous-test for the independent signed main recurrence. -/
def gtest (b : Bool) (v : ℝ) : ℝ := (G b (v⁻¹-1)-1) / v^2
/-- The lower cutoff of the scaled integral is always 0. -/
def iq (r : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..r, f t
/-- Decaying elementary barrier in shape parameter. -/
def bar (s : ℝ) : ℝ := ((1+s)^2)⁻¹
/-- Prime node with l>0 has a positive rescaled logarithm. -/
lemma mem_vprime {cl : Bool} {L r : ℝ} (hL : 0 < L) {p : ℕ} (hp : p ∈ primeCut cl (L*r)) :
    p.Prime ∧ 0 < vprime L p ∧ vprime L p ≤ r := by
  have h := mem_primeCut.mp hp
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr h.1.pos
  have he : (p:ℝ) ≤ exp (L*r) := by
    cases cl
    · exact le_of_lt h.2
    · exact h.2
  exact ⟨h.1, div_pos (log_pos (by exact_mod_cast h.1.one_lt)) hL,
    (div_le_iff₀ hL).2 (by rw [mul_comm]; exact (log_le_iff_le_exp hp').2 he)⟩

lemma Q_eq_quad (j : ℕ) (cl : Bool) {L : ℝ} (hL : 0 < L) (r : ℝ) (h : ℝ → ℝ) :
    Q j cl L r h = quad cl L r (qtest j h) := by
  unfold Q quad
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hprime,hv,_⟩ := mem_vprime hL hp
  have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have he : vprime L p * L = log p := div_mul_cancel₀ _ hL.ne'
  rw [←he]
  simp only [qtest]
  field_simp

/-- Regularity data sufficient for quadrature using a primitive with a polynomial
bound on its derivative. Handles a finite number of corners. -/
def Regular (d : ℕ) (K r : ℝ) (f : ℝ → ℝ) : Prop :=
  |f r| ≤ K*r^(d+1) ∧ ∃ f' : ℝ → ℝ, IntervalIntegrable f' volume 0 r ∧
    (∀ y ∈ Set.Icc 0 r, f r - f y = ∫ t in y..r, f' t) ∧
      ∀ t ∈ Set.Icc 0 r, |f' t| ≤ K*t^d

end Profile4
