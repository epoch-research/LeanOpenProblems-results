import Submission.BranchOrder
import Submission.LegendrePattern

/-!
# Integral radii for a prescribed Legendre pattern

A negative slope sign is corrected by one factor of `eta`. We adjoin roots of
these corrected slopes **once**, before choosing either prime. Clearing the
slope denominators in the order gives an identity preserved by every evaluation,
regardless of the signs of the evaluated roots.
-/

namespace Erdos66.RawMask

/-- The exponent of `eta` that corrects the sign of slope `i`. -/
def radiusExponent {K : ℕ} (eps : Fin K → ℤ) (i : Fin K) : ℕ :=
  if eps i = 1 then 0 else 1

/-- The integral radicand for slope `i`. -/
def radiusRadicand {K : ℕ} (a eta : ℕ) (eps : Fin K → ℤ) (i : Fin K) : ℤ :=
  ((a + i.val) * eta ^ radiusExponent eps i : ℕ)

/-- A single radical order to be evaluated at all primes carrying the pattern. -/
structure RadiusData (K a eta : ℕ) (eps : Fin K → ℤ) where
  order : Branch.RadicalOrder (radiusRadicand a eta eps)
  a_pos : 0 < a
  eta_pos : 0 < eta
  signs : ∀ i, eps i = 1 ∨ eps i = -1

namespace RadiusData

variable {K a eta : ℕ} {eps : Fin K → ℤ}

abbrev carrier (A : RadiusData K a eta eps) := A.order.carrier
abbrev e (_A : RadiusData K a eta eps) := radiusExponent eps
abbrev s (_A : RadiusData K a eta eps) := radiusRadicand a eta eps

theorem e_le_one (A : RadiusData K a eta eps) (i : Fin K) : A.e i ≤ 1 := by
  unfold e radiusExponent
  split <;> decide

theorem s_pos (A : RadiusData K a eta eps) (i : Fin K) : 0 < A.s i := by
  change 0 < (↑((a + i.val) * eta ^ A.e i) : ℤ)
  exact_mod_cast Nat.mul_pos (Nat.add_pos_left A.a_pos i.val) (pow_pos A.eta_pos (A.e i))

/-- Common denominator of the radii, in the natural numbers. -/
def D (_A : RadiusData K a eta eps) : ℕ := ∏ i : Fin K, (a + i.val)

theorem dpos (A : RadiusData K a eta eps) : 0 < A.D :=
  Finset.prod_pos fun i _ => Nat.add_pos_left A.a_pos i.val

/-- The denominator has been cleared *in the order*, by exact natural division. -/
def beta (A : RadiusData K a eta eps) (t : Fin K × Fin K) : A.carrier :=
  (↑(A.D / (a + t.1.val)) : A.carrier) * A.order.root t.1 * A.order.root t.2

/-- The two sign hypotheses suffice for an evaluation: the extra factor of `eta`
turns each negative Legendre symbol into a positive one. No size bound is needed. -/
theorem eval_of_signs (A : RadiusData K a eta eps) (p : ℕ) [Fact p.Prime]
    (hη : legendreSym p eta = -1) (hs : ∀ i : Fin K, legendreSym p (a + i.val : ℕ) = eps i) :
    Nonempty (A.carrier →+* ZMod p) := by
  apply A.order.eval_exists p
  intro i
  have h : legendreSym p (A.s i) = 1 := by
    by_cases hi : eps i = 1
    · simpa only [s, radiusRadicand, radiusExponent, if_pos hi, pow_zero, mul_one] using
        (hs i).trans hi
    · have hs' := (hs i).trans ((A.signs i).resolve_left hi)
      simp only [s, radiusRadicand, radiusExponent, if_neg hi, pow_one, Nat.cast_mul,
        legendreSym.mul, hs', hη, neg_mul_neg, one_mul]
  refine (legendreSym.eq_one_iff p ?_).mp h
  exact fun hz => one_ne_zero (h.symm.trans ((legendreSym.eq_zero_iff p _).mpr hz))

/-- The radius identity already holds in the integral order. -/
theorem beta_sq_mul (A : RadiusData K a eta eps) (i j : Fin K) :
    A.beta (i, j) ^ 2 * ↑(a + i.val) =
      (A.D : A.carrier) ^ 2 * ↑(a + j.val) * (eta : A.carrier) ^ (A.e i + A.e j) := by
  have hd : A.D / (a + i.val) * (a + i.val) = A.D :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem (fun k : Fin K => a + k.val) (Finset.mem_univ i))
  have hD : (A.D : A.carrier) = ↑(A.D / (a + i.val)) * ↑(a + i.val) := by
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n : A.carrier)) hd.symm
  have hroot (k : Fin K) : A.order.root k ^ 2 = ↑(a + k.val) * (eta : A.carrier) ^ A.e k := by
    rw [A.order.root_sq, radiusRadicand, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  simp only [beta, mul_pow, hroot, pow_add]
  rw [hD]
  ring

/-- Every evaluation gives the required square, including evaluation at the auxiliary prime. -/
theorem sq_of_eval (A : RadiusData K a eta eps) {p : ℕ} (φ : A.carrier →+* ZMod p) (i j : Fin K) :
    φ (A.beta (i, j)) ^ 2 * ↑(a + i.val) =
      (A.D : ZMod p) ^ 2 * ↑(a + j.val) * (eta : ZMod p) ^ (A.e i + A.e j) := by
  simpa only [map_mul, map_pow, map_natCast] using congrArg φ (A.beta_sq_mul i j)

/-- The stated size bound supplies all three size/nonvanishing inputs for `RawSplit`. -/
theorem bounds_of_large (A : RadiusData K a eta eps) {p : ℕ} (hp : 2 * (a + K + eta + A.D) < p) :
    2 * (a + K) < p ∧ (eta : ZMod p) ≠ 0 ∧ (A.D : ZMod p) ≠ 0 := by
  have cast_ne {n : ℕ} (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt hn hnp)
  exact ⟨by omega, cast_ne A.eta_pos (by omega), cast_ne A.dpos (by omega)⟩

end RadiusData

/-- Choose the common order for given slopes. There is no square-class independence hypothesis. -/
theorem exists_radiusData {K a eta : ℕ} (ha : 0 < a) (hη : 0 < eta) (eps : Fin K → ℤ)
    (heps : ∀ i, eps i = 1 ∨ eps i = -1) : Nonempty (RadiusData K a eta eps) := by
  obtain ⟨O⟩ := Branch.exists_radicalOrder (radiusRadicand a eta eps)
  exact ⟨⟨O, ha, hη, heps⟩⟩

/-- Choose the slopes, reduced residue class, and common order together. Primes in the
class have both the signs needed for flatness and evaluations of the *same* order. -/
theorem exists_radiusData_on_progression (K : ℕ) (eps : Fin K → ℤ)
    (heps : ∀ i, eps i = 1 ∨ eps i = -1) :
    ∃ (a eta q b : ℕ) (A : RadiusData K a eta eps),
      eta = a + K ∧ 0 < q ∧ 0 < b ∧ b < q ∧ Nat.Coprime b q ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ b [MOD q] →
        legendreSym p eta = -1 ∧ (∀ i : Fin K, legendreSym p (a + i.val : ℕ) = eps i) ∧
        Nonempty (A.carrier →+* ZMod p) := by
  obtain ⟨a, eta, q, b, ha, hη, heq, hq, hb, hbq, hcop, _, hclass⟩ :=
    exists_prescribed_legendre_pattern K eps heps
  obtain ⟨A⟩ := exists_radiusData ha hη eps heps
  refine ⟨a, eta, q, b, A, heq, hq, hb, hbq, hcop, ?_⟩
  intro p _ hp
  obtain ⟨h₁, h₂⟩ := hclass p hp
  exact ⟨h₁, h₂, A.eval_of_signs p h₁ h₂⟩

end Erdos66.RawMask
