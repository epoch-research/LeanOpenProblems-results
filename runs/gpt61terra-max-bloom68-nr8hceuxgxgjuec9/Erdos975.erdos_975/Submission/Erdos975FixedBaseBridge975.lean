import Submission.Erdos975FiniteHeads975
import Submission.Erdos975TwoSidedWeak975

/-!
# Fixed power-base transfer for the literal Erdős 975 sum

For an admissible polynomial, convergence of each occurring fixed-base term
plus an eventually vanishing large-base event bound implies the specification
with some positive constant. The eventual positive lower bound is already
proved independently. The two analytic hypotheses remain unproved here;
this module does not prove or disprove the unrestricted theorem.

The specification is imported only for its definition through the existing
lower-bound module. The displayed theorems do not depend on either admitted
specification declaration; their axiom audits are printed at the end.
-/

open Finset ArithmeticFunction Filter Polynomial Real
open scoped ArithmeticFunction.sigma ArithmeticFunction.omega Topology
namespace Erdos975FixedBaseBridge975
open Erdos975FiniteHeads975

/-- Natural-part polynomial values, including nonpositive inputs. -/
noncomputable def values (f : ℤ[X]) (n : ℕ) : ℕ := ⌊f.eval (n : ℤ)⌋₊
/-- The base actually occurs in a nonzero polynomial value. -/
def BaseOccurs (f : ℤ[X]) (k b : ℕ) : Prop :=
  ∃ n : ℕ, values f n ≠ 0 ∧ b ^ k ∣ values f n

/-- The denominator in the original real-cutoff statement. -/
noncomputable def denominator (x : ℝ) : ℝ := x * Real.log x
/-- Normalized fixed-base contribution; no coprimality is imposed. -/
noncomputable def baseMean (f : ℤ[X]) (k b : ℕ) (x : ℝ) : ℝ :=
  normalizedBase (Iic ⌊x⌋₊) (values f) k b (denominator x)
/-- Normalized total divisor weight on the large-base event. -/
noncomputable def eventMean (f : ℤ[X]) (k T : ℕ) (x : ℝ) : ℝ :=
  normalizedEvent (Iic ⌊x⌋₊) (values f) k T (denominator x)

/-- The finite-sample expression is exactly the original specification sum. -/
lemma full_eq (f : ℤ[X]) (x : ℝ) :
    normalizedFull (Iic ⌊x⌋₊) (values f) (denominator x) =
      Erdos975.Erdos975Sum f x / (x * Real.log x) := by
  simp [normalizedFull, values, denominator, Erdos975.Erdos975Sum]

/-- A base which never divides a nonzero value contributes identically zero. -/
theorem baseMean_eq_zero_of_not_occurs (f : ℤ[X]) (k b : ℕ)
    (hocc : ¬ BaseOccurs f k b) (x : ℝ) : baseMean f k b x = 0 := by
  classical
  have hterm : ∀ n : ℕ, fixedBaseTerm k b (values f n) = 0 := by
    intro n
    by_cases hdiv : b ^ k ∣ values f n
    · have hm : values f n = 0 := by
        by_contra hne
        exact hocc ⟨n, hne, hdiv⟩
      simp [fixedBaseTerm, hm]
    · simp [fixedBaseTerm, hdiv]
  simp [baseMean, normalizedBase, hterm]

/-- If a base occurs, every positive divisor of it occurs as well. -/
theorem baseOccurs_of_dvd (f : ℤ[X]) (k a b : ℕ) (hab : a ∣ b)
    (hocc : BaseOccurs f k b) : BaseOccurs f k a := by
  obtain ⟨n, hn, hpow⟩ := hocc
  exact ⟨n, hn, (pow_dvd_pow_of_dvd hab k).trans hpow⟩

/-- Conditional only: a vanishing event tail and limits of all nonempty
    fixed-base terms yield the original positive-limit assertion. The
    polynomial lower bound is discharged by an independent checked theorem. -/
theorem erdos975_of_fixed_base_limits_and_event_tail (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z)
    (k : ℕ) (hk : 0 < k) (T : ℕ → ℕ) (η : ℕ → ℝ) (r : ℝ → ℝ)
    (hbase : ∀ b, BaseOccurs f k b → ∃ c : ℝ,
      Tendsto (baseMean f k b) atTop (𝓝 c))
    (hη : Tendsto η atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hevent : ∀ j, ∀ᶠ x : ℝ in atTop, eventMean f k (T j) x ≤ η j + r x) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ =>
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c) := by
  obtain ⟨κ, hκ, hlo⟩ := Erdos975TwoSidedWeak975.erdos975_lower_log f hfdeg hirr hpos
  have hden : ∀ᶠ x : ℝ in atTop, 0 < denominator x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    change 0 < x * Real.log x
    exact mul_pos (by linarith) (Real.log_pos (by linarith))
  have hlower : ∀ᶠ x : ℝ in atTop,
      κ ≤ normalizedFull (Iic ⌊x⌋₊) (values f) (denominator x) := by
    filter_upwards [hlo, hden] with x hx hd
    rw [full_eq]
    apply (le_div_iff₀ hd).mpr
    simpa [denominator, mul_assoc] using hx
  have hbaseAll : ∀ b, ∃ c : ℝ, Tendsto (baseMean f k b) atTop (𝓝 c) := by
    classical
    intro b
    by_cases hocc : BaseOccurs f k b
    · exact hbase b hocc
    · refine ⟨0, ?_⟩
      have hz : baseMean f k b = fun _ => 0 := by
        funext x
        exact baseMean_eq_zero_of_not_occurs f k b hocc x
      rw [hz]
      exact tendsto_const_nhds
  obtain ⟨c, hc, hlim⟩ := positive_limit_of_fixed_bases_and_event
    (fun x : ℝ => Iic ⌊x⌋₊) (values f) denominator k hk T η r κ hκ hden
    (fun b => hbaseAll b) hη hr (fun j => hevent j) hlower
  refine ⟨c, hc, ?_⟩
  simpa only [full_eq] using hlim

/-- The first fixed-base term is always active for an eventually positive
    polynomial; it cannot be removed as an empty congruence class. -/
theorem baseOccurs_one (f : ℤ[X]) (k : ℕ)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) : BaseOccurs f k 1 := by
  have hn : ∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ) :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hpos
  obtain ⟨n, hn⟩ := hn.exists
  refine ⟨n, ?_, by simp⟩
  exact Nat.ne_of_gt (Nat.floor_pos.mpr hn)

/-- The first base is exactly the capped/free-divisor core. -/
theorem baseMean_one (f : ℤ[X]) (k : ℕ) (x : ℝ) :
    baseMean f k 1 x =
      ((∑ n ∈ Iic ⌊x⌋₊, Erdos975ExactCorrection975.freeDivisorCount k (values f n) : ℕ) : ℝ) /
        (x * Real.log x) := by
  simp [baseMean, normalizedBase, fixedBaseTerm, denominator]

/-- At square-base truncation the first term is the `2^omega` core, with
    zero handled exactly as in the specification. -/
theorem baseMean_two_one (f : ℤ[X]) (x : ℝ) :
    baseMean f 2 1 x =
      ((∑ n ∈ Iic ⌊x⌋₊,
        if values f n = 0 then 0 else 2 ^ (ω (values f n)) : ℕ) : ℝ) /
          (x * Real.log x) := by
  have hlocal (m : ℕ) : Erdos975ExactCorrection975.freeDivisorCount 2 m =
      if m = 0 then 0 else 2 ^ (ω m) := by
    by_cases hm : m = 0
    · simp [hm]
    · simpa [hm] using Erdos975ExactCorrection975.freeDivisorCount_two m hm
  simp only [baseMean_one, hlocal]

/-- No value of `n^3+2` is divisible by 7. -/
lemma seven_not_dvd_cube_plus_two (n : ℕ) : ¬ 7 ∣ n ^ 3 + 2 := by
  have hb : n % 7 < 7 := Nat.mod_lt n (by decide)
  have hmod : (n ^ 3 + 2) % 7 ≠ 0 := by
    interval_cases hn : n % 7 <;> norm_num [Nat.add_mod, Nat.pow_mod, hn]
  intro hd
  exact hmod (Nat.dvd_iff_mod_eq_zero.mp hd)

/-- The natural-part values of `X^3+2` are the ordinary natural values. -/
lemma cubic_values (n : ℕ) : values ((X : ℤ[X]) ^ 3 + 2) n = n ^ 3 + 2 := by
  have heval : (((X : ℤ[X]) ^ 3 + 2).eval (n : ℤ)) = ((n ^ 3 + 2 : ℕ) : ℤ) := by
    simp
  change ⌊(((X : ℤ[X]) ^ 3 + 2).eval (n : ℤ))⌋₊ = _
  rw [heval]
  exact Nat.floor_natCast _

/-- In this fixed cubic, base 7 never appears at any positive exponent. -/
theorem cubic_inactive (k : ℕ) (hk : 0 < k) :
    ¬ BaseOccurs ((X : ℤ[X]) ^ 3 + 2) k 7 := by
  rintro ⟨n, _, hdiv⟩
  have hpow : 7 ∣ 7 ^ k := dvd_pow_self 7 (Nat.ne_of_gt hk)
  have h7 : 7 ∣ values ((X : ℤ[X]) ^ 3 + 2) n := dvd_trans hpow hdiv
  rw [cubic_values] at h7
  exact seven_not_dvd_cube_plus_two n h7

/-- Thus every base-7 fixed-base term for this cubic is identically zero. -/
theorem cubic_base_seven_zero (k : ℕ) (hk : 0 < k) (x : ℝ) :
    baseMean ((X : ℤ[X]) ^ 3 + 2) k 7 x = 0 :=
  baseMean_eq_zero_of_not_occurs _ _ _ (cubic_inactive k hk) x

/-- Every base divisible by 7 is likewise absent for this cubic. -/
theorem cubic_base_multiple_seven_zero (k b : ℕ) (hk : 0 < k) (hb : 7 ∣ b)
    (x : ℝ) : baseMean ((X : ℤ[X]) ^ 3 + 2) k b x = 0 := by
  apply baseMean_eq_zero_of_not_occurs
  intro hocc
  exact cubic_inactive k hk (baseOccurs_of_dvd _ _ 7 b hb hocc)

#print axioms baseOccurs_of_dvd
#print axioms cubic_base_multiple_seven_zero
#print axioms baseMean_eq_zero_of_not_occurs
#print axioms cubic_inactive
#print axioms cubic_base_seven_zero
#print axioms baseOccurs_one
#print axioms baseMean_one
#print axioms baseMean_two_one
#print axioms full_eq
#print axioms erdos975_of_fixed_base_limits_and_event_tail
end Erdos975FixedBaseBridge975
