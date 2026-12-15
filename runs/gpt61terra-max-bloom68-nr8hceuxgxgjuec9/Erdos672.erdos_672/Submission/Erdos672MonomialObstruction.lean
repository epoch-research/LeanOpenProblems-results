import Submission.Erdos672ReductionObstruction

/-!
# Coprime-degree obstruction with a root-coordinate multiplier

The norm argument can be sharpened to handle a rational monomial in the
adjoined root.  If `q^n = F` in an extension of degree `n` coprime to `m`,
then an element `A*q^r` is an `m`th power in the extension exactly when a
particular rational function `A/F^(a*r)` is already an `m`th power in the
base field, where `n*a+1=m*b`.

No assertion about arbitrary witness-specific arithmetic operations or
arbitrary rational functions is made.  The application to individual AP
block factors via linear-factor valuations is in the report.
-/

set_option maxHeartbeats 0

namespace Erdos672MonomialObstruction

/-- Removing a power of an adjoined root from an `m`th-power question.
This is an equivalence; it needs the degree, coprimality and nonzero
hypotheses, not merely the fact that an `n`th root is present. -/
theorem coprime_root_monomial_criterion {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L]
    (m a b r : ℕ) (hm : 0 < m)
    (hcop : m.Coprime (Module.finrank K L))
    (hbez : (Module.finrank K L)*a+1=m*b)
    (A F : K) (q : L) (hF : F ≠ 0)
    (hq : q^(Module.finrank K L) = algebraMap K L F) :
    (∃ z : L, z^m = (algebraMap K L A)*q^r) ↔
      ∃ w : K, w^m = A/F^(a*r) := by
  let ι := algebraMap K L
  have hFmap : ι F ≠ 0 := (map_ne_zero ι).mpr hF
  have hq0 : q ≠ 0 := by
    intro h0
    have hn : 0 < Module.finrank K L := Module.finrank_pos
    simp [h0, hn.ne'] at hq
    exact hFmap hq.symm
  have hqF : q*(ι F)^a=(q^b)^m := by
    calc
      q*(ι F)^a = q*(q^(Module.finrank K L))^a := by rw [hq]
      _ = q^((Module.finrank K L)*a+1) := by rw [←pow_mul, pow_succ]; ring
      _ = (q^b)^m := by rw [hbez, ←pow_mul, Nat.mul_comm m b]
  have hqr : q^r*(ι F)^(a*r)=(q^(b*r))^m := by
    calc
      q^r*(ι F)^(a*r) = (q*(ι F)^a)^r := by rw [mul_pow, ←pow_mul]
      _ = ((q^b)^m)^r := by rw [hqF]
      _ = q^(b*m*r) := by simp only [←pow_mul]
      _ = q^((b*r)*m) := by congr 1; ring
      _ = (q^(b*r))^m := by rw [←pow_mul]
  have hqpow : (q^(b*r))^m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq0)
  have hFpow : (ι F)^(a*r) ≠ 0 := pow_ne_zero _ hFmap
  constructor
  · rintro ⟨z,hz⟩
    have hp : (z/q^(b*r))^m = ι (A/F^(a*r)) := by
      change (z/q^(b*r))^m = (algebraMap K L) (A/F^(a*r))
      rw [div_pow, map_div₀, map_pow]
      apply (div_eq_div_iff hqpow hFpow).mpr
      rw [hz]
      calc
        (ι A*q^r)*(ι F)^(a*r) = ι A*(q^r*(ι F)^(a*r)) := by ring
        _ = ι A*(q^(b*r))^m := by rw [hqr]
    exact Erdos672ReductionObstruction.no_new_coprime_degree_powers m hm hcop
      (A/F^(a*r)) (z/q^(b*r)) hp
  · rintro ⟨w,hw⟩
    refine ⟨ι w*q^(b*r), ?_⟩
    have hw' : (ι w)^m = ι A/(ι F)^(a*r) := by
      change ((algebraMap K L) w)^m = (algebraMap K L) A/((algebraMap K L) F)^(a*r)
      rw [←map_pow, hw, map_div₀, map_pow]
    rw [mul_pow, hw', ←hqr]
    field_simp <;> rfl

/-- If two integer-valued power-exponent maps differ by one on the reduced
base-field expression, the root-coordinate monomial cannot be an `m`th
power.  In the AP application these maps are the valuations at a selected
and an unselected linear factor. -/
theorem coprime_root_monomial_no_power_of_two_exponents
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (m a b r : ℕ) (hm : 1 < m)
    (hcop : m.Coprime (Module.finrank K L))
    (hbez : (Module.finrank K L)*a+1=m*b)
    (A F : K) (q : L) (hF : F ≠ 0)
    (hq : q^(Module.finrank K L) = algebraMap K L F)
    (v₁ v₂ : K → ℤ)
    (hpow₁ : ∀ x, v₁ (x^m)=(m : ℤ)*v₁ x)
    (hpow₂ : ∀ x, v₂ (x^m)=(m : ℤ)*v₂ x)
    (hdiff : v₁ (A/F^(a*r)) = v₂ (A/F^(a*r))+1) :
    ¬ ∃ z : L, z^m = (algebraMap K L A)*q^r := by
  intro hz
  obtain ⟨w,hw⟩ := (coprime_root_monomial_criterion m a b r (by omega)
    hcop hbez A F q hF hq).mp hz
  have h₁ := hpow₁ w
  have h₂ := hpow₂ w
  rw [hw] at h₁ h₂
  have heq : (m : ℤ)*(v₁ w-v₂ w)=1 := by
    calc
      (m : ℤ)*(v₁ w-v₂ w) = v₁ (A/F^(a*r))-v₂ (A/F^(a*r)) := by rw [h₁,h₂]; ring
      _ = 1 := by omega
  have hdivZ : (m : ℤ) ∣ (1 : ℤ) := ⟨v₁ w-v₂ w, heq.symm⟩
  have hdivN : m ∣ 1 := Int.natCast_dvd_natCast.mp hdivZ
  have : m=1 := Nat.dvd_one.mp hdivN
  omega

#print axioms coprime_root_monomial_no_power_of_two_exponents


#print axioms coprime_root_monomial_criterion

end Erdos672MonomialObstruction
