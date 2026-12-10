import FormalConjecturesUtil

/-! # Thinning probabilities constant on coarse quotient fibers -/
namespace Erdos66.Calibration

/-- Beginning of the length-`P` block containing `x`. -/
def lower (P x : ℕ) : ℕ := x / P * P

theorem lower_le (P x : ℕ) : lower P x ≤ x := Nat.div_mul_le_self ..

theorem lt_lower_add {P x : ℕ} (hP : 0 < P) : x < lower P x + P := by
  have h := Nat.mod_add_div x P
  have h' := Nat.mod_lt x hP
  dsimp [lower]
  rw [Nat.mul_comm P (x / P)] at h
  omega

theorem le_lower_of_dvd {Q P x : ℕ} (h : P ∣ Q) (hx : Q ≤ x) : Q ≤ lower P x := by
  obtain ⟨t,rfl⟩ := h
  by_cases hP : P=0
  · simp [hP]
  · rw [lower, Nat.mul_comm P]
    exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hP)).2
      ((Nat.mul_comm _ _).trans_le hx))

theorem lower_slow {Q P x : ℕ} {ε : ℝ} (hP : 0<P) (hQ : Q ≤ lower P x)
    (hε : 0 ≤ ε) (h : (P:ℝ) ≤ ε*Q) :
    (x:ℝ) ≤ (1+ε)*(lower P x:ℝ) := by
  have hx : (x:ℝ) ≤ (lower P x:ℝ)+P := by exact_mod_cast (lt_lower_add (x:=x) hP).le
  have hQ' : (Q:ℝ) ≤ lower P x := by exact_mod_cast hQ
  nlinarith [mul_le_mul_of_nonneg_left hQ' hε]

/-- C is the inverse of the deterministic mask density. -/
noncomputable def prob (arc : ℕ → ℝ) (C : ℝ) (P x : ℕ) : ℝ :=
  min 1 (C * arc (lower P x) * Real.sqrt (Real.log (lower P x)))

theorem prob_eq_of_quot_eq {P x y : ℕ} (h : x/P=y/P) (arc : ℕ → ℝ) (C : ℝ) :
    prob arc C P x = prob arc C P y := by simp [prob,lower,h]

theorem prob_nonneg {arc : ℕ → ℝ} (hnn : ∀a, 0 ≤ arc a) {C : ℝ} (hC : 0 ≤ C) (P x : ℕ) :
    0 ≤ prob arc C P x := le_min zero_le_one (mul_nonneg (mul_nonneg hC (hnn _)) (Real.sqrt_nonneg _))

theorem prob_le_one (arc : ℕ → ℝ) (C : ℝ) (P x : ℕ) : prob arc C P x ≤ 1 := min_le_left ..

private theorem log_natCast_nonneg (z : ℕ) : 0 ≤ Real.log (z:ℝ) := by
  by_cases h : z=0
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

private theorem log_mono_nat {z x : ℕ} (h : z ≤ x) : Real.log (z:ℝ) ≤ Real.log (x:ℝ) := by
  by_cases hz : z=0
  · simpa [hz] using log_natCast_nonneg x
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast h)

/-- A bound uniform across an epoch. -/
theorem prob_sq_mul_le {arc : ℕ → ℝ} (hnn : ∀a, 0 ≤ arc a)
    (harc : ∀a, (arc a)^2*((a:ℝ)+1) ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) {P Q U x : ℕ} (hQ : Q ≤ lower P x) (hx : x ≤ U) :
    (prob arc C P x)^2*(Q:ℝ) ≤ C^2 * Real.log (U:ℝ) := by
  let z := lower P x
  have hlog : 0 ≤ Real.log (z:ℝ) := log_natCast_nonneg z
  have hq : (Q:ℝ) ≤ (z:ℝ)+1 := by
    have : (Q:ℝ) ≤ z := by exact_mod_cast hQ
    linarith
  have hr : prob arc C P x ≤ C * arc z * Real.sqrt (Real.log (z:ℝ)) := min_le_right ..
  have hsq : (prob arc C P x)^2 ≤ (C * arc z * Real.sqrt (Real.log (z:ℝ)))^2 :=
    pow_le_pow_left₀ (prob_nonneg hnn hC ..) hr 2
  have ha : (arc z)^2 * (Q:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans (harc z)
  calc
    _ ≤ (C * arc z * Real.sqrt (Real.log (z:ℝ)))^2 * Q :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = ((arc z)^2 * Q) * (C^2 * Real.log (z:ℝ)) := by rw [mul_pow, mul_pow,Real.sq_sqrt hlog]; ring
    _ ≤ C^2 * Real.log (z:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg C) hlog)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_mono_nat ((lower_le P x).trans hx)) (sq_nonneg _)

theorem prob_sq_mul_le_free {arc : ℕ → ℝ} (hnn : ∀a, 0 ≤ arc a)
    (harc : ∀a, (arc a)^2*((a:ℝ)+1) ≤ 1) {C E H : ℝ} (hC : 0 ≤ C)
    (hE : 0 ≤ E) {P Q U x : ℕ} (hQ : Q ≤ lower P x)
    (hx : x ≤ U) (hmask : C^2*E ≤ (P:ℝ)) (hfree : (P:ℝ)*H ≤ Q) (hP : 0<P) :
    (prob arc C P x)^2 * (E*H) ≤ Real.log (U:ℝ) := by
  have hp := prob_sq_mul_le hnn harc hC hQ hx
  have hlog := log_natCast_nonneg U
  have hpreal : (0:ℝ) < P := by exact_mod_cast hP
  apply le_of_mul_le_mul_right _ hpreal
  calc
    _ = ((prob arc C P x)^2 * ((P:ℝ)*H)) * E := by ring
    _ ≤ ((prob arc C P x)^2 * Q) * E := by gcongr
    _ ≤ (C^2 * Real.log (U:ℝ)) * E := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hmask hlog]

/-- The clamp at 1 is inactive when free scales dominate the logarithm. -/
theorem prob_eq_unclamped {arc : ℕ → ℝ} (harc : ∀a, (arc a)^2*((a:ℝ)+1) ≤ 1)
    {P Q U x : ℕ} {C : ℝ} (hQ : Q ≤ lower P x) (hx : x ≤ U)
    (hsep : C^2 * Real.log (U:ℝ) ≤ Q) :
    prob arc C P x = C * arc (lower P x) * Real.sqrt (Real.log (lower P x)) := by
  apply min_eq_right
  let z := lower P x
  have h1 := harc z
  have hlog := log_natCast_nonneg z
  have hlog' := log_mono_nat (h := (lower_le P x).trans hx)
  have hq : (Q:ℝ) ≤ (z:ℝ)+1 := by
    have : (Q:ℝ) ≤ z := by exact_mod_cast hQ
    linarith
  have hbound : (C * arc z * Real.sqrt (Real.log (z:ℝ)))^2 ≤ 1 := calc
    _ = (arc z)^2 * (C^2 * Real.log (z:ℝ)) := by rw [mul_pow, mul_pow, Real.sq_sqrt hlog]; ring
    _ ≤ (arc z)^2 * ((z:ℝ)+1) := by
      gcongr
      exact (mul_le_mul_of_nonneg_left hlog' (sq_nonneg C)).trans (hsep.trans hq)
    _ ≤ 1 := h1
  change C * arc z * Real.sqrt _ ≤ 1
  nlinarith

/-- Relative two-sided error per input in the near range, with a common reference n. -/
theorem prob_near {arc : ℕ → ℝ} (hnn : ∀a, 0 ≤ arc a)
    (hanti : Antitone arc) (hreg : Monotone fun (a : ℕ) ↦ (a:ℝ)*arc a)
    (harc : ∀a, (arc a)^2*((a:ℝ)+1) ≤ 1)
    {C ε : ℝ} (hC : 0 ≤ C) (he : 0≤ε) (he1 : ε≤1) {P Q U n x : ℕ}
    (hQ : Q ≤ lower P x) (hx : x ≤ U) (hxn : x≤n)
    (hsep : C^2 * Real.log (U:ℝ) ≤ Q) (hP : 0<P) (hslow : (P:ℝ) ≤ ε*Q)
    (hnear : (1-ε)*Real.log (n:ℝ) ≤ Real.log (Q:ℝ)) :
    (1-ε) * (C * arc x * Real.sqrt (Real.log (n:ℝ))) ≤ prob arc C P x ∧
    prob arc C P x ≤ (1+ε) * (C * arc x * Real.sqrt (Real.log (n:ℝ))) := by
  rw [prob_eq_unclamped harc hQ hx hsep]
  let z := lower P x
  have he' : 0≤1-ε := sub_nonneg.mpr he1
  have hln : (1-ε)^2 * Real.log (n:ℝ) ≤ Real.log (z:ℝ) := calc
    _ ≤ (1-ε) * Real.log (n:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg n)
      nlinarith [mul_nonneg he he']
    _ ≤ _ := hnear.trans (log_mono_nat hQ)
  have hs : (1-ε)*Real.sqrt (Real.log (n:ℝ)) ≤ Real.sqrt (Real.log (z:ℝ)) := by
    have hi := Real.sqrt_le_sqrt hln
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq he'] at hi
    exact hi
  have hsz := Real.sqrt_le_sqrt (log_mono_nat ((lower_le P x).trans hxn))
  have harca : arc x ≤ arc z := hanti (lower_le ..)
  have harcz : arc z ≤ (1+ε)*arc x := by
    have h1 := hreg (lower_le P x)
    have h2 := mul_le_mul_of_nonneg_right (lower_slow hP hQ he hslow) (hnn x)
    change (z:ℝ)*arc z ≤ (x:ℝ)*arc x at h1
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hslow; omega
    have hz0 : 0<z := lt_of_lt_of_le (Nat.pos_of_ne_zero hQ0) hQ
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hz0 : (0:ℝ)<z)
    nlinarith only [h1,h2]
  constructor
  · calc _ = (C * arc x)*((1-ε)*Real.sqrt (Real.log (n:ℝ))) := by ring
         _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left harca hC) hs (by positivity) (mul_nonneg hC (hnn z))
  · calc _ ≤ (C * ((1+ε)*arc x)) * Real.sqrt (Real.log (n:ℝ)) :=
           mul_le_mul (mul_le_mul_of_nonneg_left harcz hC) hsz (by positivity) (mul_nonneg hC (mul_nonneg (by linarith) (hnn x)))
         _ = _ := by ring

theorem pair_calibrated {p q A B ε : ℝ} (hA : 0≤A) (hB : 0≤B) (hε : 0≤ε) (hε1 : ε≤1)
    (hp : (1-ε)*A ≤ p ∧ p≤(1+ε)*A) (hq : (1-ε)*B ≤ q ∧ q≤(1+ε)*B) :
    |p*q-A*B| ≤ (3*ε)*(A*B) := by
  have he0 : 0 ≤ 1-ε := by linarith
  have hq0 : 0 ≤ q := (mul_nonneg he0 hB).trans hq.1
  have hlo := mul_le_mul hp.1 hq.1 (mul_nonneg he0 hB) ((mul_nonneg he0 hA).trans hp.1)
  have hhi := mul_le_mul hp.2 hq.2 hq0 (mul_nonneg (by linarith) hA)
  have hAB := mul_nonneg hA hB
  have hpow : ε^2 ≤ ε := by nlinarith [mul_nonneg hε he0]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg ε) hAB, mul_le_mul_of_nonneg_right hpow hAB, mul_nonneg hε hAB]

end Erdos66.Calibration
