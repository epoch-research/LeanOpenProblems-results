import Submission.RootMean.RootCount

/-!
Prime-power root counts for integer polynomials separable over the rationals.
The bad-prime bound is obtained from an integral Bézout identity and Taylor's
formula; it does not assume that the reduction modulo the prime is separable.
-/

open Polynomial

namespace RootMean975

/-- Separability over `ℚ` supplies a nonzero integer in the ideal `(f, f')`. -/
theorem exists_int_bezout_of_separable {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ A B : ℤ[X], A * f + B * f.derivative = C D := by
  by_cases hd : f.natDegree = 0
  · have hfc : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hd
    refine ⟨f.coeff 0, ?_, 1, 0, by simpa using hfc⟩
    intro hc
    apply hf.ne_zero
    rw [hfc, hc, C_0, Polynomial.map_zero]
  · have hD : f.resultant f.derivative ≠ 0 := by
      intro hz
      have hr := resultant_ne_zero (f.map (Int.castRingHom ℚ))
        ((f.map (Int.castRingHom ℚ)).derivative) hf
      apply hr
      rw [derivative_map, natDegree_map_eq_of_injective Int.cast_injective,
        natDegree_map_eq_of_injective Int.cast_injective, resultant_map_map, hz, map_zero]
    obtain ⟨A, B, _, _, hAB⟩ :=
      exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl (Or.inl hd)
    exact ⟨_, hD, A, B, by simpa only [mul_comm] using hAB⟩

/-- Cancellation of a factor with bounded prime-power divisibility. -/
lemma prime_pow_dvd_left_of_not_dvd_right {p k e : ℕ} (hp : p.Prime)
    {a b : ℤ} (hab : (p : ℤ) ^ k ∣ a * b)
    (hb : ¬ (p : ℤ) ^ (e + 1) ∣ b) : (p : ℤ) ^ (k - e) ∣ a := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases ha0 : a = 0
  · simp [ha0]
  have hb0 : b ≠ 0 := by
    intro h
    exact hb (h ▸ dvd_zero _)
  have ha' : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
  have hb' : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
  have hbval : padicValNat p b.natAbs ≤ e := by
    have : ¬ p ^ (e + 1) ∣ b.natAbs := by
      simpa only [← Int.natCast_dvd, Nat.cast_pow] using hb
    have := (padicValNat_dvd_iff_le hb').not.mp this
    omega
  have hab' : p ^ k ∣ a.natAbs * b.natAbs := by
    simpa only [← Int.natAbs_mul, ← Int.natCast_dvd, Nat.cast_pow] using hab
  have hk := (padicValNat_dvd_iff_le (mul_ne_zero ha' hb')).mp hab'
  rw [padicValNat.mul ha' hb'] at hk
  have hka : p ^ (k - e) ∣ a.natAbs :=
    (padicValNat_dvd_iff_le ha').mpr (by omega)
  simpa only [← Int.natCast_dvd, Nat.cast_pow] using hka

/-- Roots in one class modulo `p^(e+1)` agree modulo `p^(k-e)`.
Only `p^(e+1) ∤ D`, not an exact valuation computation, is needed. -/
theorem prime_pow_root_separation {f A B : ℤ[X]} {D : ℤ}
    (hAB : A * f + B * f.derivative = C D)
    {p e k : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ^ (e + 1) ∣ D)
    (hk : e + 1 ≤ k) {u v : ℤ}
    (hu : (p : ℤ) ^ k ∣ f.eval u) (hv : (p : ℤ) ^ k ∣ f.eval v)
    (huv : (p : ℤ) ^ (e + 1) ∣ u - v) :
    (p : ℤ) ^ (k - e) ∣ u - v := by
  have hderiv : ¬ (p : ℤ) ^ (e + 1) ∣ f.derivative.eval v := by
    intro hd
    apply hD
    have heval := congrArg (fun g : ℤ[X] => g.eval v) hAB
    simp only [eval_add, eval_mul, eval_C] at heval
    rw [← heval]
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ hk).trans hv) _)
      (dvd_mul_of_dvd_right hd _)
  obtain ⟨H, hH⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add v (u - v)
  have hTaylor : f.eval u - f.eval v =
      (u - v) * (f.derivative.eval v + (u - v) * H) := by
    rw [show v + (u - v) = u by ring] at hH
    linear_combination -hH
  apply prime_pow_dvd_left_of_not_dvd_right hp (a := u - v)
    (b := f.derivative.eval v + (u - v) * H)
  · rw [← hTaylor]
    exact dvd_sub hu hv
  · intro h
    apply hderiv
    simpa only [add_sub_cancel_right] using
      (dvd_sub h (dvd_mul_of_dvd_left huv H))

/-- An explicit bound valid also at primes dividing the Bézout constant. -/
theorem rho_prime_pow_le_of_bezout {f A B : ℤ[X]} {D : ℤ}
    (hAB : A * f + B * f.derivative = C D)
    {p e : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ^ (e + 1) ∣ D) (k : ℕ) :
    rho f (p ^ k) ≤ p ^ (2 * e + 1) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_cases hk : k ≤ 2 * e + 1
  · exact (rho_le_modulus f _).trans (Nat.pow_le_pow_right hp.pos hk)
  have hek : e ≤ k := by omega
  have hsum : e + (k - e) = k := Nat.add_sub_of_le hek
  let encode : RootsMod f (p ^ k) → ZMod (p ^ (e + 1)) × Fin (p ^ e) :=
    fun r => ((r.1.val : ZMod (p ^ (e + 1))), ⟨r.1.val / p ^ (k - e), by
      apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
      rw [← pow_add, hsum]
      exact r.1.val_lt⟩)
  have hinj : Function.Injective encode := by
    intro r s hrs
    have hlo : r.1.val ≡ s.1.val [MOD p ^ (e + 1)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Prod.fst hrs)
    have hhi : r.1.val / p ^ (k - e) = s.1.val / p ^ (k - e) :=
      congrArg (fun x => (Prod.snd x).val) hrs
    have hroot (r : RootsMod f (p ^ k)) : (p : ℤ) ^ k ∣ f.eval (r.1.val : ℤ) := by
      rw [← Nat.cast_pow]
      apply (eval₂_intCast_eq_zero_iff_dvd f _ _).mp
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using r.2
    have hsep := prime_pow_root_separation hAB hp hD (by omega : e + 1 ≤ k)
      (hroot s) (hroot r) (by simpa only [Nat.cast_pow] using hlo.dvd)
    have hmod : r.1.val % p ^ (k - e) = s.1.val % p ^ (k - e) := by
      apply Nat.modEq_iff_dvd.mpr
      simpa only [Nat.cast_pow] using hsep
    apply Subtype.ext
    apply ZMod.val_injective
    have hr := Nat.mod_add_div r.1.val (p ^ (k - e))
    have hs := Nat.mod_add_div s.1.val (p ^ (k - e))
    rw [hmod, hhi] at hr
    exact hr.symm.trans hs
  have hcard := Nat.card_le_card_of_injective encode hinj
  have hexp : e + 1 + e = 2 * e + 1 := by omega
  simpa only [rho, Nat.card_prod, Nat.card_zmod, Nat.card_fin, ← pow_add, hexp] using hcard

/-- Every prime has a uniform bound on the number of roots modulo its powers,
provided the integer polynomial is separable over `ℚ`. This includes `k = 0`. -/
theorem rho_prime_pow_bounded_of_separable {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    ∃ C : ℕ, ∀ k : ℕ, rho f (p ^ k) ≤ C := by
  obtain ⟨D, hD, A, B, hAB⟩ := exists_int_bezout_of_separable hf
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p ^ (2 * padicValNat p D.natAbs + 1), fun k => ?_⟩
  apply rho_prime_pow_le_of_bezout hAB hp _ k
  simpa only [← Int.natCast_dvd, Nat.cast_pow] using
    (pow_succ_padicValNat_not_dvd (p := p) (Int.natAbs_ne_zero.mpr hD))

/-- In particular, nonconstant irreducible integer polynomials satisfy the
all-prime uniform prime-power bound. -/
theorem rho_prime_pow_bounded_of_irreducible {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) {p : ℕ} (hp : p.Prime) :
    ∃ C : ℕ, ∀ k : ℕ, rho f (p ^ k) ≤ C :=
  rho_prime_pow_bounded_of_separable (separable_rat_map hf hd) hp

/-- Reduction of a congruence root along a divisibility of moduli. -/
def rootsModReduction (f : ℤ[X]) {m n : ℕ} (h : m ∣ n) :
    RootsMod f n → RootsMod f m := fun r =>
  ⟨ZMod.castHom h (ZMod m) r.1, by
    rw [← f.ringHom_eval₂_intCastRingHom (ZMod.castHom h (ZMod m)), r.2, map_zero]⟩

lemma dvd_eval_root_val {f : ℤ[X]} {d : ℕ} [NeZero d] (r : RootsMod f d) :
    (d : ℤ) ∣ f.eval (r.1.val : ℤ) := by
  apply (eval₂_intCast_eq_zero_iff_dvd f _ _).mp
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using r.2

lemma not_dvd_derivative_eval_of_bezout {f A B : ℤ[X]} {D : ℤ}
    (hAB : A * f + B * f.derivative = C D) {d u : ℤ}
    (hD : ¬ d ∣ D) (hu : d ∣ f.eval u) : ¬ d ∣ f.derivative.eval u := by
  intro hd
  apply hD
  have heval := congrArg (fun g : ℤ[X] => g.eval u) hAB
  simp only [eval_add, eval_mul, eval_C] at heval
  rw [← heval]
  exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hd _)

/-- The elementary simple-root Hensel step, expressed using integer representatives. -/
theorem exists_lift_prime_pow_root {f : ℤ[X]} {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) {u : ℤ} (hu : (p : ℤ) ^ k ∣ f.eval u)
    (hd : ¬ (p : ℤ) ∣ f.derivative.eval u) :
    ∃ v : ℤ, (p : ℤ) ^ (k + 1) ∣ f.eval v ∧ (p : ℤ) ^ k ∣ v - u := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := hu
  have hd' : ((f.derivative.eval u : ℤ) : ZMod p) ≠ 0 := by
    intro h
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  let t : ZMod p := -(b : ZMod p) / ((f.derivative.eval u : ℤ) : ZMod p)
  have ht : (p : ℤ) ∣ b + f.derivative.eval u * (t.val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    dsimp [t]
    field_simp
    ring
  refine ⟨u + (p : ℤ) ^ k * (t.val : ℤ), ?_, by simp⟩
  obtain ⟨H, hH⟩ :=
    f.exists_mul_sq_add_linear_part_eq_eval_add u ((p : ℤ) ^ k * (t.val : ℤ))
  have hlin : (p : ℤ) ^ (k + 1) ∣
      f.derivative.eval u * ((p : ℤ) ^ k * (t.val : ℤ)) + f.eval u := by
    have hmul := mul_dvd_mul_left ((p : ℤ) ^ k) ht
    rw [← pow_succ] at hmul
    convert hmul using 1 <;> first | rfl | (rw [hb]; ring)
  have hquad : (p : ℤ) ^ (k + 1) ∣ H * ((p : ℤ) ^ k * (t.val : ℤ)) ^ 2 := by
    have hpow : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (2 * k) :=
      pow_dvd_pow _ (by omega)
    have heq : H * ((p : ℤ) ^ k * (t.val : ℤ)) ^ 2 =
        (p : ℤ) ^ (2 * k) * (H * (t.val : ℤ) ^ 2) := by
      rw [mul_pow, pow_mul']
      ring
    rw [heq]
    exact dvd_mul_of_dvd_left hpow _
  rw [← hH, add_assoc]
  exact dvd_add hquad hlin

/-- Away from the Bézout constant, reduction is a bijection on roots between
successive positive prime-power moduli. -/
theorem rootsModReduction_prime_pow_bijective {f A B : ℤ[X]} {D : ℤ}
    (hAB : A * f + B * f.derivative = C D) {p k : ℕ} (hp : p.Prime)
    (hD : ¬ (p : ℤ) ∣ D) (hk : 1 ≤ k) :
    Function.Bijective (rootsModReduction f (pow_dvd_pow p (Nat.le_succ k))) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro r s hrs
    have hlo : r.1.val ≡ s.1.val [MOD p ^ k] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [rootsModReduction, ZMod.castHom_apply, ZMod.cast_eq_val] using
        congrArg Subtype.val hrs
    have hroot (r : RootsMod f (p ^ (k + 1))) :
        (p : ℤ) ^ (k + 1) ∣ f.eval (r.1.val : ℤ) := by
      simpa only [Nat.cast_pow] using dvd_eval_root_val r
    have hlo' : (p : ℤ) ^ (0 + 1) ∣ (s.1.val : ℤ) - (r.1.val : ℤ) := by
      exact (pow_dvd_pow (p : ℤ) hk).trans (by
        simpa only [Nat.cast_pow] using hlo.dvd)
    have hsep := prime_pow_root_separation hAB hp (e := 0) (by simpa using hD)
      (by omega : 0 + 1 ≤ k + 1) (hroot s) (hroot r) hlo'
    apply Subtype.ext
    have heq : (r.1.val : ZMod (p ^ (k + 1))) = (s.1.val : ZMod (p ^ (k + 1))) := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      apply Nat.modEq_iff_dvd.mpr
      simpa only [Nat.sub_zero, Nat.cast_pow] using hsep
    simpa only [ZMod.natCast_zmod_val] using heq
  · intro r
    have hu : (p : ℤ) ^ k ∣ f.eval (r.1.val : ℤ) := by
      simpa only [Nat.cast_pow] using dvd_eval_root_val r
    have hpk : (p : ℤ) ∣ (p : ℤ) ^ k := by
      simpa only [pow_one] using pow_dvd_pow (p : ℤ) hk
    have hd : ¬ (p : ℤ) ∣ f.derivative.eval (r.1.val : ℤ) :=
      not_dvd_derivative_eval_of_bezout hAB hD (hpk.trans hu)
    obtain ⟨v, hv, hvu⟩ := exists_lift_prime_pow_root hp hk hu hd
    refine ⟨⟨(v : ZMod (p ^ (k + 1))), ?_⟩, ?_⟩
    · apply (eval₂_intCast_eq_zero_iff_dvd f _ _).mpr
      simpa only [Nat.cast_pow] using hv
    · apply Subtype.ext
      change ZMod.castHom _ (ZMod (p ^ k)) (v : ZMod (p ^ (k + 1))) = r.1
      rw [map_intCast]
      have heq : ((r.1.val : ℤ) : ZMod (p ^ k)) = (v : ZMod (p ^ k)) := by
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        simpa only [Nat.cast_pow] using hvu
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using heq.symm

/-- Exact stability of root counts at a prime not dividing a Bézout constant. -/
theorem rho_prime_pow_eq_of_bezout {f A B : ℤ[X]} {D : ℤ}
    (hAB : A * f + B * f.derivative = C D) {p : ℕ} (hp : p.Prime)
    (hD : ¬ (p : ℤ) ∣ D) {k : ℕ} (hk : 1 ≤ k) : rho f (p ^ k) = rho f p := by
  induction k, hk using Nat.le_induction with
  | base => simp only [pow_one]
  | succ k hk ih =>
    exact (Nat.card_eq_of_bijective _
      (rootsModReduction_prime_pow_bijective hAB hp hD hk)).trans ih

/-- A single nonzero integer contains all exceptional primes for root-count
stability. No irreducibility or monicity is required beyond rational separability. -/
theorem exists_good_prime_stability_of_separable {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
      ∀ k : ℕ, 1 ≤ k → rho f (p ^ k) = rho f p := by
  obtain ⟨D, hD, A, B, hAB⟩ := exists_int_bezout_of_separable hf
  exact ⟨D, hD, fun _ hp hpD _ hk => rho_prime_pow_eq_of_bezout hAB hp hpD hk⟩

/-- Good-prime stability for every nonconstant irreducible integer polynomial. -/
theorem exists_good_prime_stability_of_irreducible {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
      ∀ k : ℕ, 1 ≤ k → rho f (p ^ k) = rho f p :=
  exists_good_prime_stability_of_separable (separable_rat_map hf hd)

/-- The exceptional primes can equivalently be packaged as an actual finite set. -/
theorem exists_finite_bad_primes_of_separable {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
      ∀ k : ℕ, 1 ≤ k → rho f (p ^ k) = rho f p := by
  obtain ⟨D, hD, hstable⟩ := exists_good_prime_stability_of_separable hf
  refine ⟨D.natAbs.primeFactors, fun p hp hnot k hk => hstable p hp ?_ k hk⟩
  intro hpD
  exact hnot (hp.mem_primeFactors (Int.natCast_dvd.mp hpD) (Int.natAbs_ne_zero.mpr hD))

/-- A common nonzero integer simultaneously controls the good and bad primes. -/
theorem exists_prime_power_root_control_of_separable {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ D : ℤ, D ≠ 0 ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ,
        rho f (p ^ k) ≤ p ^ (2 * padicValNat p D.natAbs + 1)) ∧
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D → ∀ k : ℕ, 1 ≤ k →
        rho f (p ^ k) = rho f p) := by
  obtain ⟨D, hD, A, B, hAB⟩ := exists_int_bezout_of_separable hf
  refine ⟨D, hD, ?_, fun _ hp hpD _ hk => rho_prime_pow_eq_of_bezout hAB hp hpD hk⟩
  intro p hp k
  let : Fact p.Prime := ⟨hp⟩
  apply rho_prime_pow_le_of_bezout hAB hp _ k
  simpa only [← Int.natCast_dvd, Nat.cast_pow] using
    (pow_succ_padicValNat_not_dvd (p := p) (Int.natAbs_ne_zero.mpr hD))

end RootMean975
