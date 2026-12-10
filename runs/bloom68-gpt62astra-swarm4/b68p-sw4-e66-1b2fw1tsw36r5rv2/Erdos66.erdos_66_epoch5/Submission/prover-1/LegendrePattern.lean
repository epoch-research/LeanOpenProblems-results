import FormalConjecturesUtil

/-!
# Prescribing Legendre signs on consecutive slopes

The extra slope `eta = a + K` receives the sign `-1`. Each slope, including
this extra one, has a private prime of multiplicity one.
-/

namespace Erdos66

/-- Private-prime certificates for the slopes `a + i` and the extra slope `eta`. -/
structure LegendrePatternPrivatePrimes (K a eta : ℕ) (Q : Fin K → ℕ) (R : ℕ) : Prop where
  slope_prime : ∀ i, (Q i).Prime
  slope_factorization : ∀ i, (a + i.val).factorization (Q i) = 1
  slope_not_dvd_other : ∀ i j : Fin K, i ≠ j → ¬ Q i ∣ a + j.val
  slope_not_dvd_eta : ∀ i, ¬ Q i ∣ eta
  eta_prime : R.Prime
  eta_factorization : eta.factorization R = 1
  eta_not_dvd_slope : ∀ i : Fin K, ¬ R ∣ a + i.val

private theorem finite_crt {I : Type*} [Fintype I] (r m : I → ℕ)
    (hm : ∀ i, m i ≠ 0) (hc : Pairwise fun i j => Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, ∀ i, x ≡ r i [MOD m i] := by
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset r m Finset.univ (fun i _ => hm i)
    (fun _ _ _ _ hij => hc hij)
  exact ⟨x, fun i => hx i (Finset.mem_univ i)⟩

/-- Factor all `K + 1` slopes at once, treating the final slope symmetrically. -/
private structure LegendreSeed (K : ℕ) where
  a : ℕ
  Q : Fin (K + 1) → ℕ
  v : Fin (K + 1) → ℕ
  a_pos : 0 < a
  prime : ∀ i, (Q i).Prime
  large : ∀ i, K + 10 < Q i
  inj : Function.Injective Q
  split : ∀ i, a + i.val = Q i * v i
  avoids : ∀ i j, ¬ Q i ∣ v j
  other : ∀ i j, i ≠ j → ¬ Q i ∣ a + j.val

private theorem exists_legendreSeed (K : ℕ) : Nonempty (LegendreSeed K) := by
  let Q (i : Fin (K + 1)) := Nat.nth Nat.Prime (K + 11 + i.val)
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have prime (i) : (Q i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have large (i) : K + 10 < Q i :=
    lt_of_lt_of_le (by omega : K + 10 < K + 11 + i.val) (hmono.id_le _)
  have inj : Function.Injective Q := fun _ _ h => Fin.ext (Nat.add_left_cancel (hmono.injective h))
  -- Solve for `x = a - 1` so that positivity of `a` is automatic.
  obtain ⟨x, hx⟩ := finite_crt (fun i => Q i - (1 + i.val)) (fun i => Q i ^ 2)
    (fun i => pow_ne_zero _ (prime i).ne_zero)
    (fun i j hij => Nat.coprime_pow_primes _ _ (prime i) (prime j) (inj.ne hij))
  let a := x + 1
  have congr (i) : a + i.val ≡ Q i [MOD Q i ^ 2] := by
    have hle : 1 + i.val ≤ Q i := by have := large i; have := i.isLt; omega
    simpa only [a, Nat.add_assoc, Nat.sub_add_cancel hle] using (hx i).add_right (1 + i.val)
  have dvd (i) : Q i ∣ a + i.val :=
    ((congr i).dvd_iff (show Q i ∣ Q i ^ 2 from ⟨_, pow_two _⟩)).2 dvd_rfl
  choose v split using fun i => dvd i
  have small (i j : Fin (K + 1)) : j.val < Q i := by
    have := large i; have := j.isLt; omega
  have other (i j : Fin (K + 1)) (hij : i ≠ j) (h : Q i ∣ a + j.val) : False := by
    have hm := Nat.ModEq.add_left_cancel' a ((dvd i).modEq_zero_nat.trans h.zero_modEq_nat)
    exact hij (Fin.ext (hm.eq_of_lt_of_lt (small i i) (small i j)))
  refine ⟨⟨a, Q, v, Nat.succ_pos _, prime, large, inj, split, ?_, other⟩⟩
  intro i j h
  by_cases hij : i = j
  · subst j
    have hm : v i ≡ 1 [MOD Q i] := by
      apply Nat.ModEq.mul_left_cancel' (prime i).ne_zero
      simpa only [mul_one, ← split i, ← pow_two] using congr i
    exact (prime i).not_dvd_one ((hm.dvd_iff dvd_rfl).1 h)
  · apply other i j hij
    rw [split j]
    exact h.trans (dvd_mul_left _ _)

private theorem LegendreSeed.certificate {K : ℕ} (s : LegendreSeed K) :
    LegendrePatternPrivatePrimes K s.a (s.a + K) (fun i => s.Q i.castSucc) (s.Q (Fin.last K)) := by
  have once (i : Fin (K + 1)) : (s.a + i.val).factorization (s.Q i) = 1 := by
    rw [s.split i, Nat.factorization_mul_apply_of_coprime
      ((s.prime i).coprime_iff_not_dvd.2 (s.avoids i i)), (s.prime i).factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (s.avoids i i), add_zero]
  exact ⟨fun i => s.prime i.castSucc, fun i => once i.castSucc,
    fun i j hij => s.other _ _ ((Fin.castSucc_injective K).ne hij),
    fun i => s.other _ _ (Fin.castSucc_ne_last i), s.prime _, once (Fin.last K),
    fun i => s.other _ _ (Fin.castSucc_ne_last i).symm⟩

private theorem sign_unit (Q : ℕ) [Fact Q.Prime] (hQ : Q ≠ 2) {e : ℤ}
    (he : e = 1 ∨ e = -1) : ∃ r : ℕ, Nat.Coprime r Q ∧ legendreSym Q r = e := by
  rcases he with rfl | rfl
  · exact ⟨1, Nat.coprime_one_left _, by simp⟩
  · obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare (F := ZMod Q) (by rwa [ZMod.ringChar_zmod_n])
    have hu : Nat.Coprime Q z.val := (Fact.out : Q.Prime).coprime_iff_not_dvd.2 <| fun h => hz <| by
      rw [← ZMod.natCast_zmod_val z, (ZMod.natCast_eq_zero_iff _ _).2 h]
      exact ⟨0, by simp⟩
    exact ⟨z.val, hu.symm, (legendreSym.eq_neg_one_iff' Q).2 (by simpa using hz)⟩

private theorem legendre_congr {Q x y : ℕ} [Fact Q.Prime] (h : x ≡ y [MOD Q]) :
    legendreSym Q x = legendreSym Q y := by
  simp only [legendreSym, Int.cast_natCast, (ZMod.natCast_eq_natCast_iff x y Q).2 h]

private theorem class_for_seed {K : ℕ} (s : LegendreSeed K) (e : Fin (K + 1) → ℤ)
    (he : ∀ i, e i = 1 ∨ e i = -1) :
    ∃ q b : ℕ, 0 < q ∧ 0 < b ∧ b < q ∧ Nat.Coprime b q ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ b [MOD q] →
        ∀ i : Fin (K + 1), legendreSym p (s.a + i.val : ℕ) = e i := by
  have ne_two (i) : s.Q i ≠ 2 := by have := s.large i; omega
  have residues (i) : ∃ r : ℕ, Nat.Coprime r (s.Q i) ∧ @legendreSym (s.Q i) ⟨s.prime i⟩ r = e i :=
    @sign_unit (s.Q i) ⟨s.prime i⟩ (ne_two i) _ (he i)
  choose r unit sign using residues
  obtain ⟨c, hc⟩ := finite_crt r s.Q (fun i => (s.prime i).ne_zero)
    (fun i j hij => (Nat.coprime_primes (s.prime i) (s.prime j)).2 (s.inj.ne hij))
  -- The conditions for the cofactors are compatible with *all* private primes.
  let M := 8 * ∏ i, s.v i
  let P := ∏ i, s.Q i
  have dQ (i) : s.Q i ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have d4v (i) : 4 * s.v i ∣ M :=
    Nat.mul_dvd_mul (by decide : 4 ∣ 8) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have cop : Nat.Coprime M P := Nat.coprime_fintype_prod_right_iff.2 fun i => by
    apply Nat.Coprime.mul_left
    · exact ((s.prime i).coprime_iff_not_dvd.2
        (Nat.not_dvd_of_pos_of_lt (by decide) (by have := s.large i; omega))).symm
    · exact Nat.coprime_fintype_prod_left_iff.2 fun j =>
        ((s.prime i).coprime_iff_not_dvd.2 (s.avoids i j)).symm
  let b := Nat.chineseRemainder cop 1 c
  have bQ (i) : (b : ℕ) ≡ r i [MOD s.Q i] := (b.prop.2.of_dvd (dQ i)).trans (hc i)
  have bc : Nat.Coprime (b : ℕ) (M * P) := Nat.Coprime.mul_right
    (b.prop.1.gcd_eq.trans (Nat.coprime_one_left M))
    (Nat.coprime_fintype_prod_right_iff.2 fun i => (bQ i).gcd_eq.trans (unit i))
  have vpos (i) : 0 < s.v i := Nat.pos_of_ne_zero fun h => s.avoids i i (by simp [h])
  have hM : 1 < M := by
    have h : 0 < ∏ i, s.v i := Finset.prod_pos fun i _ => vpos i
    dsimp [M]; omega
  have hP : 0 < P := Finset.prod_pos fun i _ => (s.prime i).pos
  have bpos : 0 < (b : ℕ) := by
    have := Nat.mod_eq_of_modEq b.prop.1 hM
    have := Nat.mod_le (b : ℕ) M
    omega
  refine ⟨M * P, b, Nat.mul_pos (by omega) hP, bpos,
    Nat.chineseRemainder_lt_mul cop 1 c (by omega) hP.ne', bc, ?_⟩
  intro p _ hp i
  have hpM : p ≡ 1 [MOD M] := (Nat.ModEq.of_mul_right P hp).trans b.prop.1
  have hpQ : p ≡ r i [MOD s.Q i] := ((Nat.ModEq.of_mul_left M hp).of_dvd (dQ i)).trans (bQ i)
  have hp4 : p % 4 = 1 := Nat.mod_eq_of_modEq
    (hpM.of_dvd ((by decide : 4 ∣ 8).trans (dvd_mul_right _ _))) (by decide)
  have oddp : Odd p := Nat.odd_iff.2 (Nat.odd_of_mod_four_eq_one hp4)
  have hv : legendreSym p (s.v i) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right' (s.v i) oddp,
      Nat.mod_eq_of_modEq (hpM.of_dvd (d4v i)) (by have := vpos i; omega), jacobiSym.one_right]
  let : Fact (s.Q i).Prime := ⟨s.prime i⟩
  rw [s.split i, Nat.cast_mul, legendreSym.mul, hv, mul_one,
    ← legendreSym.quadratic_reciprocity_one_mod_four hp4 (ne_two i)]
  exact (legendre_congr hpQ).trans (sign i)

/-- Realize any finite pattern of Legendre signs, with the extra sign at `eta` negative,
throughout one reduced residue class. The witnesses also certify the private prime
of multiplicity exactly one for every slope and for `eta`. -/
theorem exists_prescribed_legendre_pattern (K : ℕ) (eps : Fin K → ℤ)
    (heps : ∀ i, eps i = 1 ∨ eps i = -1) :
    ∃ a eta q b : ℕ, 0 < a ∧ 0 < eta ∧ eta = a + K ∧
      0 < q ∧ 0 < b ∧ b < q ∧ Nat.Coprime b q ∧
      (∃ (Q : Fin K → ℕ) (R : ℕ), LegendrePatternPrivatePrimes K a eta Q R) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ b [MOD q] →
        legendreSym p eta = -1 ∧ ∀ i : Fin K, legendreSym p (a + i.val : ℕ) = eps i := by
  obtain ⟨s⟩ := exists_legendreSeed K
  let e : Fin (K + 1) → ℤ := Fin.lastCases (-1) eps
  have he : ∀ i, e i = 1 ∨ e i = -1 :=
    Fin.lastCases (by simp [e]) (fun i => by simpa [e] using heps i)
  obtain ⟨q, b, hq, hb, hbq, cop, hs⟩ := class_for_seed s e he
  refine ⟨s.a, s.a + K, q, b, s.a_pos, Nat.add_pos_left s.a_pos K, rfl, hq, hb, hbq, cop,
    ⟨_, _, s.certificate⟩, ?_⟩
  intro p _ hp
  exact ⟨by simpa [e] using hs p hp (Fin.last K), fun i => by simpa [e] using hs p hp i.castSucc⟩

end Erdos66
