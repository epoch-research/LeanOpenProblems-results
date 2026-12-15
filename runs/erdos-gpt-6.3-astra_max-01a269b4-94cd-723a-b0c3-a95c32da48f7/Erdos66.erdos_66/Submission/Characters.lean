import Mathlib

namespace Erdos66

private theorem coprime_of_modEq {x y m : ℕ} (h : x ≡ y [MOD m]) (hy : y.Coprime m) :
    x.Coprime m :=
  h.gcd_eq.trans hy

/-- Solve a finite family of congruences together with one extra congruence. -/
private theorem crtFamily {k : ℕ} (m b : ℕ) (r a : Fin k → ℕ)
    (hr : ∀ i, r i ≠ 0) (hpair : Pairwise fun i j => (r i).Coprime (r j))
    (hc : ∀ i, m.Coprime (r i)) :
    ∃ t : ℕ, t ≡ b [MOD m] ∧ ∀ i, t ≡ a i [MOD r i] := by
  obtain ⟨s, hs⟩ := Nat.chineseRemainderOfFinset a r Finset.univ
    (fun i _ => hr i) (fun _ _ _ _ hij => hpair hij)
  obtain ⟨t, htb, hts⟩ := Nat.chineseRemainder (Nat.coprime_fintype_prod_right_iff.mpr hc) b s
  exact ⟨t, htb, fun i => (hts.of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ i))).trans
    (hs i (Finset.mem_univ i))⟩

private theorem largePrimes (k : ℕ) :
    ∃ r : Fin k → ℕ, (∀ i, (r i).Prime) ∧ (∀ i, 8 * k + 8 < r i) ∧
      Pairwise (fun i j => (r i).Coprime (r j)) := by
  refine ⟨fun i => Nat.nth Nat.Prime (8 * k + 8 + i.val), fun _ => Nat.prime_nth_prime _, ?_, ?_⟩
  · intro i
    exact lt_of_lt_of_le (by omega) (Nat.add_two_le_nth_prime (8 * k + 8 + i.val))
  · intro i j hij
    refine (Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mpr ?_
    intro h
    have he := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    exact hij (Fin.ext (Nat.add_left_cancel he))

/-- Arrange for the prime `r i` to occur exactly once in `t + 8*i`, and not at all
in the other shifts. Thus every remaining cofactor is coprime to every `r i`. -/
private theorem makeShifts {k : ℕ} (r : Fin k → ℕ) (hr : ∀ i, (r i).Prime)
    (hbig : ∀ i, 8 * k + 8 < r i) (hpair : Pairwise fun i j => (r i).Coprime (r j)) :
    ∃ (t : ℕ) (v : Fin k → ℕ), 0 < t ∧ (∀ i : Fin k, (t + 8 * i.val) % 4 = 1) ∧
      (∀ i : Fin k, t + 8 * i.val = r i * v i) ∧ ∀ i j, (r i).Coprime (v j) := by
  have hlt (i j : Fin k) : 8 * j.val < r i := lt_trans (by omega) (hbig i)
  have hc (i : Fin k) : Nat.Coprime 8 (r i) := by
    have hi : 8 < r i := lt_of_le_of_lt (Nat.le_add_left _ _) (hbig i)
    exact (Nat.coprime_of_lt_prime (by decide) hi (hr i)).symm
  obtain ⟨t, ht, he⟩ := crtFamily 8 1 (fun i => r i ^ 2) (fun i => r i - 8 * i.val)
    (fun i => pow_ne_zero _ (hr i).ne_zero) (fun _ _ hij => (hpair hij).pow 2 2)
    (fun i => (hc i).pow_right 2)
  have ht8 : t % 8 = 1 := ht
  have hu (i : Fin k) : t + 8 * i.val ≡ r i [MOD r i ^ 2] := by
    simpa only [Nat.sub_add_cancel (hlt i i).le] using (he i).add_right (8 * i.val)
  have hd (i : Fin k) : r i ∣ t + 8 * i.val := by
    have h := (hu i).of_dvd (dvd_pow_self (r i) (by decide : 2 ≠ 0))
    exact Nat.modEq_zero_iff_dvd.mp (h.trans Nat.modulus_modEq_zero)
  choose v hv using fun i => hd i
  refine ⟨t, v, by omega, fun i => by omega, hv, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    have h : r i * v i ≡ r i * 1 [MOD r i * r i] := by
      simpa only [pow_two, hv, mul_one] using hu i
    have hvi := Nat.ModEq.mul_left_cancel' (hr i).ne_zero h
    exact (coprime_of_modEq hvi (Nat.coprime_one_left _)).symm
  · refine (hr i).coprime_iff_not_dvd.mpr ?_
    intro h
    have hdj : r i ∣ t + 8 * j.val := by rw [hv j]; exact h.trans (dvd_mul_left _ _)
    have hcong : 8 * i.val ≡ 8 * j.val [MOD r i] :=
      Nat.ModEq.add_left_cancel' t ((hd i).modEq_zero_nat.trans hdj.zero_modEq_nat)
    have heq := hcong.eq_of_lt_of_lt (hlt i i) (hlt i j)
    exact hij (Fin.ext (Nat.mul_left_cancel (by decide : 0 < 8) heq))

/-- Either sign can be realized by a unit modulo an odd prime. -/
private theorem realizeSign {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    ∃ a : ℕ, a.Coprime r ∧ jacobiSym (a : ℤ) r = s := by
  rcases hs with rfl | rfl
  · exact ⟨1, Nat.coprime_one_left _, by simp⟩
  have : Fact r.Prime := ⟨hr⟩
  have hchar : ringChar (ZMod r) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hchar
  have hx0 : x ≠ 0 := by rintro rfl; exact hx IsSquare.zero
  refine ⟨x.val, ?_, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hx0
  · rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hx

/-- If all the prescribed residues are units, the CRT class is a unit modulo the product. -/
private theorem unitProgression {k : ℕ} (m b : ℕ) (r a : Fin k → ℕ)
    (hm : 0 < m) (hr : ∀ i, 0 < r i) (hpair : Pairwise fun i j => (r i).Coprime (r j))
    (hc : ∀ i, m.Coprime (r i)) (hb : b.Coprime m) (ha : ∀ i, (a i).Coprime (r i)) :
    ∃ (q : ℕ) (_ : 0 < q) (x : ZMod q), IsUnit x ∧ ∀ p : ℕ, (p : ZMod q) = x →
      p ≡ b [MOD m] ∧ ∀ i, p ≡ a i [MOD r i] := by
  obtain ⟨n, hnm, hnr⟩ := crtFamily m b r a (fun i => (hr i).ne') hpair hc
  let q := m * ∏ i, r i
  have hq : 0 < q := Nat.mul_pos hm (Finset.prod_pos fun i _ => hr i)
  have hn : n.Coprime q := (coprime_of_modEq hnm hb).mul_right
    (Nat.coprime_fintype_prod_right_iff.mpr fun i => coprime_of_modEq (hnr i) (ha i))
  refine ⟨q, hq, n, (ZMod.isUnit_iff_coprime n q).mpr hn, ?_⟩
  intro p hp
  have hp' := (ZMod.natCast_eq_natCast_iff p n q).mp hp
  have hpr : p ≡ n [MOD ∏ i, r i] := hp'.of_mul_left m
  exact ⟨(hp'.of_mul_right _).trans hnm, fun i =>
    (hpr.of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ i))).trans (hnr i)⟩

private theorem jacobi_congr {a b m : ℕ} (h : a ≡ b [MOD m]) :
    jacobiSym (a : ℤ) m = jacobiSym (b : ℤ) m :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

/-- Prescribe a finite string of Legendre symbols on one reduced residue class of primes. -/
theorem prescribe {k : ℕ} (σ : Fin k → ℤ) (hs : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ (t q : ℕ) (_ : 0 < t) (_ : 0 < q) (a : ZMod q), IsUnit a ∧
      ∀ (p : ℕ) [Fact p.Prime], (p : ZMod q) = a → p % 4 = 3 ∧
        ∀ i : Fin k, legendreSym p ((t : ℤ) + 8 * (i.val : ℤ)) = σ i := by
  obtain ⟨r, hr, hbig, hpair⟩ := largePrimes k
  obtain ⟨t, v, ht, ht4, hv, hrv⟩ := makeShifts r hr hbig hpair
  have hvpos (i : Fin k) : 0 < v i := by
    apply Nat.pos_of_mul_pos_left (a := r i)
    rw [← hv i]
    omega
  have h4 (i : Fin k) : Nat.Coprime 4 (r i) ∧ Nat.Coprime 4 (v i) := by
    rw [← Nat.coprime_mul_iff_right, ← hv i]
    have hi : t + 8 * i.val ≡ 1 [MOD 4] := ht4 i
    exact (coprime_of_modEq hi (Nat.coprime_one_left 4)).symm
  -- Use one congruence for all the cofactors, which need not be pairwise coprime.
  have h4v : Nat.Coprime 4 (∏ i, v i) :=
    Nat.coprime_fintype_prod_right_iff.mpr fun i => (h4 i).2
  obtain ⟨b, hb4, hbv⟩ := Nat.chineseRemainder h4v 3 1
  have hb : b.Coprime (4 * ∏ j, v j) :=
    (coprime_of_modEq hb4 (by decide)).mul_right (coprime_of_modEq hbv (Nat.coprime_one_left _))
  have hmr (i : Fin k) : Nat.Coprime (4 * ∏ j, v j) (r i) :=
    (h4 i).1.mul_left (Nat.coprime_fintype_prod_left_iff.mpr fun j => (hrv i j).symm)
  have h2 (i : Fin k) : r i ≠ 2 := ne_of_gt (lt_trans (by omega) (hbig i))
  choose a ha haσ using fun i => realizeSign (hr i) (h2 i) (hs i)
  obtain ⟨q, hq, x, hx, hclass⟩ := unitProgression (4 * ∏ j, v j) b r a
    (Nat.mul_pos (by decide) (Finset.prod_pos fun i _ => hvpos i))
    (fun i => (hr i).pos) hpair hmr hb ha
  refine ⟨t, q, ht, hq, x, hx, ?_⟩
  intro p _ hpx
  obtain ⟨hpb, hpa⟩ := hclass p hpx
  have hp4 : p % 4 = 3 := (hpb.of_mul_right _).trans hb4
  refine ⟨hp4, ?_⟩
  intro i
  have hpv : p ≡ 1 [MOD v i] :=
    ((hpb.of_mul_left 4).trans hbv).of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i))
  -- The shifts are 1 modulo 4, so reciprocity introduces no sign.
  have hpodd : Odd p := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hp4)
  have hcast : (t : ℤ) + 8 * (i.val : ℤ) = ((t + 8 * i.val : ℕ) : ℤ) := by norm_cast
  rw [hcast, jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four (ht4 i) hpodd, hv i,
    jacobiSym.mul_right' _ (hr i).ne_zero (hvpos i).ne', jacobi_congr (hpa i), haσ i,
    jacobi_congr hpv, Nat.cast_one, jacobiSym.one_left, mul_one]

end Erdos66
