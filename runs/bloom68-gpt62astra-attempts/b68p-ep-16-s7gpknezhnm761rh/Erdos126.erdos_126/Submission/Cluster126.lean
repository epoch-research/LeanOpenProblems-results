import Submission.Base126

/-! Projective clustering for sets with supported pairwise sums. -/

namespace Erdos126

private def redNum (a c : ℕ) : ℕ := a / a.gcd c
private def redDen (a c : ℕ) : ℕ := c / a.gcd c

private lemma redNum_mul_gcd (a c : ℕ) : redNum a c * a.gcd c = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a c)

private lemma redDen_mul_gcd (a c : ℕ) : redDen a c * a.gcd c = c :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right a c)

private lemma red_cross (a c : ℕ) : a * redDen a c = c * redNum a c := by
  calc
    a * redDen a c = (redNum a c * a.gcd c) * redDen a c := by rw [redNum_mul_gcd]
    _ = (redDen a c * a.gcd c) * redNum a c := by ac_rfl
    _ = c * redNum a c := by rw [redDen_mul_gcd]

private def linForm (y b c : ℕ) : ℕ := redNum y c * redDen b c + redDen y c * redNum b c

/-- Clearing only the gcd of `(y,c)` leaves `y+b` times the small denominator of `b/c`. -/
private lemma linForm_dvd (y b c : ℕ) : linForm y b c ∣ (y + b) * redDen b c := by
  refine ⟨y.gcd c, ?_⟩
  rw [linForm, add_mul, add_mul, red_cross b c, mul_right_comm (redNum y c) (redDen b c),
    mul_right_comm (redDen y c) (redNum b c), redNum_mul_gcd, redDen_mul_gcd]

private lemma ht_le_linForm {y b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    ht y c ≤ linForm y b c := by
  have htpos : 0 < redDen b c := Nat.div_gcd_pos_of_pos_right b hc
  have hrpos : 0 < redNum b c := Nat.div_gcd_pos_of_pos_left c hb
  exact max_le ((Nat.le_mul_of_pos_right (redNum y c) htpos).trans (Nat.le_add_right ..))
    ((Nat.le_mul_of_pos_right (redDen y c) hrpos).trans (Nat.le_add_left ..))

private lemma dvd_dist_of_dvd {q a b : ℕ} (ha : q ∣ a) (hb : q ∣ b) : q ∣ a.dist b :=
  Nat.dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

/-- Eliminate the common term after multiplying the forms by `R,r`, respectively `t,T`.
The resulting two multiples of the absolute determinant have gcd equal to the determinant. -/
private lemma dvd_det {q u v t r T R : ℕ} (huv : u.Coprime v)
    (h₁ : q ∣ u * t + v * r) (h₂ : q ∣ u * T + v * R) : q ∣ Nat.dist (t * R) (T * r) := by
  have hu : q ∣ u * Nat.dist (t * R) (T * r) := calc
    q ∣ Nat.dist ((u * t + v * r) * R) ((u * T + v * R) * r) :=
      dvd_dist_of_dvd (dvd_mul_of_dvd_left h₁ R) (dvd_mul_of_dvd_left h₂ r)
    _ = u * Nat.dist (t * R) (T * r) := by
      simp only [add_mul, mul_assoc]
      rw [mul_comm R r, Nat.dist_add_add_right, Nat.dist_mul_left]
  have hv : q ∣ v * Nat.dist (t * R) (T * r) := calc
    q ∣ Nat.dist ((u * T + v * R) * t) ((u * t + v * r) * T) :=
      dvd_dist_of_dvd (dvd_mul_of_dvd_left h₂ t) (dvd_mul_of_dvd_left h₁ T)
    _ = v * Nat.dist (t * R) (T * r) := by
      simp only [add_mul, mul_assoc]
      rw [mul_comm T t, Nat.dist_add_add_left, Nat.dist_mul_left, mul_comm R t, mul_comm r T]
  simpa only [Nat.gcd_mul_right, huv.gcd_eq_one, one_mul] using Nat.dvd_gcd hu hv

private lemma red_det_ne {b j c : ℕ} (hc : 0 < c) (hbj : b ≠ j) :
    redDen b c * redNum j c ≠ redDen j c * redNum b c := by
  intro h
  apply hbj
  apply Nat.eq_of_mul_eq_mul_left hc
  calc
    c * b = (redDen j c * j.gcd c) * (redNum b c * b.gcd c) := by
      rw [redDen_mul_gcd, redNum_mul_gcd]
    _ = (redDen j c * redNum b c) * (b.gcd c * j.gcd c) := by ac_rfl
    _ = (redDen b c * redNum j c) * (b.gcd c * j.gcd c) := by rw [h]
    _ = (redDen b c * b.gcd c) * (redNum j c * j.gcd c) := by ac_rfl
    _ = c * j := by rw [redDen_mul_gcd, redNum_mul_gcd]

private lemma common_dvd_le_sq {q y b j c M : ℕ} (hc : 0 < c) (hbj : b ≠ j)
    (hb : ht b c ≤ M) (hj : ht j c ≤ M)
    (h₁ : q ∣ linForm y b c) (h₂ : q ∣ linForm y j c) : q ≤ M ^ 2 := by
  obtain ⟨hrb, htb⟩ : redNum b c ≤ M ∧ redDen b c ≤ M := max_le_iff.mp hb
  obtain ⟨hrj, htj⟩ : redNum j c ≤ M ∧ redDen j c ≤ M := max_le_iff.mp hj
  have huv : (redNum y c).Coprime (redDen y c) := Nat.gcd_div_gcd_div_gcd_of_pos_right hc
  have hd : q ∣ Nat.dist (redDen b c * redNum j c) (redDen j c * redNum b c) := dvd_det huv h₁ h₂
  refine (Nat.le_of_dvd (Nat.dist_pos_of_ne (red_det_ne hc hbj)) hd).trans ?_
  rw [Nat.dist_eq_max_sub_min, sq]
  exact (Nat.sub_le _ _).trans (max_le (Nat.mul_le_mul htb hrj) (Nat.mul_le_mul htj hrb))

/-- Mark a maximizer for each of the `S.card` scores and take a point outside the marks. -/
private lemma exists_unmarked {B S : Finset ℕ} (score : ℕ → ℕ → ℕ) (hcard : S.card < B.card) :
    ∃ b ∈ B, ∀ p ∈ S, ∃ j ∈ B, b ≠ j ∧ score b p ≤ score j p := by
  classical
  have hBne : B.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hcard)
  have hex (p : ℕ) : ∃ j ∈ B, ∀ b ∈ B, score b p ≤ score j p :=
    B.exists_max_image (fun b => score b p) hBne
  choose mark hmark hmax using hex
  have hlt : (S.image mark).card < B.card := Finset.card_image_le.trans_lt hcard
  obtain ⟨b, hb, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨b, hb, fun p hp => ⟨mark p, hmark p, ?_, hmax p b hb⟩⟩
  intro heq
  exact hout (heq ▸ Finset.mem_image_of_mem mark hp)

/-- Split a divisor of `a*t` into a divisor of the supported number `a` and a divisor of `t`.
Only the first factor needs the prime-power bounds. -/
private lemma supported_dvd_bound {S : Finset ℕ} {n a t K : ℕ}
    (hn : 0 < n) (ha : a ≠ 0) (ht : 0 < t) (hK : 0 < K)
    (hdvd : n ∣ a * t) (hsupp : a.primeFactors ⊆ S)
    (hpows : ∀ p ∈ S, p ^ n.factorization p ≤ K) : n ≤ K ^ S.card * t := by
  obtain ⟨w, d, hw, hd, heq⟩ := Nat.dvd_mul.mp hdvd
  have hwn : w ∣ n := ⟨d, heq.symm⟩
  have hw₀ : w ≠ 0 := (Nat.pos_of_dvd_of_pos hwn hn).ne'
  have hprimes : w.primeFactors ⊆ S := (Nat.primeFactors_mono hw ha).trans hsupp
  have hfac := (Nat.factorization_le_iff_dvd hw₀ hn.ne').mpr hwn
  have hw_bound : w ≤ K ^ S.card := calc
    w = ∏ p ∈ w.primeFactors, p ^ w.factorization p := Nat.prod_primeFactors_pow_factorization hw₀
    _ ≤ ∏ _p ∈ w.primeFactors, K := Finset.prod_le_prod' fun p hp =>
      (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hfac p)).trans
        (hpows p (hprimes hp))
    _ = K ^ w.primeFactors.card := Finset.prod_const _
    _ ≤ K ^ S.card := Nat.pow_le_pow_right hK (Finset.card_le_card hprimes)
  exact heq ▸ Nat.mul_le_mul hw_bound (Nat.le_of_dvd ht hd)

/-- If more than `S.card` points have projective height at most `M` relative to `c`, then
all the points have height at most `M ^ (2 * (S.card + 1))` relative to `c`. -/
theorem cluster_ht_le {A S B : Finset ℕ} {c y M : ℕ}
    (hA : ∀ x ∈ A, 0 < x) (hS : ∀ p ∈ S, Nat.Prime p) (hsup : SumSupported A S)
    (hc : c ∈ A) (hy : y ∈ A) (hB : B ⊆ A) (hcard : S.card < B.card)
    (hM : ∀ b ∈ B, ht b c ≤ M) : ht y c ≤ M ^ (2 * (S.card + 1)) := by
  have hc₀ := hA c hc
  have hpos (b : ℕ) : 0 < ht b c :=
    (Nat.div_gcd_pos_of_pos_right b hc₀).trans_le (le_max_right ..)
  by_cases hyB : y ∈ B
  · have h := hM y hyB
    refine h.trans ?_
    simpa only [pow_one] using Nat.pow_le_pow_right ((hpos y).trans_le h)
      (show 1 ≤ 2 * (S.card + 1) by omega)
  obtain ⟨b, hb, hpeer⟩ := exists_unmarked (fun i p => (linForm y i c).factorization p) hcard
  have hht (i : ℕ) (hi : i ∈ B) : ht y c ≤ linForm y i c := ht_le_linForm (hA i (hB hi)) hc₀
  have hlin (i : ℕ) (hi : i ∈ B) := (hpos y).trans_le (hht i hi)
  have hpows (p : ℕ) (hp : p ∈ S) : p ^ (linForm y b c).factorization p ≤ M ^ 2 := by
    obtain ⟨j, hj, hbj, hle⟩ := hpeer p hp
    apply common_dvd_le_sq hc₀ hbj (hM b hb) (hM j hj) (Nat.ordProj_dvd (linForm y b c) p)
    exact ((hS p hp).pow_dvd_iff_le_factorization (hlin j hj).ne').mpr hle
  have hsum := hsup y hy b (hB hb) (by rintro rfl; exact hyB hb)
  have ha : y + b ≠ 0 := by have := hA y hy; omega
  have hM₀ := (hpos b).trans_le (hM b hb)
  have htM : redDen b c ≤ M := (le_max_right (redNum b c) (redDen b c)).trans (hM b hb)
  have htK : redDen b c ≤ M ^ 2 := htM.trans (by simpa only [sq] using Nat.le_mul_of_pos_right M hM₀)
  calc
    ht y c ≤ linForm y b c := hht b hb
    _ ≤ (M ^ 2) ^ S.card * redDen b c := supported_dvd_bound (hlin b hb) ha
      (Nat.div_gcd_pos_of_pos_right b hc₀) (pow_pos hM₀ _) (linForm_dvd y b c) hsum hpows
    _ ≤ (M ^ 2) ^ S.card * (M ^ 2) := Nat.mul_le_mul_left _ htK
    _ = M ^ (2 * (S.card + 1)) := by rw [pow_mul, pow_succ (M ^ 2) S.card]

end Erdos126
