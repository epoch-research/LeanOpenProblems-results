import Mathlib

/-!
# A Landreau-type small-divisor inequality

For a cutoff `X ≥ 2` and `n² ≤ X^k`, the divisor function is bounded by
`2^k` times the `k`th power of the largest `τ(d)` with `d ∣ n`, `d ≤ X`.
Consequently `τ(n)^r` is bounded by a fixed multiple of the sum of
`τ(d)^(k*r)` over those small divisors.  The proof uses no assumptions on
polynomial values, roots, or sieve estimates.
-/

open Finset
namespace Erdos975Landreau975

/-- The usual natural-valued divisor function, with `τ(0) = 0`. -/
def tau (n : ℕ) : ℕ := n.divisors.card

/-- The largest divisor count of a divisor of `n` not exceeding the cutoff. -/
def smallMax (X n : ℕ) : ℕ := (n.divisors.filter (fun d ↦ d ≤ X)).sup tau

lemma tau_pos {n : ℕ} (hn : n ≠ 0) : 0 < tau n := by
  unfold tau
  exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩

/-- Divisor counts are submultiplicative, without a coprimality hypothesis. -/
theorem tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  classical
  by_cases ha : a = 0
  · simp [ha, tau]
  by_cases hb : b = 0
  · simp [hb, tau]
  unfold tau
  calc
    (a * b).divisors.card ≤
        (((a.divisors ×ˢ b.divisors).image (fun t : ℕ × ℕ ↦ t.1 * t.2))).card := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨u, v, hu, hv, huv⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
      apply Finset.mem_image.mpr
      refine ⟨(u, v), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩,
        Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, huv.symm⟩
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

lemma smallMax_pos {X n : ℕ} (hX : 1 ≤ X) (hn : n ≠ 0) : 0 < smallMax X n := by
  have hm : 1 ∈ n.divisors.filter (fun d ↦ d ≤ X) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn, hX⟩
  have h := Finset.le_sup (f := tau) hm
  have ht : tau 1 = 1 := by simp [tau]
  have hbound : 1 ≤ smallMax X n := by simpa [smallMax, ht] using h
  omega

lemma tau_le_smallMax {X n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hdX : d ≤ X) :
    tau d ≤ smallMax X n :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, hdX⟩)

lemma smallMax_mono_dvd {X n m : ℕ} (hn : n ≠ 0) (hmn : m ∣ n) :
    smallMax X m ≤ smallMax X n := by
  apply Finset.sup_le
  intro d hd
  have hd' := Finset.mem_filter.mp hd
  exact tau_le_smallMax hn ((Nat.mem_divisors.mp hd'.1).1.trans hmn) hd'.2

/-- If `n > X`, one may remove a factor whose square exceeds `X`;
that factor is either at most `X` or a single prime larger than `X`. -/
theorem exists_large_piece {X n : ℕ} (hX : 2 ≤ X) (hn : n ≠ 0) (hnX : X < n) :
    ∃ d, d ∣ n ∧ X < d ^ 2 ∧ (d ≤ X ∨ (d.Prime ∧ X < d)) := by
  classical
  let S := n.divisors.filter (fun d ↦ d ≤ X)
  have hs : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn, by omega⟩⟩
  let d := S.max' hs
  have hdS : d ∈ S := Finset.max'_mem S hs
  have hd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hdS).1).1
  have hdX : d ≤ X := (Finset.mem_filter.mp hdS).2
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by
    intro h; have := Nat.eq_zero_of_zero_dvd (h ▸ hd); exact hn this)
  by_cases hlarge : X < d ^ 2
  · exact ⟨d, hd, hlarge, Or.inl hdX⟩
  · have hm : 1 < n / d := by
      have heq := Nat.mul_div_cancel' hd
      by_contra h
      have hle : n / d ≤ 1 := by omega
      have hbd := Nat.mul_le_mul_left d hle
      simp only [mul_one] at hbd
      omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n / d ≠ 1)
    have hdpn : d * p ∣ n := (Nat.dvd_div_iff_mul_dvd hd).mp hpd
    have hdpX : X < d * p := by
      by_contra h
      have hle : d * p ≤ X := by omega
      have hmem : d * p ∈ S := Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdpn, hn⟩, hle⟩
      have hmax : d * p ≤ d := Finset.le_max' S (d * p) hmem
      nlinarith [hp.two_le]
    have hdp : d < p := by
      by_contra h
      have hle : p ≤ d := by omega
      have hh := Nat.mul_le_mul_left d hle
      nlinarith [hlarge]
    have hp2 : X < p ^ 2 := by
      have hh := Nat.mul_lt_mul_of_pos_right hdp hp.pos
      nlinarith
    refine ⟨p, hpd.trans (Nat.div_dvd_of_dvd hd), hp2, ?_⟩
    by_cases hpx : p ≤ X
    · exact Or.inl hpx
    · exact Or.inr ⟨hp, by omega⟩

/-- Core maximal-small-divisor form of Landreau's inequality. -/
theorem tau_le_smallMax_pow (X k n : ℕ) (hX : 2 ≤ X) (hn : n ≠ 0)
    (hsize : n ^ 2 ≤ X ^ k) :
    tau n ≤ 2 ^ k * (smallMax X n) ^ k := by
  induction k generalizing n with
  | zero =>
      have hn1 : n = 1 := by
        have hnpos := Nat.pos_of_ne_zero hn
        simp only [pow_zero] at hsize
        nlinarith
      simp [hn1, tau]
  | succ k ih =>
      have hM : 0 < smallMax X n := smallMax_pos (by omega) hn
      by_cases hnX : n ≤ X
      · have h1 := tau_le_smallMax hn (dvd_refl n) hnX
        have h2 := Nat.le_pow (a := smallMax X n) (b := k + 1) (by omega)
        have h3 : (smallMax X n) ^ (k + 1) ≤
            2 ^ (k + 1) * (smallMax X n) ^ (k + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 2))
        exact h1.trans (h2.trans h3)
      · obtain ⟨d, hdn, hd2, hdcase⟩ := exists_large_piece hX hn (by omega)
        let m := n / d
        have hdm : d * m = n := Nat.mul_div_cancel' hdn
        have hm0 : m ≠ 0 := by
          intro hm
          simp [hm] at hdm
          exact hn hdm.symm
        have hmn : m ∣ n := by rw [← hdm]; exact dvd_mul_left m d
        have hmsize : m ^ 2 ≤ X ^ k := by
          apply Nat.le_of_mul_le_mul_left (c := X) _ (by omega)
          have hmul := Nat.mul_le_mul_right (m ^ 2) (show X ≤ d ^ 2 by omega)
          have hsize' : d ^ 2 * m ^ 2 ≤ X * X ^ k := by
            calc
              d ^ 2 * m ^ 2 = (d * m) ^ 2 := (mul_pow d m 2).symm
              _ = n ^ 2 := by rw [hdm]
              _ ≤ X ^ (k + 1) := hsize
              _ = X * X ^ k := by rw [pow_succ]; ac_rfl
          exact hmul.trans hsize'
        have hi := ih m hm0 hmsize
        have hmono := smallMax_mono_dvd (X := X) hn hmn
        have hpow : (smallMax X m) ^ k ≤ (smallMax X n) ^ k := Nat.pow_le_pow_left hmono k
        have haux : tau m ≤ 2 ^ k * (smallMax X n) ^ k :=
          hi.trans (Nat.mul_le_mul_left _ hpow)
        have hsub : tau n ≤ tau d * tau m := by rw [← hdm]; exact tau_mul_le d m
        rcases hdcase with hdX | ⟨hp, hpX⟩
        · have hdmax : tau d ≤ smallMax X n := tau_le_smallMax hn hdn hdX
          calc
            tau n ≤ tau d * tau m := hsub
            _ ≤ smallMax X n * (2 ^ k * (smallMax X n) ^ k) := Nat.mul_le_mul hdmax haux
            _ ≤ 2 ^ (k + 1) * (smallMax X n) ^ (k + 1) := by
              simp only [pow_succ]
              nlinarith
        · have hprime : tau d = 2 := by
            simpa [tau, ArithmeticFunction.sigma_zero_apply] using
              (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
          have hpowle : (smallMax X n) ^ k ≤ (smallMax X n) ^ (k + 1) :=
            Nat.pow_le_pow_right hM (by omega)
          calc
            tau n ≤ tau d * tau m := hsub
            _ = 2 * tau m := by rw [hprime]
            _ ≤ 2 * (2 ^ k * (smallMax X n) ^ k) := Nat.mul_le_mul_left 2 haux
            _ ≤ 2 ^ (k + 1) * (smallMax X n) ^ (k + 1) := by
              simp only [pow_succ]
              nlinarith

/-- Landreau-type inequality for arbitrary moments: the large divisor count
is controlled by a weighted sum over divisors below the cutoff. -/
theorem landreau_moment (X k r n : ℕ) (hX : 2 ≤ X) (hn : n ≠ 0)
    (hsize : n ^ 2 ≤ X ^ k) :
    (tau n) ^ r ≤ 2 ^ (k * r) *
      ∑ d ∈ n.divisors.filter (fun d ↦ d ≤ X), (tau d) ^ (k * r) := by
  classical
  let S := n.divisors.filter (fun d ↦ d ≤ X)
  have hs : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Nat.one_mem_divisors.mpr hn, by omega⟩⟩
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup S hs tau
  have hmax := tau_le_smallMax_pow X k n hX hn hsize
  have hraise := Nat.pow_le_pow_left hmax r
  have hterm : (tau d) ^ (k * r) ≤ ∑ a ∈ S, (tau a) ^ (k * r) :=
    Finset.single_le_sum (f := fun a : ℕ ↦ (tau a) ^ (k * r))
      (fun _ _ ↦ Nat.zero_le _) hd
  calc
    (tau n) ^ r ≤ (2 ^ k * (smallMax X n) ^ k) ^ r := hraise
    _ = 2 ^ (k * r) * (tau d) ^ (k * r) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      change 2 ^ (k * r) * (S.sup tau) ^ (k * r) = _
      rw [heq]
    _ ≤ 2 ^ (k * r) * ∑ a ∈ S, (tau a) ^ (k * r) :=
      Nat.mul_le_mul_left _ hterm

/-- A convenient polynomial-size specialization: if `n ≤ X^D`, then
`τ(n)^r ≤ 2^(2*D*r) ∑_{d∣n,d≤X} τ(d)^(2*D*r)`. -/
theorem landreau_of_pow_bound (X D r n : ℕ) (hX : 2 ≤ X) (hn : n ≠ 0)
    (hsize : n ≤ X ^ D) :
    (tau n) ^ r ≤ 2 ^ (2 * D * r) *
      ∑ d ∈ n.divisors.filter (fun d ↦ d ≤ X), (tau d) ^ (2 * D * r) := by
  apply landreau_moment X (2 * D) r n hX hn
  calc
    n ^ 2 ≤ (X ^ D) ^ 2 := Nat.pow_le_pow_left hsize 2
    _ = X ^ (2 * D) := by rw [← pow_mul]; congr 1; omega

#print axioms tau_mul_le
#print axioms exists_large_piece
#print axioms tau_le_smallMax_pow
#print axioms landreau_moment
#print axioms landreau_of_pow_bound

end Erdos975Landreau975
