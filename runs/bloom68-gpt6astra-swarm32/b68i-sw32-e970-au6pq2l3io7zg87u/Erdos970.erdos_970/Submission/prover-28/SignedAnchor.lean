import FormalConjecturesUtil
import Submission.PrimeBound
/-! Prime-ordered escape from a signed unit anchor.
This concerns the explicitly stated signed-anchor class, not arbitrary units. -/
namespace Erdos970

/-- The first odd prime outside the positive sign class supplies a forward
coprime point at a signed anchor. The hypothesis on smaller primes is essential. -/
theorem signed_anchor_forward (n q : ℕ) (a b : ℤ)
    (hcop : a.natAbs.Coprime n)
    (hsign : ∀ p : ℕ, p.Prime → p ∣ n →
      (p : ℤ) ∣ b - a ∨ (p : ℤ) ∣ b + a)
    (hq : q.Prime) (hq3 : 3 ≤ q)
    (hmiss : ¬ (q ∣ n ∧ (q : ℤ) ∣ b - a))
    (hsmall : ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ n →
      (p : ℤ) ∣ b - a) :
    (b + a * ((q : ℤ) - 1)).natAbs.Coprime n := by
  by_contra hnot
  obtain ⟨p, hp, hpc, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hpI : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, Int.natCast_dvd.mp h, hpn⟩) hcop
  have hc : (p : ℤ) ∣ b + a * ((q : ℤ) - 1) := Int.natCast_dvd.mpr hpc
  rcases hsign p hp hpn with ha | hb
  · have hmul : (p : ℤ) ∣ a * (q : ℤ) := by
      have he : (b + a * ((q : ℤ) - 1)) - (b - a) = a * (q : ℤ) := by ring
      simpa only [he] using dvd_sub hc ha
    have hdiv : (p : ℤ) ∣ (q : ℤ) := (hpI.dvd_mul.mp hmul).resolve_left hpa
    have he : q = p := (hq.dvd_iff_eq hp.ne_one).mp (Int.natCast_dvd_natCast.mp hdiv)
    exact hmiss ⟨he ▸ hpn, he ▸ ha⟩
  · have hmul : (p : ℤ) ∣ a * ((q : ℤ) - 2) := by
      have he : (b + a * ((q : ℤ) - 1)) - (b + a) = a * ((q : ℤ) - 2) := by ring
      simpa only [he] using dvd_sub hc hb
    have hdiv : (p : ℤ) ∣ (q : ℤ) - 2 := (hpI.dvd_mul.mp hmul).resolve_left hpa
    have hcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hd : p ∣ q - 2 := Int.natCast_dvd_natCast.mp (by rwa [hcast])
    have hpq : p < q := by
      have hle := Nat.le_of_dvd (show 0 < q - 2 by omega) hd
      omega
    by_cases hp2 : p = 2
    · have h2q : 2 ∣ q := by
        have he := dvd_add (hp2 ▸ hd) (show 2 ∣ 2 by rfl)
        simpa only [Nat.sub_add_cancel (show 2 ≤ q by omega)] using he
      exact (hq.odd_of_ne_two (by omega)).not_two_dvd_nat h2q
    · have ha := hsmall p hp hp2 hpq hpn
      have htwo : (p : ℤ) ∣ (2 : ℤ) * a := by
        have he : (b + a) - (b - a) = 2 * a := by ring
        simpa only [he] using dvd_sub hb ha
      have hd2 : (p : ℤ) ∣ (2 : ℤ) := (hpI.dvd_mul.mp htwo).resolve_right hpa
      have he : 2 = p := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp
        (Int.natCast_dvd_natCast.mp hd2)
      exact hp2 he.symm

/-- A square-congruence version of the signed-anchor theorem. -/
theorem square_anchor_forward (n q : ℕ) (a b : ℤ)
    (hcop : a.natAbs.Coprime n)
    (hsquare : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ b ^ 2 - a ^ 2)
    (hq : q.Prime) (hq3 : 3 ≤ q)
    (hmiss : ¬ (q ∣ n ∧ (q : ℤ) ∣ b - a))
    (hsmall : ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ n →
      (p : ℤ) ∣ b - a) :
    (b + a * ((q : ℤ) - 1)).natAbs.Coprime n := by
  apply signed_anchor_forward n q a b hcop ?_ hq hq3 hmiss hsmall
  intro p hp hpn
  have hpI : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  apply hpI.dvd_mul.mp
  have he : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
  rw [he]
  exact hsquare p hp hpn


/-- At a signed anchor, the forward step `2a` can only be obstructed by `3`. -/
theorem square_anchor_step_two_iff (n : ℕ) (a b : ℤ)
    (hcop : a.natAbs.Coprime n)
    (hsquare : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ b ^ 2 - a ^ 2) :
    (b + 2 * a).natAbs.Coprime n ↔ ¬ (3 ∣ n ∧ (3 : ℤ) ∣ b - a) := by
  constructor
  · intro hgood hbad
    have hdiv : (3 : ℤ) ∣ b + 2 * a := by
      have he : b + 2 * a = (b - a) + 3 * a := by ring
      rw [he]
      exact dvd_add hbad.2 (dvd_mul_right 3 a)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨3, by decide, Int.natCast_dvd.mp hdiv, hbad.1⟩) hgood
  · intro hmiss
    have hsmall : ∀ p : ℕ, p.Prime → p ≠ 2 → p < 3 → p ∣ n →
        (p : ℤ) ∣ b - a := by
      intro p hp hp2 hp3 _
      have := hp.two_le
      omega
    have h := square_anchor_forward n 3 a b hcop hsquare (by decide)
      (by decide) hmiss hsmall
    simpa [mul_comm] using h

/-- A signed unit anchor has a coprime point at one of the two short shifts.
The direction cannot in general be prescribed. -/
theorem square_anchor_short_two_sided (n : ℕ) (a b : ℤ)
    (hcop : a.natAbs.Coprime n)
    (hsquare : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ b ^ 2 - a ^ 2) :
    (b + 2 * a).natAbs.Coprime n ∨ (b - 2 * a).natAbs.Coprime n := by
  by_cases h3 : 3 ∣ n ∧ (3 : ℤ) ∣ b - a
  · right
    have hsquare' : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ (-b) ^ 2 - a ^ 2 := by
      intro p hp hpn
      simpa only [neg_sq] using hsquare p hp hpn
    have hmiss : ¬ (3 ∣ n ∧ (3 : ℤ) ∣ -b - a) := by
      rintro ⟨_, hb⟩
      have hdiv : (3 : ℤ) ∣ 2 * a := by
        have he : -b - a = -(b + a) := by ring
        rw [he, dvd_neg] at hb
        have he' : (b + a) - (b - a) = 2 * a := by ring
        simpa only [he'] using dvd_sub hb h3.2
      have hpI : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      have hpa : (3 : ℤ) ∣ a := (hpI.dvd_mul.mp hdiv).resolve_left (by norm_num)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨3, by decide, Int.natCast_dvd.mp hpa, h3.1⟩) hcop
    have h := (square_anchor_step_two_iff n a (-b) hcop hsquare').mpr hmiss
    have he : -b + 2 * a = -(b - 2 * a) := by ring
    simpa only [he, Int.natAbs_neg] using h
  · left
    exact (square_anchor_step_two_iff n a b hcop hsquare).mpr h3


/-- A signed anchor of positive integral amplitude admits a positive unit
step bounded by a quadratic function of the number of prime factors.
The signed-anchor hypothesis is retained explicitly. -/
theorem exists_square_anchor_step (n k a : ℕ) (b : ℤ)
    (hn : 0 < n) (ha : 0 < a) (hk : n.primeFactors.card ≤ k)
    (hcop : a.Coprime n)
    (hsquare : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ b ^ 2 - (a : ℤ) ^ 2) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 32 * a * (k + 2) ^ 2 ∧
      (b + (t : ℤ)).natAbs.Coprime n := by
  classical
  let N := 32 * (k + 2) ^ 2
  have hc : (insert 2 n.primeFactors).card < (Nat.primesLE N).card := by
    have h₁ := Finset.card_insert_le 2 n.primeFactors
    have h₂ := primeCounting_square_bound (k + 2) (by omega)
    rw [Nat.primesLE_card_eq_primeCounting]
    dsimp [N]
    omega
  obtain ⟨q₀, hq₀, hq₀not⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hq₀N, hq₀prime⟩ := Nat.mem_primesLE.mp hq₀
  have hq₀ne : q₀ ≠ 2 := by
    intro h
    apply hq₀not
    simp only [h, Finset.mem_insert_self]
  have hq₀3 : 3 ≤ q₀ := by have := hq₀prime.two_le; omega
  have hq₀ndiv : ¬ q₀ ∣ n := by
    intro h
    exact hq₀not (Finset.mem_insert_of_mem (hq₀prime.mem_primeFactors h hn.ne'))
  let Good : ℕ → Prop := fun q ↦ q.Prime ∧ 3 ≤ q ∧
    ¬ (q ∣ n ∧ (q : ℤ) ∣ b - (a : ℤ))
  have hgood₀ : Good q₀ := ⟨hq₀prime, hq₀3, fun h ↦ hq₀ndiv h.1⟩
  have hex : ∃ q, Good q := ⟨q₀, hgood₀⟩
  let q := Nat.find hex
  have hgood : Good q := Nat.find_spec hex
  have hqN : q ≤ N := (Nat.find_min' hex hgood₀).trans hq₀N
  have hsmall : ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ n →
      (p : ℤ) ∣ b - (a : ℤ) := by
    intro p hp hp2 hpq _
    by_contra hnot
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact Nat.find_min hex hpq ⟨hp, hp3, fun h ↦ hnot h.2⟩
  have hunit := square_anchor_forward n q (a : ℤ) b (by simpa using hcop)
    hsquare hgood.1 hgood.2.1 hgood.2.2 hsmall
  refine ⟨a * (q - 1), Nat.mul_pos ha (by have := hgood.2.1; omega), ?_, ?_⟩
  · have h := Nat.mul_le_mul_left a (show q - 1 ≤ N by omega)
    dsimp [N] at h
    nlinarith
  · have he : ((a * (q - 1) : ℕ) : ℤ) = (a : ℤ) * ((q : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by have := hgood.2.1; omega)]
      norm_num
    simpa only [he] using hunit

end Erdos970
