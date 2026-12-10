import Submission.Proof.CriticalTransfer

/-! # One rotation of a finite interval past unused prime labels

Translation by a multiple of `n * denom (Nat.primesLE k0)` fixes both the
used phases and the prefix survivors (in interval coordinates). For each
eligible `p` choose a residue hitting at most the floor of the average
number of those survivors. CRT realizes the choices on one actual interval.
-/

namespace Erdos970.Research.Brun.Edge.CubeRotate
open Finset

/-- Shifting the start by any integer multiple of the modulus preserves coverage. -/
theorem covered_add_mul {n m : ℕ} {a : ℤ} (h : Sharp.Covered n a m) (t : ℤ) :
    Sharp.Covered n (a + n * t) m := by
  intro i hi
  change Int.gcd (a + n * t + i) n ≠ 1
  rw [add_right_comm a ((n : ℤ) * t) (i : ℤ), Int.gcd_add_mul_left_left]
  exact h i hi

/-- A shift divisible by all the prefix labels translates the survivors
bijectively. For row `d` one just tests divisibility at the translated site. -/
private theorem card_liv_shift (C : Finset ℕ) (d : ℕ) (a t : ℤ) (m : ℕ)
    (ht : ∀ q ∈ C, (q : ℤ) ∣ t) :
    (liv C d (a + t) m).card = ((liv C 1 a m).filter fun x => d ∣ (x + t).natAbs).card := by
  have hmem (x : ℤ) : x + t ∈ liv C d (a + t) m ↔
      x ∈ (liv C 1 a m).filter fun v => d ∣ (v + t).natAbs := by
    have hI : x + t ∈ Ico (a + t) (a + t + m) ↔ x ∈ Ico a (a + m) := by
      simp only [mem_Ico]; omega
    have hav : (∀ q ∈ C, ¬ q ∣ (x + t).natAbs) ↔ ∀ q ∈ C, ¬ q ∣ x.natAbs := by
      refine forall₂_congr fun q hq => not_congr ?_
      simp only [← Int.natCast_dvd, dvd_add_left (ht q hq)]
    simp only [liv, mem_filter, hI, hav, one_dvd, true_and, and_left_comm, and_comm]
  symm
  apply card_bij (fun (x : ℤ) _ => x + t)
  · exact fun x hx => (hmem x).mpr hx
  · exact fun _ _ _ _ he => add_right_cancel he
  · intro y hy
    exact ⟨y - t, (hmem (y - t)).mp (by simpa only [sub_add_cancel] using hy), sub_add_cancel ..⟩

/-- Sort the old sites `v` by the residue of `-v`. A sparse fiber can be
selected by `D*b` because `D` is invertible modulo `p`. -/
private theorem exists_light_phase (S : Finset ℤ) {p D : ℕ} (hp : 0 < p) (hD : D.Coprime p) :
    ∃ c : ℕ, ∀ b : ℕ, b ≡ c [MOD p] →
      (S.filter fun (v : ℤ) => p ∣ (v + (D * b : ℕ)).natAbs).card ≤ S.card / p := by
  have hlt : S.card < (range p).card * (S.card / p + 1) := by
    rw [card_range]; exact Nat.lt_mul_div_succ _ hp
  obtain ⟨r, hr, hlight⟩ := exists_card_fiber_lt_of_card_lt_mul (f := fun v : ℤ => (-v).natMod p) hlt
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_of_coprime r hD hp.ne'
  refine ⟨c, fun b hb => le_trans ?_ (Nat.le_of_lt_succ hlight)⟩
  apply card_le_card
  intro v hv
  obtain ⟨hvS, hhit⟩ := mem_filter.mp hv
  have he : Int.ModEq p (-v) (D * b : ℕ) := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add, add_comm]
    exact Int.natCast_dvd.mpr hhit
  have her := he.trans (Int.natCast_modEq_iff.mpr ((hb.mul_left D).trans hc))
  refine mem_filter.mpr ⟨hvS, ?_⟩
  change ((-v) % (p : ℤ)).toNat = r
  rw [her.eq, ← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt (mem_range.mp hr)]

/-- Bounded shift witness, with the pointwise integer cap on every new
`p`-phase of the cube survivors. The `b` here is common to the entire set `R`. -/
theorem exists_rotate_shift {k0 n : ℕ} (m : ℕ) (a : ℤ) {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ k0 < p ∧ ¬ p ∣ n) :
    let C := Nat.primesLE k0
    ∃ b < denom R, let a' := a + (n * denom C * b : ℕ)
      (liv C 1 a' m).card = (liv C 1 a m).card ∧
      ∀ p ∈ R, (liv C p a' m).card ≤ (liv C 1 a m).card / p := by
  classical
  let C := Nat.primesLE k0
  let D := n * denom C
  have hcop (p : ℕ) (hp : p ∈ R) : D.Coprime p := by
    obtain ⟨hp', hlt, hpn⟩ := hR p hp
    refine (hp'.coprime_iff_not_dvd.mpr hpn).symm.mul_left ?_
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hq) hp').mpr
      (ne_of_lt ((Nat.le_of_mem_primesLE hq).trans_lt hlt))
  have hphase (p : ℕ) (hp : p ∈ R) :=
    exists_light_phase (liv C 1 a m) (hR p hp).1.pos (hcop p hp)
  choose! c hc using hphase
  let B := Nat.chineseRemainderOfFinset c id R (fun p hp => (hR p hp).1.ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (hR p hp).1 (hR q hq).1).mpr hpq)
  let t : ℤ := (D * B.val : ℕ)
  have ht (q : ℕ) (hq : q ∈ C) : (q : ℤ) ∣ t := Int.natCast_dvd_natCast.mpr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_prod_of_mem id hq) n) B.val)
  refine ⟨B.val, Nat.chineseRemainderOfFinset_lt_prod _ _ _ _, ?_, ?_⟩
  · simpa only [one_dvd, filter_true] using card_liv_shift C 1 a t m ht
  · intro p hp
    exact (card_liv_shift C p a t m ht).le.trans (hc p hp B.val (B.property p hp))

/-- An actual first hit at `p > k0` is among the `p`-divisible sites
surviving the inclusive prefix. The intervening labels need not be free. -/
theorem firstHits_card_le_cube {k0 p : ℕ} (hlt : k0 < p) (a : ℤ) (m : ℕ) :
    (liv (Nat.primesBelow p) p a m).card ≤ (liv (Nat.primesLE k0) p a m).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hI, hd, hav⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hI, hd, fun q hq => hav q ?_⟩
  exact Nat.mem_primesBelow.mpr ⟨(Nat.le_of_mem_primesLE hq).trans_lt hlt, Nat.prime_of_mem_primesLE hq⟩

/-- On a single congruent interval of the original length, the full prefix
count is unchanged and the sum of first hits at unused labels is bounded by
that count times their reciprocal mass. The same start retains full coverage
whenever the original start was covered. -/
theorem exists_rotate {k0 n : ℕ} (m : ℕ) (_hn : 0 < n) (a : ℤ) {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ k0 < p ∧ ¬ p ∣ n) :
    let C := Nat.primesLE k0
    ∃ a' : ℤ, a' ≡ a [ZMOD n] ∧ (liv C 1 a' m).card = (liv C 1 a m).card ∧
      (∑ p ∈ R, ((liv (Nat.primesBelow p) p a' m).card : ℝ)) ≤
        ((liv C 1 a m).card : ℝ) * (∑ p ∈ R, (p : ℝ)⁻¹) ∧
      (Sharp.Covered n a m → Sharp.Covered n a' m) := by
  let C := Nat.primesLE k0
  obtain ⟨b, -, hcard, hphase⟩ := exists_rotate_shift m a hR
  let a' := a + (n * denom C * b : ℕ)
  have ha' : a' = a + n * (denom C * b : ℕ) := by simp only [a', Nat.cast_mul, mul_assoc]
  refine ⟨a', (Int.modEq_iff_add_fac.mpr ⟨(denom C * b : ℕ), ha'⟩).symm, hcard, ?_, ?_⟩
  · rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h := (firstHits_card_le_cube (hR p hp).2.1 a' m).trans (hphase p hp)
    rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr (hR p hp).1.pos : (0 : ℝ) < p)]
    exact_mod_cast (Nat.le_div_iff_mul_le (hR p hp).1.pos).mp h
  · intro h
    rw [ha']
    exact covered_add_mul h _

end Erdos970.Research.Brun.Edge.CubeRotate
