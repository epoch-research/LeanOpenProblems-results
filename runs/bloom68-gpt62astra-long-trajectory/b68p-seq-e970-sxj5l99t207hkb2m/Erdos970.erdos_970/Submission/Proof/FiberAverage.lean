import Submission.Proof.CriticalTransfer

/-! # Averaging over completions of a finite prime set

The sites sieved by `t` stay fixed. Only the tests at primes of `u` are shifted:
shift `b` forbids the class `-b` at each such prime. For each fixed site, exactly
`(denom u).totient` shifts in a full period let it survive.
-/

namespace Erdos970.Research.Brun.Sharp
open Finset

/-- Sites of the original interval surviving `t` and the shifted tests at `u`. -/
def liftSet (t u : Finset ℕ) (a : ℤ) (m b : ℕ) : Finset ℤ :=
  (liv t 1 a m).filter fun v => ∀ p ∈ u, ¬ p ∣ (v + (b : ℤ)).natAbs

@[simp] theorem mem_liftSet {t u : Finset ℕ} {a v : ℤ} {m b : ℕ} :
    v ∈ liftSet t u a m b ↔ v ∈ liv t 1 a m ∧ ∀ p ∈ u, ¬ p ∣ (v + (b : ℤ)).natAbs :=
  mem_filter

/-- Number of surviving sites for the common shift `b`. -/
def liftCount (t u : Finset ℕ) (a : ℤ) (m b : ℕ) : ℕ := (liftSet t u a m b).card

/-- The shifted divisibility test bans the residue `-b`, even at negative sites. -/
theorem lift_dvd_iff_modEq (p b : ℕ) (v : ℤ) :
    p ∣ (v + (b : ℤ)).natAbs ↔ Int.ModEq (p : ℤ) v (-(b : ℤ)) := by
  rw [← Int.natCast_dvd, Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add]

private theorem emod_toNat_modEq (v : ℤ) {d : ℕ} (hd : d ≠ 0) :
    Int.ModEq (d : ℤ) (((v % (d : ℤ)).toNat : ℕ) : ℤ) v := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hd))]
  exact Int.mod_modEq _ _

/-- Independently prescribed forbidden residues at the primes of `u` are realized
by exactly one common shift in the averaging range. -/
theorem existsUnique_liftShift {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime) (r : ℕ → ℤ) :
    ∃! b : ℕ, b < denom u ∧ ∀ p ∈ u, Int.ModEq (p : ℤ) (-(b : ℤ)) (r p) := by
  let f (p : ℕ) := ((-r p) % (p : ℤ)).toNat
  let b := Nat.chineseRemainderOfFinset f id u (fun p hp => (hu p hp).ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (hu p hp) (hu q hq)).mpr hpq)
  have hb : b.val < denom u := Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
  have hphase (p : ℕ) (hp : p ∈ u) : Int.ModEq (p : ℤ) (-(b.val : ℤ)) (r p) := by
    have h : Int.ModEq (p : ℤ) (b.val : ℤ) (f p : ℤ) := Int.natCast_modEq_iff.mpr (b.property p hp)
    simpa only [neg_neg] using (h.trans (emod_toNat_modEq (-r p) (hu p hp).ne_zero)).neg
  refine ⟨b.val, ⟨hb, hphase⟩, ?_⟩
  rintro c ⟨hc, hcr⟩
  suffices h : Nat.ModEq (denom u) c b.val from h.eq_of_lt_of_lt hc hb
  apply Nat.modEq_iff_dvd.mpr <| Int.natCast_dvd.mpr <| prod_primes_dvd _ (fun p hp => (hu p hp).prime) ?_
  intro p hp
  exact Int.natCast_dvd.mp (Int.neg_modEq_neg.mp ((hcr p hp).trans (hphase p hp).symm)).dvd

/-- The number of good shifts for a single integer site in a full period. -/
theorem card_liftShifts {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime) (v : ℤ) :
    ((range (denom u)).filter (fun b : ℕ => ∀ p ∈ u, ¬ p ∣ (v + (b : ℤ)).natAbs)).card =
      (denom u).totient := by
  have hd : 0 < denom u := prod_pos fun p hp => (hu p hp).pos
  let q := (v % (denom u : ℤ)).toNat
  have hq : Int.ModEq (denom u : ℤ) (q : ℤ) v := emod_toNat_modEq v hd.ne'
  have good (b : ℕ) : (∀ p ∈ u, ¬ p ∣ (v + (b : ℤ)).natAbs) ↔ (denom u).Coprime (q + b) := by
    rw [denom, Nat.coprime_prod_left_iff]
    refine forall₂_congr fun p hp => ?_
    rw [(hu p hp).coprime_iff_not_dvd]
    apply not_congr
    have h := (hq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem id hp))).add_right b
    simpa only [← Nat.cast_add, Int.natCast_dvd, Int.natAbs_natCast, id_eq] using h.dvd_iff.symm
  -- Count coprime integers in the translated natural interval `[q, q + denom u)`.
  simpa only [card_filter, good, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] using
    Nat.filter_coprime_Ico_eq_totient (denom u) q

/-- Euler's product formula for the real volume used by `Brun`. -/
theorem natCast_totient_denom {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime) :
    ((denom u).totient : ℝ) = (denom u : ℝ) * vol u := by
  have hf : (denom u).primeFactors = u := Nat.primeFactors_prod hu
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv, hf, vol] using
    congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (denom u))

/-- Exact sum over all completions. No hypothesis on the original set `t`,
and no disjointness or length hypothesis, is required. -/
theorem sum_liftCount {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime) (t : Finset ℕ) (a : ℤ) (m : ℕ) :
    (∑ b ∈ range (denom u), (liftCount t u a m b : ℝ)) =
      (denom u : ℝ) * vol u * ((liv t 1 a m).card : ℝ) := by
  simp only [liftCount, liftSet, natCast_card_filter]
  rw [sum_comm]
  simp only [sum_boole, card_liftShifts hu, sum_const, nsmul_eq_mul, natCast_totient_denom hu]
  rw [mul_comm]

/-- A single completion attains at least the average survival count. -/
theorem exists_liftCount_ge {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime) (t : Finset ℕ) (a : ℤ) (m : ℕ) :
    ∃ b < denom u, vol u * ((liv t 1 a m).card : ℝ) ≤ (liftCount t u a m b : ℝ) := by
  have hn : (range (denom u)).Nonempty := ⟨0, mem_range.mpr (prod_pos fun p hp => (hu p hp).pos)⟩
  obtain ⟨b, hb, h⟩ := exists_le_of_sum_le hn
    (f := fun _ => vol u * ((liv t 1 a m).card : ℝ)) (g := fun b => (liftCount t u a m b : ℝ)) (by
      rw [sum_const, card_range, nsmul_eq_mul, sum_liftCount hu, mul_assoc])
  exact ⟨b, mem_range.mp hb, h⟩

end Erdos970.Research.Brun.Sharp
