import Submission.Proof.PackClique

/-!
# Packing on a short bank of compatible translates

Index sites by offsets `i ∈ s`, so that the same ordered pair can be tracked across
origins. A conflict prime must divide the offset difference. Two different primes
above `x` cannot both do so for distinct offsets in `[0, x²)`. At the one possible
moving prime the bank also uses distinct residues for `0 ≤ h < x`.
-/

namespace Erdos970.Research.Brun.Pack
open Finset

/-- Site with offset `i` on bank translate `h`, for origin `a` and step `n`. -/
def bankSite (a : ℤ) (n h i : ℕ) : ℤ := a + (h : ℤ) * n + i

/-- Conflict on a translate; distinctness of offsets is imposed by `orderedConflictCount`. -/
abbrev bankConflict (a : ℤ) (n h i j : ℕ) : Prop :=
  ¬ (bankSite a n h i).natAbs.Coprime (bankSite a n h j).natAbs

/-- All prescribed phases modulo divisors of the step are preserved on every translate. -/
theorem bankSite_modEq {a : ℤ} {d n : ℕ} (hd : d ∣ n) (h i : ℕ) :
    bankSite a n h i ≡ a + i [ZMOD d] := by
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd)
  exact (Int.add_mul_modulus_modEq_iff.mpr Int.ModEq.rfl).add_right _

/-- In particular the fixed rows hit exactly the same offsets. -/
theorem dvd_bankSite_iff {a : ℤ} {d n : ℕ} (hd : d ∣ n) (h i : ℕ) :
    d ∣ (bankSite a n h i).natAbs ↔ d ∣ (a + i).natAbs := by
  simpa only [Int.natCast_dvd] using (bankSite_modEq (a := a) hd h i).dvd_iff

/-- A conflict has a moving prime witness, modulo which the two offsets coincide. -/
private theorem moving_witness {a : ℤ} {x n h i j : ℕ} (hn : 0 < n)
    (hstep : primorial x ∣ n) (havoid : ∀ p ∈ n.primeFactors, ¬ p ∣ (a + i).natAbs)
    (hbad : bankConflict a n h i j) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p.Coprime n ∧ (p : ℤ) ∣ bankSite a n h i ∧ i ≡ j [MOD p] := by
  obtain ⟨p, hp, hi, hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hmove : ¬ p ∣ n := fun hpn => havoid p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩)
    ((dvd_bankSite_iff hpn h i).mp hi)
  have hxp : x < p := lt_of_not_ge fun hle => hmove ((hp.dvd_primorial_iff.mpr hle).trans hstep)
  have hpi := Int.natCast_dvd.mpr hi
  have hpj := Int.natCast_dvd.mpr hj
  refine ⟨p, hp, hxp, hp.coprime_iff_not_dvd.mpr hmove, hpi, ?_⟩
  exact Int.natCast_modEq_iff.mp (Int.ModEq.add_left_cancel' _ (hpi.modEq_zero_int.trans hpj.zero_modEq_int))

/-- A given off-diagonal conflict cannot occur at two different bank indices. -/
theorem bank_conflict_index_unique {a : ℤ} {x n h k i j : ℕ} (hn : 0 < n)
    (hstep : primorial x ∣ n) (hi : i < x ^ 2) (hj : j < x ^ 2) (hij : i ≠ j)
    (havoid : ∀ p ∈ n.primeFactors, ¬ p ∣ (a + i).natAbs) (hh : h < x) (hk : k < x)
    (hhbad : bankConflict a n h i j) (hkbad : bankConflict a n k i j) : h = k := by
  obtain ⟨p, hp, hxp, hpn, hph, hpij⟩ := moving_witness hn hstep havoid hhbad
  obtain ⟨q, hq, hxq, -, hqk, hqij⟩ := moving_witness hn hstep havoid hkbad
  have hpq : p = q := by
    by_contra hne
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hne)).mp ⟨hpij, hqij⟩
    have hbound : x ^ 2 ≤ p * q := by simpa only [sq] using Nat.mul_le_mul hxp.le hxq.le
    exact hij (hm.eq_of_lt_of_lt (hi.trans_le hbound) (hj.trans_le hbound))
  subst q
  have hprod : h * n ≡ k * n [MOD p] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact Int.ModEq.add_left_cancel' a
      (Int.ModEq.add_right_cancel' i (hph.modEq_zero_int.trans hqk.zero_modEq_int))
  exact (hprod.cancel_right_of_coprime hpn).eq_of_lt_of_lt (hh.trans hxp) (hk.trans hxp)

/-- The *sum*, not the mean, of the ordered off-diagonal conflict counts on the bank
is bounded by the number of ordered distinct pairs of offsets. -/
theorem bank_total_conflicts_le {s : Finset ℕ} {a : ℤ} {x n : ℕ} (hn : 0 < n)
    (hstep : primorial x ∣ n) (hs : ∀ i ∈ s, i < x ^ 2)
    (havoid : ∀ i ∈ s, ∀ p ∈ n.primeFactors, ¬ p ∣ (a + i).natAbs) :
    ∑ h ∈ range x, orderedConflictCount s (bankConflict a n h) ≤ s.card * (s.card - 1) := by
  let edges (h : ℕ) := s.offDiag.filter fun ij => bankConflict a n h ij.1 ij.2
  have hd : (range x : Set ℕ).PairwiseDisjoint edges := by
    intro h hh k hk hne
    refine disjoint_left.mpr ?_
    intro ij heh hek
    obtain ⟨hij, hbad⟩ := mem_filter.mp heh
    obtain ⟨hi, hj, hneij⟩ := mem_offDiag.mp hij
    exact hne (bank_conflict_index_unique hn hstep (hs _ hi) (hs _ hj) hneij (havoid _ hi)
      (mem_range.mp hh) (mem_range.mp hk) hbad (mem_filter.mp hek).2)
  calc
    _ = ∑ h ∈ range x, (edges h).card := by simp only [edges, orderedConflictCount_eq_offDiag]
    _ = ((range x).biUnion edges).card := (card_biUnion hd).symm
    _ ≤ s.offDiag.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
    _ = _ := by rw [offDiag_card, Nat.mul_sub_one]

/-- Apply the finite packing inequality at an index with a given conflict budget. -/
private theorem pack_at_bank_index {s : Finset ℕ} {a : ℤ} {n h x b : ℕ}
    (hE : x * orderedConflictCount s (bankConflict a n h) ≤ s.card * b) :
    ∃ T ⊆ s, (T : Set ℕ).Pairwise (fun i j =>
      (bankSite a n h i).natAbs.Coprime (bankSite a n h j).natAbs) ∧
      s.card * x ≤ T.card * (x + b) := by
  obtain ⟨T, hTs, hT, hsize⟩ := pack_clique s (bankConflict a n h) (fun _ _ hbad hc => hbad hc.symm)
  refine ⟨T, hTs, fun _ hi _ hj hij => not_not.mp (hT hi hj hij), ?_⟩
  rcases Nat.eq_zero_or_pos s.card with ht | ht
  · simp [ht]
  apply Nat.le_of_mul_le_mul_left (c := s.card) _ ht
  linarith only [Nat.mul_le_mul_left x hsize, Nat.mul_le_mul_left T.card hE]

/-- **Short-bank packing.** Some compatible translate among the first `x` has a
pairwise coprime subset of size at least `t*x/(x+t)`, where `t = s.card`.
There is no lower-bound hypothesis on `t`. -/
theorem pack_bank {s : Finset ℕ} {a : ℤ} {x n : ℕ} (hx : 2 ≤ x) (hn : 0 < n)
    (hstep : primorial x ∣ n) (hs : ∀ i ∈ s, i < x ^ 2)
    (havoid : ∀ i ∈ s, ∀ p ∈ n.primeFactors, ¬ p ∣ (a + i).natAbs) :
    ∃ h < x, ∃ T ⊆ s, (T : Set ℕ).Pairwise (fun i j =>
      (bankSite a n h i).natAbs.Coprime (bankSite a n h j).natAbs) ∧
      s.card * x ≤ T.card * (x + s.card) := by
  let E := fun h => orderedConflictCount s (bankConflict a n h)
  obtain ⟨h, hh, hmin⟩ := (range x).exists_min_image E (nonempty_range_iff.mpr (by omega))
  have havg : x * E h ≤ ∑ k ∈ range x, E k := by
    simpa using (range x).card_nsmul_le_sum E (E h) hmin
  have hbound := havg.trans (bank_total_conflicts_le hn hstep hs havoid)
  exact ⟨h, mem_range.mp hh, pack_at_bank_index (hbound.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))⟩

/-- The finite Markov bound in multiplication form, including a zero budget. -/
private theorem half_bank_low_count (E : ℕ → ℕ) {x B : ℕ} (h : ∑ k ∈ range x, E k ≤ B) :
    x ≤ 2 * ((range x).filter fun k => x * E k ≤ 2 * B).card := by
  let bad := (range x).filter fun k => ¬ x * E k ≤ 2 * B
  have hpart : ((range x).filter fun k => x * E k ≤ 2 * B).card + bad.card = x :=
    (card_filter_add_card_filter_not _).trans (card_range _)
  by_contra! hfew
  have hne : bad.Nonempty := card_pos.mp (by omega)
  have hlow : bad.card * (2 * B) < ∑ k ∈ bad, x * E k := by
    simpa using sum_lt_sum_of_nonempty (f := fun _ => 2 * B) (g := fun k => x * E k) hne
      (fun k hk => lt_of_not_ge (mem_filter.mp hk).2)
  have hb : ∑ k ∈ bad, E k ≤ B := (sum_le_sum_of_subset (filter_subset _ _)).trans h
  rw [← mul_sum] at hlow
  have hcount : x ≤ 2 * bad.card := by omega
  linarith only [hlow.trans_le (Nat.mul_le_mul_left x hb), Nat.mul_le_mul_right B hcount]

/-- At the cost of a factor two in the conflict budget, at least half the bank
has a packing. The favorable indices need not be consecutive. -/
theorem pack_bank_half {s : Finset ℕ} {a : ℤ} {x n : ℕ} (hn : 0 < n)
    (hstep : primorial x ∣ n) (hs : ∀ i ∈ s, i < x ^ 2)
    (havoid : ∀ i ∈ s, ∀ p ∈ n.primeFactors, ¬ p ∣ (a + i).natAbs) :
    ∃ H ⊆ range x, x ≤ 2 * H.card ∧ ∀ h ∈ H,
      ∃ T ⊆ s, (T : Set ℕ).Pairwise (fun i j =>
        (bankSite a n h i).natAbs.Coprime (bankSite a n h j).natAbs) ∧
        s.card * x ≤ T.card * (x + 2 * (s.card - 1)) := by
  let E := fun h => orderedConflictCount s (bankConflict a n h)
  have hsum := bank_total_conflicts_le hn hstep hs havoid
  refine ⟨(range x).filter _, filter_subset _ _, half_bank_low_count E hsum, ?_⟩
  intro h hh
  apply pack_at_bank_index
  simpa only [mul_left_comm] using (mem_filter.mp hh).2

end Erdos970.Research.Brun.Pack
