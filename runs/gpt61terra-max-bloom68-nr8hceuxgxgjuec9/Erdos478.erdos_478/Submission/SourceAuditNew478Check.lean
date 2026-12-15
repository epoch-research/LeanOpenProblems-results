import FormalConjecturesUtil

/-!
Independent semantic checks for the Erdős 478 statement. This file does not import
`Submission.Spec`, and neither assumes nor proves the conjecture or its negation.
The main definitions reproduce the objects in the specification;
`gapRoots` is used only for the finite source check.
-/

open Filter
open scoped Topology BigOperators

namespace Audit478Checks

def A (p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 p).image (fun k => Nat.factorial k % p)

noncomputable def ratio (p : ℕ) : ℝ := (A p).card / (p : ℝ)

noncomputable def target : ℝ := 1 - 1 / Real.exp 1

def primesFilter : Filter ℕ := atTop ⊓ Filter.principal {p : ℕ | p.Prime}

theorem prime_filter_nebot : primesFilter.NeBot := by
  apply Filter.frequently_mem_iff_neBot.mp
  apply Filter.frequently_atTop.mpr
  exact Nat.exists_infinite_primes

theorem precise_limit_iff :
    Tendsto ratio primesFilter (nhds target) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
        |ratio p - target| < ε := by
  simp only [Metric.tendsto_nhds, primesFilter, Filter.eventually_inf_principal,
    Filter.eventually_atTop, Set.mem_ofPred_eq, Real.dist_eq]

theorem precise_nonlimit_iff :
    ¬ Tendsto ratio primesFilter (nhds target) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
        ε ≤ |ratio p - target| := by
  rw [precise_limit_iff]
  push Not
  rfl

theorem residue_card_bound (p : ℕ) : (A p).card ≤ p - 1 := by
  simpa [A, Nat.card_Ico] using
    (Finset.card_image_le : ((Finset.Ico 1 p).image
      (fun k => Nat.factorial k % p)).card ≤ (Finset.Ico 1 p).card)

theorem remainder_nonzero {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    k.factorial % p ≠ 0 := by
  intro h
  have hdvd : p ∣ k.factorial := Nat.dvd_of_mod_eq_zero h
  exact (not_le_of_gt hk) (hp.dvd_factorial.mp hdvd)

theorem remainder_lt {p k : ℕ} (hp : p.Prime) : k.factorial % p < p :=
  Nat.mod_lt _ hp.pos

theorem target_bounds : 0 < target ∧ target < 1 := by
  have he : 1 < Real.exp 1 := by
    simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num))
  have hepos : 0 < Real.exp 1 := lt_trans (by norm_num) he
  unfold target
  constructor
  · have hi : (1 : ℝ) / Real.exp 1 < 1 := (div_lt_one hepos).mpr he
    linarith
  · have hi : 0 < (1 : ℝ) / Real.exp 1 := one_div_pos.mpr hepos
    linarith

theorem prime_image_subset {p : ℕ} (hp : p.Prime) : A p ⊆ Finset.Ico 1 p := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
  have hkp := (Finset.mem_Ico.mp hk).2
  exact Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr (remainder_nonzero hp hkp),
    remainder_lt hp⟩

theorem zero_index_does_not_change_image {p : ℕ} (hp : p.Prime) :
    (Finset.Ico 0 p).image (fun k => Nat.factorial k % p) = A p := by
  ext a
  simp only [Finset.mem_image, Finset.mem_Ico, Nat.zero_le, true_and, A]
  constructor
  · rintro ⟨k, hk, hka⟩
    by_cases hk0 : k = 0
    · subst k
      exact ⟨1, ⟨le_rfl, hp.one_lt⟩, by simpa using hka⟩
    · exact ⟨k, ⟨Nat.one_le_iff_ne_zero.mpr hk0, hk⟩, hka⟩
  · rintro ⟨k, ⟨_, hk⟩, hka⟩
    exact ⟨k, hk, hka⟩

theorem factorial_at_modulus_is_zero (p : ℕ) (hp : 0 < p) :
    p.factorial % p = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hp le_rfl)

theorem zero_notin_image {p : ℕ} (hp : p.Prime) : 0 ∉ A p := by
  intro h
  obtain ⟨k, hk, hk0⟩ := Finset.mem_image.mp h
  exact remainder_nonzero hp (Finset.mem_Ico.mp hk).2 hk0

theorem image_with_factorial_p {p : ℕ} (hp : p.Prime) :
    (Finset.Icc 1 p).image (fun k => Nat.factorial k % p) = insert 0 (A p) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, A, Finset.mem_Ico]
  constructor
  · rintro ⟨k, ⟨hk1, hkp⟩, heq⟩
    by_cases he : k = p
    · subst k
      left
      rw [factorial_at_modulus_is_zero p hp.pos] at heq
      exact heq.symm
    · right
      exact ⟨k, ⟨hk1, lt_of_le_of_ne hkp he⟩, heq⟩
  · rintro (rfl | ⟨k, ⟨hk1, hkp⟩, heq⟩)
    · exact ⟨p, ⟨hp.one_le, le_rfl⟩, factorial_at_modulus_is_zero p hp.pos⟩
    · exact ⟨k, ⟨hk1, hkp.le⟩, heq⟩

theorem image_with_factorial_p_card {p : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 p).image (fun k => Nat.factorial k % p)).card = (A p).card + 1 := by
  rw [image_with_factorial_p hp, Finset.card_insert_of_notMem (zero_notin_image hp)]

theorem limit_is_unique {x : ℝ} (hx : Tendsto ratio primesFilter (nhds x))
    (ht : Tendsto ratio primesFilter (nhds target)) : x = target := by
  have : primesFilter.NeBot := prime_filter_nebot
  exact tendsto_nhds_unique hx ht

/-- Roots of the gap polynomial `t (t+1) ... (t+d-1) - 1` modulo `p`. -/
def gapRoots (p d : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun t => (∏ i ∈ Finset.range d, (t + i)) % p = 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem card23 : (A 23).card = 16 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem gap_roots23_exact :
    gapRoots 23 3 = {2, 9} ∧ gapRoots 23 5 = ∅ ∧ gapRoots 23 7 = {2, 5} ∧
    gapRoots 23 9 = ∅ ∧ gapRoots 23 11 = {1} ∧ gapRoots 23 13 = {9} ∧
    gapRoots 23 15 = ∅ ∧ gapRoots 23 17 = {5} ∧ gapRoots 23 19 = ∅ ∧
    gapRoots 23 21 = {1} := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem gap_roots23_card_sum :
    (gapRoots 23 3).card + (gapRoots 23 5).card + (gapRoots 23 7).card +
    (gapRoots 23 9).card + (gapRoots 23 11).card + (gapRoots 23 13).card +
    (gapRoots 23 15).card + (gapRoots 23 17).card + (gapRoots 23 19).card +
    (gapRoots 23 21).card = 8 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem collisions101 :
    Nat.factorial 18 % 101 = 26 ∧ Nat.factorial 21 % 101 = 26 ∧
    Nat.factorial 23 % 101 = 26 := by decide

#print axioms prime_filter_nebot
#print axioms precise_limit_iff
#print axioms precise_nonlimit_iff
#print axioms residue_card_bound
#print axioms remainder_nonzero
#print axioms remainder_lt
#print axioms target_bounds
#print axioms prime_image_subset
#print axioms zero_index_does_not_change_image
#print axioms factorial_at_modulus_is_zero
#print axioms zero_notin_image
#print axioms image_with_factorial_p
#print axioms image_with_factorial_p_card
#print axioms limit_is_unique
#print axioms card23
#print axioms gap_roots23_exact
#print axioms gap_roots23_card_sum
#print axioms collisions101

-- Computation is diagnostic, not a proof of any asymptotic statement.
#eval [2, 3, 5, 7, 11, 23, 101].map (fun p : ℕ => (p, (A p).card))

end Audit478Checks
