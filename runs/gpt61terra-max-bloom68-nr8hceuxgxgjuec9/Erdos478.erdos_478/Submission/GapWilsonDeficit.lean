import Submission.GapTwoCollisions
import Submission.WilsonBounds

/-!
# A factorial-image deficit from gap-two collisions and Wilson's theorem

For primes greater than five, the Wilson collision at the index `p - 2`
is independent of the upper endpoints of the gap-two collisions.  Thus these
finite collisions combine to give an additional missing residue.  This is an
unconditional finite bound and does not prove the Erdős 478 density limit.
-/

open Finset Polynomial

namespace Erdos478

/-- If every deleted index repeats a strictly earlier index, removing all of
    them preserves the image, even when their repetition chains overlap. -/
theorem card_image_add_card_le_of_backward_repeats {β : Type*} [DecidableEq β]
    (s r : Finset ℕ) (f : ℕ → β) (hr : r ⊆ s)
    (hrep : ∀ n ∈ r, ∃ m ∈ s, m < n ∧ f m = f n) :
    (s.image f).card + r.card ≤ s.card := by
  classical
  have hex : ∀ n, n ∈ s → ∃ m ∈ s \ r, f m = f n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hnr : n ∈ r
      · obtain ⟨m, hms, hmn, hmf⟩ := hrep n hnr
        obtain ⟨k, hk, hkf⟩ := ih m hmn hms
        exact ⟨k, hk, hkf.trans hmf⟩
      · exact ⟨n, Finset.mem_sdiff.mpr ⟨hn, hnr⟩, rfl⟩
  have himage : s.image f ⊆ (s \ r).image f := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨m, hm, hmf⟩ := hex n hn
    exact Finset.mem_image.mpr ⟨m, hm, hmf⟩
  have hc := (Finset.card_le_card himage).trans Finset.card_image_le
  have hd := Finset.card_sdiff_add_card_eq_card hr
  omega

/-- The larger endpoints of the collisions at gap two. -/
def gapTwoUpperEndpoints (p : ℕ) : Finset ℕ :=
  (gapTwoCollisions p).image (fun n => n + 2)

theorem gapTwoUpperEndpoints_card (p : ℕ) :
    (gapTwoUpperEndpoints p).card = (gapTwoCollisions p).card := by
  unfold gapTwoUpperEndpoints
  apply Finset.card_image_of_injective
  intro a b hab
  change a + 2 = b + 2 at hab
  omega

theorem gapTwoUpperEndpoints_subset (p : ℕ) :
    gapTwoUpperEndpoints p ⊆ Finset.Ico 1 p := by
  intro k hk
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
  have h := (mem_gapTwoCollisions p n).mp hn
  exact Finset.mem_Ico.mpr ⟨by omega, h.2.1⟩

/-- The Wilson index `p-2` is not the upper endpoint of a gap-two collision
    when `p` is a prime exceeding five. -/
theorem wilson_index_notin_gapTwoUpperEndpoints (p : ℕ) (hp : p.Prime)
    (hp5 : 5 < p) : p - 2 ∉ gapTwoUpperEndpoints p := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  obtain ⟨n, hn, hne⟩ := Finset.mem_image.mp h
  have hnmem := (mem_gapTwoCollisions p n).mp hn
  have hnlt : n < p := by omega
  have hnp : n + 4 = p := by omega
  have hc := congrArg (fun k : ℕ => (k : ZMod p)) hnp
  have hncast : (n : ZMod p) + 4 = 0 := by simpa using hc
  have hval : (n : ZMod p) = -4 := by linear_combination hncast
  have hpoly := (factorialCollisionPolynomial_eval_eq_zero_iff p n 2 hp hnlt).mpr hnmem.2.2
  rw [factorialCollisionPolynomial_eval_two, hval] at hpoly
  have h5 : (5 : ZMod p) = 0 := by linear_combination hpoly
  have hdiv : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h5
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) hp5) hdiv

/-- Wilson's repeated residue gives one further deletion in addition to all
    gap-two collisions. -/
theorem factorialSupport_gapTwo_wilson_card_bound (p : ℕ) (hp : p.Prime)
    (hp5 : 5 < p) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card +
      (gapTwoCollisions p).card + 1 ≤ p - 1 := by
  classical
  let s : Finset ℕ := Finset.Ico 1 p
  let c : Finset ℕ := gapTwoUpperEndpoints p
  let r : Finset ℕ := insert (p - 2) c
  let f : ℕ → ℕ := fun n => n.factorial % p
  have hnot : p - 2 ∉ c := wilson_index_notin_gapTwoUpperEndpoints p hp hp5
  have hr : r ⊆ s := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · exact gapTwoUpperEndpoints_subset p hn
  have hrep : ∀ n ∈ r, ∃ m ∈ s, m < n ∧ f m = f n := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by omega, ?_⟩
      exact (factorial_sub_two_mod_eq_factorial_one p hp).symm
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have h := (mem_gapTwoCollisions p m).mp hm
      exact ⟨m, Finset.mem_Ico.mpr ⟨h.1, by omega⟩, by omega, h.2.2⟩
  have h := card_image_add_card_le_of_backward_repeats s r f hr hrep
  have hrCard : r.card = (gapTwoCollisions p).card + 1 := by
    rw [Finset.card_insert_of_notMem hnot, gapTwoUpperEndpoints_card]
  rw [hrCard] at h
  simpa only [s, f, Nat.card_Ico, Nat.add_assoc] using h

/-- Every prime greater than five in the indicated classes has at least
    three fewer factorial residues than the `p-1` possible nonzero residues. -/
theorem factorialSupport_card_le_sub_four_of_mod_five
    (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hclass : p % 5 = 1 ∨ p % 5 = 4) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card ≤ p - 4 := by
  have hcard := (gapTwoCollisions_card_eq_two_iff p hp hp5).mpr hclass
  have h := factorialSupport_gapTwo_wilson_card_bound p hp hp5
  rw [hcard] at h
  omega

/-- Infinitely many primes satisfy the preceding finite deficit. -/
theorem infinite_primes_factorialSupport_deficit_three :
    {p : ℕ | p.Prime ∧ 5 < p ∧
      ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card ≤ p - 4}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hpN, hp5, hp, hclass, hcard⟩ :=
    exists_prime_gt_gapTwo_card_in_class N 1 (by omega) (by omega)
  exact ⟨p, ⟨hp, hp5, factorialSupport_card_le_sub_four_of_mod_five p hp hp5
    (Or.inl hclass)⟩, hpN⟩

/-- The last index is not the upper endpoint of a gap-two collision. -/
theorem last_index_notin_gapTwoUpperEndpoints (p : ℕ) (hp : p.Prime)
    (hp5 : 5 < p) : p - 1 ∉ gapTwoUpperEndpoints p := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  obtain ⟨n, hn, hne⟩ := Finset.mem_image.mp h
  have hnmem := (mem_gapTwoCollisions p n).mp hn
  have hnlt : n < p := by omega
  have hnp : n + 3 = p := by omega
  have hc := congrArg (fun k : ℕ => (k : ZMod p)) hnp
  have hncast : (n : ZMod p) + 3 = 0 := by simpa using hc
  have hval : (n : ZMod p) = -3 := by linear_combination hncast
  have hpoly := (factorialCollisionPolynomial_eval_eq_zero_iff p n 2 hp hnlt).mpr hnmem.2.2
  rw [factorialCollisionPolynomial_eval_two, hval] at hpoly
  have h1 : (1 : ZMod p) = 0 := by linear_combination hpoly
  exact one_ne_zero h1

/-- For primes congruent to 3 modulo 4, the midpoint is not the upper
    endpoint of a gap-two collision. -/
theorem midpoint_notin_gapTwoUpperEndpoints (p : ℕ) (hp : p.Prime)
    (hp5 : 5 < p) (hmod : p % 4 = 3) :
    (p - 1) / 2 ∉ gapTwoUpperEndpoints p := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  obtain ⟨n, hn, hne⟩ := Finset.mem_image.mp h
  have hnmem := (mem_gapTwoCollisions p n).mp hn
  have hnlt : n < p := by omega
  have hnp : 2 * n + 5 = p := by omega
  have hc := congrArg (fun k : ℕ => (k : ZMod p)) hnp
  have hncast : 2 * (n : ZMod p) + 5 = 0 := by simpa using hc
  have hval : 2 * (n : ZMod p) + 3 = -2 := by linear_combination hncast
  have hp2 : p ≠ 2 := by omega
  have hdisc := (factorial_mod_gapTwo_discriminant_iff p n hp hp2 hnlt).mp hnmem.2.2
  rw [hval] at hdisc
  have h1 : (1 : ZMod p) = 0 := by linear_combination -hdisc
  exact one_ne_zero h1

/-- Any additional backward collision away from the gap-two and Wilson
    endpoints gives one more deletion. -/
theorem factorialSupport_gapTwo_wilson_extra_card_bound (p t w : ℕ)
    (hp : p.Prime) (hp5 : 5 < p) (ht : t ∈ Finset.Ico 1 p)
    (htne : t ≠ p - 2) (htnot : t ∉ gapTwoUpperEndpoints p)
    (hw : w ∈ Finset.Ico 1 p) (hwt : w < t)
    (hwtf : w.factorial % p = t.factorial % p) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card +
      (gapTwoCollisions p).card + 2 ≤ p - 1 := by
  classical
  let s : Finset ℕ := Finset.Ico 1 p
  let c : Finset ℕ := gapTwoUpperEndpoints p
  let r : Finset ℕ := insert (p - 2) (insert t c)
  let f : ℕ → ℕ := fun n => n.factorial % p
  have hnot : p - 2 ∉ c := wilson_index_notin_gapTwoUpperEndpoints p hp hp5
  have hnot' : p - 2 ∉ insert t c := by simp [Ne.symm htne, hnot]
  have hr : r ⊆ s := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact ht
    · exact gapTwoUpperEndpoints_subset p hn
  have hrep : ∀ n ∈ r, ∃ m ∈ s, m < n ∧ f m = f n := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by omega, ?_⟩
      exact (factorial_sub_two_mod_eq_factorial_one p hp).symm
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact ⟨w, hw, hwt, hwtf⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have h := (mem_gapTwoCollisions p m).mp hm
      exact ⟨m, Finset.mem_Ico.mpr ⟨h.1, by omega⟩, by omega, h.2.2⟩
  have h := card_image_add_card_le_of_backward_repeats s r f hr hrep
  have hrCard : r.card = (gapTwoCollisions p).card + 2 := by
    rw [Finset.card_insert_of_notMem hnot', Finset.card_insert_of_notMem htnot,
      gapTwoUpperEndpoints_card]
  rw [hrCard] at h
  simpa only [s, f, Nat.card_Ico, Nat.add_assoc] using h

/-- On primes `3 mod 4`, the midpoint Wilson reflection contributes another
    collision endpoint beyond the gap-two and `p-2` endpoints. -/
theorem factorialSupport_gapTwo_wilson_midpoint_card_bound (p : ℕ)
    (hp : p.Prime) (hp5 : 5 < p) (hmod : p % 4 = 3) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card +
      (gapTwoCollisions p).card + 2 ≤ p - 1 := by
  let m := (p - 1) / 2
  have horder : 1 < m ∧ m < p - 2 ∧ p - 2 < p - 1 ∧ p - 1 < p := by
    dsimp [m]
    omega
  have h1 : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hm : m ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hlast : p - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hmidnot : m ∉ gapTwoUpperEndpoints p :=
    midpoint_notin_gapTwoUpperEndpoints p hp hp5 hmod
  have hlastnot : p - 1 ∉ gapTwoUpperEndpoints p :=
    last_index_notin_gapTwoUpperEndpoints p hp hp5
  have hmid_repeat : m.factorial % p = (1 : ℕ).factorial % p ∨
      (p - 1).factorial % p = m.factorial % p := by
    simpa only [m] using midpoint_factorial_mod_repeats p hp hmod
  rcases hmid_repeat with heq | heq
  · exact factorialSupport_gapTwo_wilson_extra_card_bound p m 1 hp hp5 hm
      (by omega) hmidnot h1 (by omega) heq.symm
  · exact factorialSupport_gapTwo_wilson_extra_card_bound p (p - 1) m hp hp5 hlast
      (by omega) hlastnot hm (by omega) heq.symm

/-- Along the intersection of these congruence classes, at least four
    nonzero residues are absent. -/
theorem factorialSupport_card_le_sub_five_of_congruences (p : ℕ)
    (hp : p.Prime) (hp5 : 5 < p) (hmod4 : p % 4 = 3)
    (hmod5 : p % 5 = 1 ∨ p % 5 = 4) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card ≤ p - 5 := by
  have hcard := (gapTwoCollisions_card_eq_two_iff p hp hp5).mpr hmod5
  have h := factorialSupport_gapTwo_wilson_midpoint_card_bound p hp hp5 hmod4
  rw [hcard] at h
  omega

/-- Dirichlet's theorem gives infinitely many primes with the four-unit
    deficit from the maximum possible number of nonzero residues. -/
theorem infinite_primes_factorialSupport_deficit_four :
    {p : ℕ | p.Prime ∧ 5 < p ∧
      ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card ≤ p - 5}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  have hu : IsUnit (11 : ZMod 20) := by
    have hu' : IsUnit ((11 : ℕ) : ZMod 20) := by
      rw [ZMod.isUnit_iff_coprime]
      norm_num
    exact hu'
  obtain ⟨p, hpN, hp, hclass⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (max N 5)
  have h20 : p % 20 = 11 := by
    have h := (ZMod.natCast_eq_natCast_iff' p 11 20).mp hclass
    simpa using h
  have hp5 : 5 < p := lt_of_le_of_lt (le_max_right N 5) hpN
  have hmod4 : p % 4 = 3 := by omega
  have hmod5 : p % 5 = 1 := by omega
  have hbound := factorialSupport_card_le_sub_five_of_congruences p hp hp5 hmod4 (Or.inl hmod5)
  exact ⟨p, ⟨hp, hp5, hbound⟩, lt_of_le_of_lt (le_max_left N 5) hpN⟩

end Erdos478
