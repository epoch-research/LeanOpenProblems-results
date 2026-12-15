import Submission.SpectralCutoff

/-!
# Effective search for a spectral gap

At cutoff `j` we enumerate all bounded even/odd pairs with the required support
bounds.  Their smallest rational distance, minus the explicit truncation error,
is a certified lower bound on every admissible pair.  The uniform gap proved
by compactness guarantees that this computable search terminates.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter

/-- The finite list of actual even/odd pairs at a cutoff. -/
def cutoffCandidatePairs (K L j : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (cutoffSearchBound j + 1)).product
    (Finset.range (cutoffSearchBound j + 1))).filter (fun x =>
      0 < x.1 ∧ Even x.1 ∧ Odd x.2 ∧
      (nonFermatSupport x.1).card ≤ K ∧ (nonFermatSupport x.2).card ≤ L)

lemma mem_cutoffCandidatePairs {K L j e o : ℕ} :
    (e,o) ∈ cutoffCandidatePairs K L j ↔
      e ≤ cutoffSearchBound j ∧ o ≤ cutoffSearchBound j ∧
      0 < e ∧ Even e ∧ Odd o ∧
      (nonFermatSupport e).card ≤ K ∧ (nonFermatSupport o).card ≤ L := by
  simp [cutoffCandidatePairs, Nat.lt_succ_iff, and_assoc]

/-- Inserting `1` supplies a harmless default even if the candidate set is
empty and avoids any noncomputable minimum operation. -/
def cutoffCandidateDistances (K L j : ℕ) : Finset ℚ :=
  insert 1 ((cutoffCandidatePairs K L j).image
    (fun x => |normalizedTotient x.1 - normalizedTotient x.2|))

def cutoffCandidateGap (K L j : ℕ) : ℚ :=
  (cutoffCandidateDistances K L j).min' ⟨1, Finset.mem_insert_self _ _⟩

/-- The computable candidate gap after subtracting the uniform tail error. -/
def cutoffCertifiedGap (K L j : ℕ) : ℚ :=
  cutoffCandidateGap K L j - ((K+L+2 : ℕ) : ℚ) / (fermatPower j : ℚ)

/-- Every explicitly enumerated pair has distance at least the candidate gap. -/
theorem cutoffCandidateGap_le {K L j e o : ℕ}
    (hebound : e ≤ cutoffSearchBound j) (hobound : o ≤ cutoffSearchBound j)
    (hepos : 0 < e) (he : Even e) (ho : Odd o)
    (hecard : (nonFermatSupport e).card ≤ K)
    (hoccard : (nonFermatSupport o).card ≤ L) :
    cutoffCandidateGap K L j ≤ |normalizedTotient e - normalizedTotient o| := by
  apply Finset.min'_le
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  exact ⟨(e,o), mem_cutoffCandidatePairs.mpr
    ⟨hebound, hobound, hepos, he, ho, hecard, hoccard⟩, rfl⟩

/-- A uniform real lower bound for actual pairs also bounds every finite
candidate minimum, up to the harmless default `1`. -/
theorem cutoffCandidateGap_lower_of_uniform (K L j : ℕ) {δ : ℝ}
    (hgap : ∀ e o : ℕ, 0 < e → Even e → Odd o →
      (nonFermatSupport e).card ≤ K → (nonFermatSupport o).card ≤ L →
      δ ≤ |(normalizedTotient e : ℝ) - (normalizedTotient o : ℝ)|) :
    min δ 1 ≤ (cutoffCandidateGap K L j : ℝ) := by
  have hm : cutoffCandidateGap K L j ∈ cutoffCandidateDistances K L j := by
    exact Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hm with heq | hm
  · rw [heq]
    simpa using min_le_right δ (1 : ℝ)
  · rcases Finset.mem_image.mp hm with ⟨⟨e,o⟩, hpair, heq⟩
    obtain ⟨_, _, hepos, he, ho, hecard, hocard⟩ := mem_cutoffCandidatePairs.mp hpair
    have hh := hgap e o hepos he ho hecard hocard
    have heqR : (cutoffCandidateGap K L j : ℝ) =
        |(normalizedTotient e : ℝ) - (normalizedTotient o : ℝ)| := by
      rw [← heq, Rat.cast_abs, Rat.cast_sub]
    rw [heqR]
    exact (min_le_left δ 1).trans hh

/-- Each computed certificate is a valid lower bound, whether or not it is
positive. -/
theorem cutoffCertifiedGap_le (K L j : ℕ) {e o : ℕ}
    (hepos : 0 < e) (he : Even e) (ho : Odd o)
    (hecard : (nonFermatSupport e).card ≤ K)
    (hoccard : (nonFermatSupport o).card ≤ L) :
    cutoffCertifiedGap K L j ≤ |normalizedTotient e - normalizedTotient o| := by
  let E := cutoffRadical e j
  let O := cutoffRadical o j
  have hEpos : 0 < E := cutoffRadical_pos e j
  have hEeven : Even E := (cutoffRadical_even_iff hepos).mpr he
  have hOodd : Odd O := (cutoffRadical_odd_iff ho.pos).mpr ho
  have hEcard : (nonFermatSupport E).card ≤ K :=
    (cutoffRadical_nonFermat_card_le e j).trans hecard
  have hOcard : (nonFermatSupport O).card ≤ L :=
    (cutoffRadical_nonFermat_card_le o j).trans hoccard
  have hcand := cutoffCandidateGap_le (K := K) (L := L) (j := j)
    (cutoffRadical_le_searchBound e j) (cutoffRadical_le_searchBound o j)
    hEpos hEeven hOodd hEcard hOcard
  have hcandR : (cutoffCandidateGap K L j : ℝ) ≤
      |(normalizedTotient E : ℝ) - (normalizedTotient O : ℝ)| := by
    have hh := Rat.cast_le (K := ℝ) |>.mpr hcand
    simpa only [Rat.cast_abs, Rat.cast_sub] using hh
  have hEerr := cutoffRadical_normalized_error hepos hecard j
  have hOerr := cutoffRadical_normalized_error ho.pos hoccard j
  have htri1 := abs_sub_le (normalizedTotient E : ℝ)
    (normalizedTotient e : ℝ) (normalizedTotient O : ℝ)
  have htri2 := abs_sub_le (normalizedTotient e : ℝ)
    (normalizedTotient o : ℝ) (normalizedTotient O : ℝ)
  have hdist : (cutoffCandidateGap K L j : ℝ) ≤
      ((K:ℝ)+1) / (fermatPower j : ℝ) +
      |(normalizedTotient e : ℝ) - (normalizedTotient o : ℝ)| +
      ((L:ℝ)+1) / (fermatPower j : ℝ) := by
    rw [abs_sub_comm (normalizedTotient o : ℝ) (normalizedTotient O : ℝ)] at htri2
    linarith
  apply Rat.cast_le (K := ℝ) |>.mp
  simp only [cutoffCertifiedGap, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_abs] 
  push_cast
  have hr : ((K:ℝ)+1) / (fermatPower j : ℝ) +
      ((L:ℝ)+1) / (fermatPower j : ℝ) =
      ((K:ℝ)+(L:ℝ)+2) / (fermatPower j : ℝ) := by ring
  linarith

/-- The computable certificates eventually become positive: this is where the
nonconstructive compactness theorem is used to prove termination. -/
theorem exists_positive_cutoffCertifiedGap (K L : ℕ) :
    ∃ j : ℕ, 0 < cutoffCertifiedGap K L j := by
  obtain ⟨δ, hδ, hgap⟩ := nonFermat_uniform_gap_real K L
  have hα : 0 < min δ 1 := lt_min hδ (by norm_num)
  have hconst : Tendsto (fun _ : ℕ => ((K+L+2 : ℕ) : ℝ)) atTop
      (𝓝 ((K+L+2 : ℕ) : ℝ)) := tendsto_const_nhds
  have herr : Tendsto (fun j : ℕ => ((K+L+2 : ℕ) : ℝ) / (fermatPower j : ℝ))
      atTop (𝓝 0) := by
    have hh := hconst.mul fermatPower_inv_tendsto_zero
    simpa [div_eq_mul_inv] using hh
  obtain ⟨j, hj⟩ := (herr.eventually (eventually_lt_nhds hα)).exists
  have hcand := cutoffCandidateGap_lower_of_uniform K L j hgap
  have hposR : (0:ℝ) < (cutoffCertifiedGap K L j : ℝ) := by
    simp only [cutoffCertifiedGap, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
    linarith
  exact ⟨j, (Rat.cast_pos (K := ℝ)).mp hposR⟩

/-- Executable least successful cutoff for the finite rational search. -/
def effectiveCutoff (K L : ℕ) : ℕ := Nat.find (exists_positive_cutoffCertifiedGap K L)

/-- Executable rational gap returned by the search. -/
def effectiveGap (K L : ℕ) : ℚ := cutoffCertifiedGap K L (effectiveCutoff K L)

theorem effectiveGap_pos (K L : ℕ) : 0 < effectiveGap K L := by
  exact Nat.find_spec (exists_positive_cutoffCertifiedGap K L)

/-- The returned positive rational is a uniform gap for all admissible pairs. -/
theorem effectiveGap_le (K L : ℕ) {e o : ℕ}
    (hepos : 0 < e) (he : Even e) (ho : Odd o)
    (hecard : (nonFermatSupport e).card ≤ K)
    (hoccard : (nonFermatSupport o).card ≤ L) :
    effectiveGap K L ≤ |normalizedTotient e - normalizedTotient o| :=
  cutoffCertifiedGap_le K L (effectiveCutoff K L) hepos he ho hecard hoccard

/-- A positive rational is at least the reciprocal of its denominator. -/
theorem one_div_den_le_rat {q : ℚ} (hq : 0 < q) : (1:ℚ) / q.den ≤ q := by
  have hnum : (1:ℤ) ≤ q.num := by
    have hh := Rat.num_pos.mpr hq
    omega
  have hnumQ : (1:ℚ) ≤ (q.num : ℚ) := by exact_mod_cast hnum
  calc
    (1:ℚ) / q.den ≤ (q.num : ℚ) / q.den :=
      div_le_div_of_nonneg_right hnumQ (Nat.cast_nonneg _)
    _ = q := Rat.num_div_den q

/-- A computable bound for collision indices when each side has at most `B`
non-Fermat prime divisors. -/
def effectiveCollisionBound (B : ℕ) : ℕ := (effectiveGap B B).den + 1

/-- The returned bound works for separately bounded supports of the two
neighbors, in either parity orientation. -/
theorem collision_lt_effectiveBound {B n : ℕ}
    (hφ : Nat.totient n = Nat.totient (n+1))
    (hleft : (nonFermatSupport n).card ≤ B)
    (hright : (nonFermatSupport (n+1)).card ≤ B) :
    n < effectiveCollisionBound B := by
  have hn : 0 < n := by
    by_contra! hz
    have heq : n = 0 := by omega
    subst n
    norm_num at hφ
  have hgap : effectiveGap B B ≤ |normalizedTotient n - normalizedTotient (n+1)| := by
    rcases Nat.even_or_odd n with he | ho
    · exact effectiveGap_le B B hn he he.add_one hleft hright
    · have h := effectiveGap_le B B (show 0 < n+1 by omega) ho.add_one ho hright hleft
      simpa only [abs_sub_comm] using h
  have hgapR : (effectiveGap B B : ℝ) ≤
      |(normalizedTotient n : ℝ) - (normalizedTotient (n+1) : ℝ)| := by
    have h := Rat.cast_le (K := ℝ) |>.mpr hgap
    simpa only [Rat.cast_abs, Rat.cast_sub] using h
  have hdenQ := one_div_den_le_rat (effectiveGap_pos B B)
  have hdenR : (1:ℝ) / ((effectiveGap B B).den : ℝ) ≤ (effectiveGap B B : ℝ) := by
    have hh := Rat.cast_le (K := ℝ) |>.mpr hdenQ
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hh
  have hupper := collision_normalized_gap_le hn hφ
  by_contra! hlarge
  have hlt : (effectiveGap B B).den < n+1 := by
    dsimp [effectiveCollisionBound] at hlarge
    omega
  have hdenpos : (0:ℝ) < ((effectiveGap B B).den : ℝ) := by
    exact_mod_cast (effectiveGap B B).den_pos
  have hltR : ((effectiveGap B B).den : ℝ) < ((n+1 : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have hrecip := one_div_lt_one_div_of_lt hdenpos hltR
  linarith

/-- The computably enumerable complete list of collisions with total
non-Fermat support at most `B`. -/
def effectiveNonFermatCollisions (B : ℕ) : Finset ℕ :=
  (Finset.range (effectiveCollisionBound B)).filter (fun n =>
    Nat.totient n = Nat.totient (n+1) ∧ (nonFermatSupport (n*(n+1))).card ≤ B)

/-- Membership in the computed list is exactly the desired collision
property; in particular, no solutions lie beyond the computed bound. -/
theorem mem_effectiveNonFermatCollisions (B n : ℕ) :
    n ∈ effectiveNonFermatCollisions B ↔
      Nat.totient n = Nat.totient (n+1) ∧ (nonFermatSupport (n*(n+1))).card ≤ B := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hn : 0 < n := by
      by_contra! hz
      have heq : n = 0 := by omega
      subst n
      norm_num at h
    have hprod : n*(n+1) ≠ 0 := (Nat.mul_pos hn (by omega)).ne'
    have hleft : (nonFermatSupport n).card ≤ B :=
      (Finset.card_le_card (nonFermatSupport_subset_of_dvd hprod (dvd_mul_right n (n+1)))).trans h.2
    have hright : (nonFermatSupport (n+1)).card ≤ B :=
      (Finset.card_le_card (nonFermatSupport_subset_of_dvd hprod (dvd_mul_left (n+1) n))).trans h.2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (collision_lt_effectiveBound h.1 hleft hright), h⟩

/-- The computably enumerable complete list of collisions with bounded
odd-part prime multiplicity in their common totient. -/
def effectiveOddOmegaCollisions (M : ℕ) : Finset ℕ :=
  (Finset.range (effectiveCollisionBound M)).filter (fun n =>
    Nat.totient n = Nat.totient (n+1) ∧ oddOmega (Nat.totient n) ≤ M)

theorem mem_effectiveOddOmegaCollisions (M n : ℕ) :
    n ∈ effectiveOddOmegaCollisions M ↔
      Nat.totient n = Nat.totient (n+1) ∧ oddOmega (Nat.totient n) ≤ M := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hn : 0 < n := by
      by_contra! hz
      have heq : n = 0 := by omega
      subst n
      norm_num at h
    have hleft := (nonFermat_count_le_oddOmega_totient hn).trans h.2
    have hright := nonFermat_count_le_oddOmega_totient (show 0 < n+1 by omega)
    rw [← h.1] at hright
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (collision_lt_effectiveBound h.1 hleft (hright.trans h.2)), h⟩



end Erdos1003.Spectral
