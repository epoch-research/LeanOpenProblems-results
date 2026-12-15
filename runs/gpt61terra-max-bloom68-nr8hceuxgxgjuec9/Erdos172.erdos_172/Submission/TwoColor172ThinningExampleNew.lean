import Submission.TwoColor172DisjointNew

/-!
# An explicit finite-sums source that needs thinning

The complement of prime squares is almost multiplicatively closed.  The
strictly increasing positive sequence `2,3,5,240,480,...` has all finite sums
in that set, but the disjoint blocks `{0,1}` and `{2}` both sum to `5`, so
their product `25` is excluded.  The general fast-thinning theorem nevertheless
provides a subsequence with all disjoint products of sums in the set.

This is a verification of an explicit example, not a finite search for the
unrestricted Erdős 172 statement.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace TwoColor172ThinningExampleNew

open TwoColor172New TwoColor172DisjointNew
open scoped BigOperators

/-- Prime squares occupy only five residue classes modulo 30. -/
theorem prime_square_residues (p : ℕ) (hp : p.Prime) :
    p^2 % 30 = 1 ∨ p^2 % 30 = 4 ∨ p^2 % 30 = 9 ∨
    p^2 % 30 = 19 ∨ p^2 % 30 = 25 := by
  by_cases h2 : p = 2
  · subst p; norm_num
  by_cases h3 : p = 3
  · subst p; norm_num
  by_cases h5 : p = 5
  · subst p; norm_num
  have hn2 : ¬ 2 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have hn3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hn5 : ¬ 5 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 5 h with h | h <;> omega
  let r := p % 30
  have hr : r < 30 := Nat.mod_lt _ (by decide)
  have hr2 : r % 2 ≠ 0 := by
    intro h
    apply hn2
    apply Nat.dvd_of_mod_eq_zero
    simpa [r, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30)] using h
  have hr3 : r % 3 ≠ 0 := by
    intro h
    apply hn3
    apply Nat.dvd_of_mod_eq_zero
    simpa [r, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 30)] using h
  have hr5 : r % 5 ≠ 0 := by
    intro h
    apply hn5
    apply Nat.dvd_of_mod_eq_zero
    simpa [r, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)] using h
  have heq : p^2 % 30 = r^2 % 30 := by
    simp [r, Nat.pow_mod]
  rw [heq]
  interval_cases r <;> norm_num at *

/-- The positive sequence `2,3,5,240,480,...`. -/
def primeSquareSource (n : ℕ) : ℕ :=
  if n = 0 then 2 else if n = 1 then 3 else if n = 2 then 5 else 30 * 2^n

private theorem source_tail_dvd (n : ℕ) (hn : 3 ≤ n) : 30 ∣ primeSquareSource n := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [primeSquareSource, h0, h1, h2]

private theorem source_head_sums (F : Finset ℕ) (hF : F ⊆ Finset.range 3) :
    (∑ i ∈ F, primeSquareSource i) ∈ ({0,2,3,5,7,8,10} : Finset ℕ) := by
  have h : ∀ G ∈ (Finset.range 3).powerset,
      (∑ i ∈ G, primeSquareSource i) ∈ ({0,2,3,5,7,8,10} : Finset ℕ) := by decide
  exact h F (Finset.mem_powerset.mpr hF)

/-- Every finite source sum has one of seven indicated residues mod 30. -/
theorem source_sum_residue (F : Finset ℕ) :
    (∑ i ∈ F, primeSquareSource i) % 30 ∈ ({0,2,3,5,7,8,10} : Finset ℕ) := by
  let G := F.filter (· < 3)
  let H := F.filter (fun i => ¬ i < 3)
  have hGsub : G ⊆ Finset.range 3 := by
    intro i hi
    have hi3 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr hi3
  have hGmem := source_head_sums G hGsub
  have hGlt : (∑ i ∈ G, primeSquareSource i) < 30 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hGmem
    omega
  have hHdiv : 30 ∣ ∑ i ∈ H, primeSquareSource i := by
    apply Finset.dvd_sum
    intro i hi
    have hi3 := (Finset.mem_filter.mp hi).2
    exact source_tail_dvd i (by omega)
  have hdecomp : (∑ i ∈ G, primeSquareSource i) + (∑ i ∈ H, primeSquareSource i) =
      ∑ i ∈ F, primeSquareSource i :=
    Finset.sum_filter_add_sum_filter_not F (· < 3) primeSquareSource
  rw [← hdecomp]
  have hmod : ((∑ i ∈ G, primeSquareSource i) + ∑ i ∈ H, primeSquareSource i) % 30 =
      ∑ i ∈ G, primeSquareSource i := by
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hHdiv, Nat.mod_eq_of_lt hGlt]
  rw [hmod]
  exact hGmem

/-- All nonempty finite sums of the source lie in the prime-square complement;
the statement is also true for the empty sum because 0 is in the complement. -/
theorem source_finite_sums (F : Finset ℕ) :
    (∑ i ∈ F, primeSquareSource i) ∈ PrimeSquareComplement := by
  simp only [PrimeSquareComplement, Set.mem_sdiff, Set.mem_univ, true_and,
    PrimePowerExceptions, Set.mem_ofPred_eq]
  intro h
  obtain ⟨p, hp, heq⟩ := h
  have hmem := source_sum_residue F
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hres := prime_square_residues p hp
  have hmod := congrArg (fun n : ℕ => n % 30) heq
  omega

theorem source_positive (i : ℕ) : 0 < primeSquareSource i := by
  simp [primeSquareSource]
  split_ifs <;> positivity

theorem source_strictMono : StrictMono primeSquareSource := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h0 : i = 0
  · subst i; norm_num [primeSquareSource]
  by_cases h1 : i = 1
  · subst i; norm_num [primeSquareSource]
  by_cases h2 : i = 2
  · subst i; norm_num [primeSquareSource]
  have h3 : 3 ≤ i := by omega
  have hn0 : i+1 ≠ 0 := by omega
  have hn1 : i+1 ≠ 1 := by omega
  have hn2 : i+1 ≠ 2 := by omega
  simp only [primeSquareSource, h0, h1, h2, hn0, hn1, hn2, if_false]
  have hpow : 0 < 2^i := by positivity
  rw [pow_succ]
  nlinarith

/-- The disjoint blocks `{0,1}` and `{2}` have equal numerical sums 5,
although their generators are distinct.  Their product is excluded. -/
theorem source_pattern_defect :
    DisjointBlocks ({{0,1},{2}} : Finset (Finset ℕ)) ∧
    DisjointValue primeSquareSource ({{0,1},{2}} : Finset (Finset ℕ)) = 25 ∧
    25 ∉ PrimeSquareComplement := by
  constructor
  · simp [DisjointBlocks, Finset.disjoint_left]
  constructor
  · have hnot : ({0,1} : Finset ℕ) ∉ ({{2}} : Finset (Finset ℕ)) := by decide
    change (∏ F ∈ insert ({0,1} : Finset ℕ) ({{2}} : Finset (Finset ℕ)),
      ∑ i ∈ F, primeSquareSource i) = 25
    rw [Finset.prod_insert hnot, Finset.prod_singleton]
    rw [Finset.sum_insert (by decide : 0 ∉ ({1} : Finset ℕ))]
    norm_num [primeSquareSource]
  · simp only [PrimeSquareComplement, Set.mem_sdiff, Set.mem_univ, true_and,
      PrimePowerExceptions, Set.mem_ofPred_eq]
    exact not_not_intro ⟨5, Nat.prime_five, by norm_num⟩

/-- This is genuinely an infinite FS reservoir, but not yet a disjoint-block
reservoir.  The failure does not contradict the thinning theorem. -/
theorem source_FS_but_not_disjoint :
    (∀ F : Finset ℕ, F.Nonempty → (∑ i ∈ F, primeSquareSource i) ∈ PrimeSquareComplement) ∧
      ∃ H : Finset (Finset ℕ), DisjointBlocks H ∧
        DisjointValue primeSquareSource H ∉ PrimeSquareComplement := by
  refine ⟨fun F _ => source_finite_sums F, ⟨{{0,1},{2}}, source_pattern_defect.1, ?_⟩⟩
  rw [source_pattern_defect.2.1]
  exact source_pattern_defect.2.2

/-- Every multiple of 30 avoids prime squares: 2 and 3 cannot both divide a
prime. -/
theorem multiples_30_in_complement (n : ℕ) (hn : 30 ∣ n) : n ∈ PrimeSquareComplement := by
  simp only [PrimeSquareComplement, Set.mem_sdiff, Set.mem_univ, true_and,
    PrimePowerExceptions, Set.mem_ofPred_eq]
  intro h
  obtain ⟨p, hp, heq⟩ := h
  have h2 : 2 ∣ p^2 := by
    rw [← heq]
    exact dvd_trans (by decide : 2 ∣ 30) hn
  have h3 : 3 ∣ p^2 := by
    rw [← heq]
    exact dvd_trans (by decide : 3 ∣ 30) hn
  have hp2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2
  have hp3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h3
  have heq2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hp2
  have heq3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hp3
  omega

/-- An explicit thinning: the tail beginning at index 3 already has every
disjoint product of block sums in the complement. -/
theorem source_explicit_tail_disjoint (H : Finset (Finset ℕ)) (hH : DisjointBlocks H) :
    DisjointValue (fun i => primeSquareSource (i+3)) H ∈ PrimeSquareComplement := by
  obtain ⟨F, hF⟩ := hH.1
  have hsum : 30 ∣ ∑ i ∈ F, primeSquareSource (i+3) := by
    apply Finset.dvd_sum
    intro i _
    exact source_tail_dvd (i+3) (by omega)
  have hfactor : (∑ i ∈ F, primeSquareSource (i+3)) ∣
      DisjointValue (fun i => primeSquareSource (i+3)) H :=
    Finset.dvd_prod_of_mem (fun G : Finset ℕ => ∑ i ∈ G, primeSquareSource (i+3)) hF
  exact multiples_30_in_complement _ (dvd_trans hsum hfactor)

/-- The general theorem thins this same explicit source, above any bound, to
an infinite arbitrary-disjoint-block witness. -/
theorem source_thinned (B : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, B < primeSquareSource (φ i)) ∧
      ∀ H : Finset (Finset ℕ), DisjointBlocks H →
        DisjointValue (fun i => primeSquareSource (φ i)) H ∈ PrimeSquareComplement :=
  almost_closed_disjoint_subsequence_map PrimeSquareComplement primeSquareComplement_almost
    primeSquareSource source_strictMono source_positive (fun F _ => source_finite_sums F) B

#print axioms prime_square_residues
#print axioms source_sum_residue
#print axioms source_finite_sums
#print axioms source_positive
#print axioms source_strictMono
#print axioms source_pattern_defect
#print axioms source_FS_but_not_disjoint
#print axioms multiples_30_in_complement
#print axioms source_explicit_tail_disjoint
#print axioms source_thinned

end TwoColor172ThinningExampleNew
