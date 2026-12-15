import Submission.Maynard.StrongPolignac

/-!
# Strong Polignac differences from admissible tuples

The qualitative consecutive-prime tuple theorem and a finite pigeonhole
argument yield a repeatedly occurring consecutive gap among the pairwise
differences of every fixed admissible 1,476-tuple.  In particular, every
1,476 shifts coprime to the primorial through 1,476 form an admissible
tuple, a denser family than the factorial multiples used for syndeticity.
-/

open Filter Finset Set
open scoped Topology

namespace Maynard.PolignacTuples

open Maynard.StrongDHL Maynard.StrongPolignac Maynard.MovingGaps
open GPY.SelbergBridge GPY.SingularSubsets

/-- Every fixed admissible 1,476-tuple has a pairwise difference that is a
strong Polignac number. -/
theorem admissible_tuple_has_polignac_difference (S : Finset ℕ)
    (hcard : S.card = 1476) (hadm : Admissible S) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ IsPolignac (b - a) := by
  classical
  have hfreq : ∃ᶠ m : ℕ in atTop,
      ∃ ab ∈ S ×ˢ S, ab.1 < ab.2 ∧ primeGap m = ab.2 - ab.1 := by
    apply Filter.frequently_atTop.mpr
    intro M
    obtain ⟨n, hn, a, ha, b, hb, hab, hp, hq, hvoid⟩ :=
      dhl_star_1476_2 S hcard hadm (Nat.nth Nat.Prime M)
    let m := Nat.count Nat.Prime (n + a)
    have hnth : Nat.nth Nat.Prime m = n + a := Nat.nth_count hp
    have hMm : M ≤ m := by
      apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).1
      rw [hnth]
      exact hn.trans (Nat.le_add_right n _)
    have hpq : n + a < n + b := by omega
    have hgap := consecutive_gap_at_count hp hq hpq hvoid
    have heq : (n + b) - (n + a) = b - a := by omega
    refine ⟨m, hMm, (a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab, ?_⟩
    simpa only [m, heq] using hgap
  obtain ⟨ab, hab, hfreqab⟩ := (Filter.frequently_exists_finset (S ×ˢ S)).1 hfreq
  have habS := Finset.mem_product.mp hab
  obtain ⟨m₀, hm₀, hmprops⟩ := Filter.frequently_atTop.mp hfreqab 0
  have hlt : ab.1 < ab.2 := hmprops.1
  refine ⟨ab.1, habS.1, ab.2, habS.2, hlt, ?_⟩
  constructor
  · exact Nat.sub_pos_of_lt hlt
  · intro M
    obtain ⟨m, hm, hlt', hgap⟩ := Filter.frequently_atTop.mp hfreqab M
    exact ⟨m, hm, hgap⟩

/-- If every shift is coprime to the primorial through `k`, then a set of
`k` shifts is admissible. -/
theorem primorial_coprime_admissible (k : ℕ) (S : Finset ℕ)
    (hcard : S.card = k) (hcop : ∀ a ∈ S, (primorial k).Coprime a) : Admissible S := by
  classical
  intro p hp
  by_cases hpk : p ≤ k
  · have hpq : p ∣ primorial k := hp.dvd_primorial_iff.mpr hpk
    have hzero : 0 ∉ setResidues p S := by
      intro hz
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hz
      have hpa : p ∣ a := Nat.dvd_of_mod_eq_zero heq
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpq hpa (hcop a ha)
    have hsub : setResidues p S ⊆ (Finset.range p).erase 0 := by
      intro a ha
      apply Finset.mem_erase.mpr
      refine ⟨?_, ?_⟩
      · intro heq
        subst a
        exact hzero ha
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range] at hc
    have hpPos := hp.pos
    omega
  · have hc : (setResidues p S).card ≤ S.card := Finset.card_image_le
    omega

/-- The dense wheel-coprime set has the required 1,476-point strong-gap
finite-difference property. -/
theorem coprime_tuple_has_polignac_difference (S : Finset ℕ) (hcard : S.card = 1476)
    (hcop : ∀ a ∈ S, (primorial 1476).Coprime a) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ IsPolignac (b - a) :=
  admissible_tuple_has_polignac_difference S hcard
    (primorial_coprime_admissible 1476 S hcard hcop)

#print axioms admissible_tuple_has_polignac_difference
#print axioms primorial_coprime_admissible
#print axioms coprime_tuple_has_polignac_difference

end Maynard.PolignacTuples
