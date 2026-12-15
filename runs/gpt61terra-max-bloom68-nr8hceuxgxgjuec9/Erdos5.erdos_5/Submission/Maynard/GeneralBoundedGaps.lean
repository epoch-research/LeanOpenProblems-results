import Submission.Maynard.PrimeTupleBound

/-!
# A generic fixed-tuple and bounded-gap detector

The multidimensional moment theorem works for any dimension and any fixed
bounded continuous simplex profile with the requisite strict score.  This
module records the corresponding fixed-tuple DHL theorem and the elementary
prime-pair-to-consecutive-gap consequence without hard-coding a dimension.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.GeneralBoundedGaps

open Maynard.DetectorLimit Maynard.BoundedGaps Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.GrowingWheel GPY.SelbergBridge

/-- Every fixed injective admissible tuple has two prime entries whenever
its dimension has a strict Maynard score witness. -/
theorem dhl_count_of_score {m : ℕ} (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i)
    (h : Fin (m + 1) → ℕ) (hinj : Function.Injective h)
    (hadm : Admissible (Finset.univ.image h)) :
    ∀ N : ℕ, ∃ n ≥ N,
      1 < (Finset.univ.filter (fun i : Fin (m + 1) => (n + h i).Prime)).card := by
  let H := (Finset.univ : Finset (Fin (m + 1))).sup h
  have hbound : ∀ i, h i ≤ H := fun i => Finset.le_sup (Finset.mem_univ i)
  let v : ℕ → ℕ := tupleResidue h hadm
  have hred : ∀ᶠ X : ℕ in atTop, ∀ i, Nat.Coprime (v X + h i) (wheel X) :=
    Filter.Eventually.of_forall (tupleResidue_reduced h hadm)
  have hscore' : ((1 : ℕ) : ℝ) * unitMass (m + 1) F <
      ((1 / 4 : ℝ) - δ) * ∑ i : Fin (m + 1), unitSliceJ m F i := by
    simpa using hscore
  have hevent := eventually_more_than_r_primes_of_score m H 1 δ hδ0 hδ
    h hinj hbound v hred F hF hsupp hscore'
  intro N
  obtain ⟨X, ⟨⟨n, hn, hres, hw, hcard⟩, hX⟩⟩ :=
    (hevent.and (eventually_ge_atTop N)).exists
  exact ⟨n, hX.trans (Finset.mem_Ioc.mp hn).1.le, hcard⟩

/-- The set form of the generic fixed-tuple detector. -/
theorem dhl_of_score {m : ℕ} (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i)
    (S : Finset ℕ) (hcard : S.card = m + 1) (hadm : Admissible S) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ (n + a).Prime ∧ (n + b).Prime := by
  let e : Fin (m + 1) ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let h : Fin (m + 1) → ℕ := fun i => (e i).1
  have hinj : Function.Injective h := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have himage : Finset.univ.image h = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).2
    · intro hx
      refine Finset.mem_image.mpr ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      simp [h]
  have hadm' : Admissible (Finset.univ.image h) := by rw [himage]; exact hadm
  intro N
  obtain ⟨n, hn, hcount⟩ := dhl_count_of_score δ hδ0 hδ F hF hsupp hscore h hinj hadm' N
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcount
  exact ⟨n, hn, h i, (e i).2, h j, (e j).2, fun heq => hij (hinj heq),
    (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

/-- Any cofinal two-prime tuple theorem on a set contained in `[lo,hi]`
produces cofinally many consecutive prime gaps at most `hi-lo`. -/
theorem cofinal_gap_le_of_tuple {S : Finset ℕ} {lo hi : ℕ}
    (hbound : ∀ a ∈ S, lo ≤ a ∧ a ≤ hi)
    (htuple : ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ (n + a).Prime ∧ (n + b).Prime) :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ hi - lo := by
  intro N
  obtain ⟨n, hn, a, ha, b, hb, hne, hpa, hpb⟩ := htuple (Nat.nth Nat.Prime N)
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨m, hpm, hgap⟩ := GPY.Detector.consecutive_gap_le_of_prime_pair hpa hpb
      (show n + a < n + b by omega)
    have hNm : N ≤ m := by
      apply (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1
      rw [hpm]
      omega
    exact ⟨m, hNm, hgap.trans (by have := hbound a ha; have := hbound b hb; omega)⟩
  · obtain ⟨m, hpm, hgap⟩ := GPY.Detector.consecutive_gap_le_of_prime_pair hpb hpa
      (show n + b < n + a by omega)
    have hNm : N ≤ m := by
      apply (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1
      rw [hpm]
      omega
    exact ⟨m, hNm, hgap.trans (by have := hbound a ha; have := hbound b hb; omega)⟩

#print axioms dhl_count_of_score
#print axioms dhl_of_score

/-- If there are at least `k` primes in `(k,Y]`, a `k`-element subset of
those primes is an admissible tuple of shifts in `[k+1,Y]`. -/
theorem exists_admissible_prime_interval (k Y : ℕ) (hkY : k ≤ Y)
    (hcount : Nat.primeCounting k + k ≤ Nat.primeCounting Y) :
    ∃ S : Finset ℕ, S.card = k ∧ Admissible S ∧
      ∀ a ∈ S, k + 1 ≤ a ∧ a ≤ Y := by
  classical
  let P := Nat.primesLE Y \ Nat.primesLE k
  have hsub : Nat.primesLE k ⊆ Nat.primesLE Y := Nat.primesLE_mono hkY
  have hc : P.card = Nat.primeCounting Y - Nat.primeCounting k := by
    dsimp [P]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hcard : k ≤ P.card := by rw [hc]; omega
  obtain ⟨S, hSP, hS⟩ := Finset.exists_subset_card_eq hcard
  have hprime (a : ℕ) (ha : a ∈ S) : a.Prime ∧ k < a ∧ a ≤ Y := by
    have hp := Finset.mem_sdiff.mp (hSP ha)
    have hY := Nat.mem_primesLE.mp hp.1
    have hk : ¬ (a ≤ k ∧ a.Prime) := fun h => hp.2 (Nat.mem_primesLE.mpr h)
    exact ⟨hY.2, by by_contra hn; exact hk ⟨by omega, hY.2⟩, hY.1⟩
  have hadm : Admissible S := by
    apply Maynard.PrimeTupleBound.large_primes_admissible S
    intro a ha
    have h := hprime a ha
    exact ⟨h.1, by rw [hS]; exact h.2.1⟩
  refine ⟨S, hS, hadm, ?_⟩
  intro a ha
  have h := hprime a ha
  exact ⟨by omega, h.2.2⟩

#print axioms cofinal_gap_le_of_tuple
#print axioms exists_admissible_prime_interval

end Maynard.GeneralBoundedGaps
