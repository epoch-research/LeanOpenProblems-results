import Submission.Maynard.DifferenceSyndetic

/-!
# Natural-number density from a finite-difference property

A maximal avoiding set has at most `k-1` elements.  Its translates cover
all sufficiently large natural numbers, giving an explicit lower-density
inequality for every global `k`-position difference set.  This is a finite
counting theorem independent of primes.
-/

open Filter Finset Set
open scoped Topology

namespace Maynard.NaturalDifferenceDensity

open Maynard.DifferenceSyndetic

/-- The number of members of a natural set in the initial interval. -/
noncomputable def countUpTo (S : Set ℕ) (M : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 0 M).filter (fun d => d ∈ S)).card

/-- A global `k`-position difference property forces lower density at
least `1/(k-1)`, with a finite initial offset. -/
theorem nat_density_of_finite_pair_property {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hglobal : ∀ T : Finset ℕ, T.card = k →
      ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y - x ∈ S) :
    ∃ B : ℕ, ∀ M : ℕ, M - B ≤ (k - 1) * countUpTo S M := by
  classical
  let r : ℕ → ℕ → Prop := fun x y => y - x ∈ S
  have hprop : FinitePairProperty r k := hglobal
  obtain ⟨T, hne, havoid, hmax⟩ := exists_maximal_avoiding r hk hprop
  have hcard : T.card < k := by
    by_contra hn
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by omega)
    obtain ⟨x, hx, y, hy, hxy, hmem⟩ := hglobal U hUcard
    exact havoid x (hUT hx) y (hUT hy) hxy hmem
  let B := T.max' hne
  refine ⟨B, ?_⟩
  intro M
  let D := (Finset.Icc 0 M).filter (fun d => d ∈ S)
  let U := (D ×ˢ T).image (fun z : ℕ × ℕ => z.1 + z.2)
  have hsub : Finset.Ioc B M ⊆ U := by
    intro x hx
    have hx' := Finset.mem_Ioc.mp hx
    have hright : ∀ t ∈ T, t < x := by
      intro t ht
      have htmax : t ≤ B := Finset.le_max' T t ht
      omega
    obtain ⟨t, ht, hrel⟩ := neighbor_of_maximal r T havoid hmax x hright
    have hdx : x - t ≤ M := by omega
    have hdD : x - t ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hdx⟩, hrel⟩
    apply Finset.mem_image.mpr
    refine ⟨(x - t, t), Finset.mem_product.mpr ⟨hdD, ht⟩, ?_⟩
    dsimp
    have htx := hright t ht
    omega
  have hle := Finset.card_le_card hsub
  have himage : U.card ≤ D.card * T.card := by
    dsimp [U]
    exact Finset.card_image_le.trans_eq (Finset.card_product D T)
  have hTcard : T.card ≤ k - 1 := by omega
  have hprod : D.card * T.card ≤ D.card * (k - 1) := Nat.mul_le_mul_left D.card hTcard
  have hcount : D.card = countUpTo S M := rfl
  rw [Nat.card_Ioc] at hle
  calc
    M - B ≤ U.card := hle
    _ ≤ D.card * T.card := himage
    _ ≤ D.card * (k - 1) := hprod
    _ = (k - 1) * countUpTo S M := by rw [hcount, Nat.mul_comm]

#print axioms nat_density_of_finite_pair_property

end Maynard.NaturalDifferenceDensity
