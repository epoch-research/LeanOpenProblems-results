import Submission.FamilyRank
import Submission.FamilyFrame
import Submission.JetFamilyTransfer

/-! # Ordinary family cuts for a finite set of generators -/

namespace Erdos1083.KummerOrdinary

open FamilyInterpolation

/-- The shifted Hilbert lower bound for any selected family, including the empty one. -/
theorem family_lower {K σ : Type*} [Fintype σ] [Field K] [CharZero K]
    (L : ℕ) (E : Finset (MvPolynomial σ K)) (_hL : 0 < L)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L) (k n : ℕ) (U : Finset (Ideal (MvPolynomial σ K)))
    (hU : ∀ q ∈ U, q ∈ (Ideal.span (E : Set _)).minimalPrimes ∧ Affine.dim K q = k) :
    (∑ q ∈ U, Affine.degree q) * (n + k).choose k ≤
      BezoutCut.hilb (⨅ q : U, q.val) (Fintype.card σ * L + n) := by
  exact hilb_family_lower_of_fin hilb_family_lower_fin (Subtype.val : E → MvPolynomial σ K)
    (fun f ↦ hE f.val f.property) U (by simpa using hU) n

/-- A bounded equation vanishes on the entire selected union and its frame derivative
escapes at least one member. Nonstability is tested on every selected branch. -/
theorem family_jet {k₀ K σ : Type*} [Field k₀] [Field K] [CharZero k₀] [CharZero K]
    [Algebra k₀ K] [Fintype σ] (d : Derivation k₀ K K) (v : σ → MvPolynomial σ K)
    (L : ℕ) (E : Finset (MvPolynomial σ K)) (_hL : 0 < L)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L) (k t : ℕ) (U : Finset (Ideal (MvPolynomial σ K)))
    (hne : U.Nonempty)
    (hU : ∀ q ∈ U, q ∈ (Ideal.span (E : Set _)).minimalPrimes ∧ Affine.dim K q = k)
    (hn : ∀ q ∈ U, ∃ g ∈ q, FrameDerivation.lift d v g ∉ q)
    (ht : 5 * k * (2 * (Fintype.card σ * L) + 1 + k) ≤ t) :
    ∃ F : MvPolynomial σ K, F.totalDegree ≤ 2 * (Fintype.card σ * L) + 1 + t ∧
      (∀ q ∈ U, F ∈ q) ∧ ∃ q ∈ U, FrameDerivation.lift d v F ∉ q := by
  refine jet_family_lower_of_fin (r := k) d ?_ v (Subtype.val : E → MvPolynomial σ K)
    (fun f ↦ hE f.val f.property) U hne (by simpa using hU) hn
  intro w G hG S hS hs hnS
  have : Nonempty S := Finset.nonempty_coe_sort.mpr hS
  obtain ⟨F, hdeg, hall, j, hj⟩ := exists_low_degree_nonstable_on_union
    (fun j : S ↦ j.val) Subtype.val_injective (fun j ↦ (hs j.val j.property).2)
    G L hG (fun j ↦ (hs j.val j.property).1) t
    (by simpa only [Fintype.card_fin, Nat.mul_assoc] using ht)
    (fun _ ↦ d) (fun _ ↦ w) (fun j ↦ hnS j.val j.property)
  exact ⟨F, by simpa only [Fintype.card_fin, Nat.mul_assoc] using hdeg,
    fun q hq ↦ hall ⟨q, hq⟩, j.val, j.property, hj⟩

end Erdos1083.KummerOrdinary
