import Submission.Maynard.CantelliBoundedGaps
import Submission.Maynard.DifferenceSyndetic

/-!
# Weak Polignac numbers have bounded holes

A weak Polignac number is a positive difference occurring for arbitrarily
large pairs of primes; the primes are not required to be consecutive.
DHL(1476,2), the factorial admissibility criterion, finite pigeonhole, and
the maximal-avoiding-set argument show that weak Polignac numbers are
syndetic.  This is not Pintz's stronger syndeticity theorem for *consecutive*
prime gaps, and does not identify any particular even number.
-/

open Filter Finset Set
open scoped Topology

namespace Maynard.WeakPolignac

open Maynard.Admissible Maynard.CantelliBoundedGaps Maynard.DifferenceSyndetic

/-- A positive integer realized as a difference of arbitrarily large
prime pairs, with no consecutiveness requirement. -/
def IsWeakPolignac (d : ℕ) : Prop :=
  0 < d ∧ ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ (p + d).Prime

/-- Every weak Polignac number is even. -/
theorem weakPolignac_even {d : ℕ} (hd : IsWeakPolignac d) : Even d := by
  obtain ⟨p, hp3, hp, hq⟩ := hd.2 3
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd (p + d) := hq.odd_of_ne_two (by omega)
  have h := Nat.Odd.sub_odd hqodd hpodd
  simpa using h

/-- Arbitrarily large prime-pair witnesses can be chosen with strictly
increasing smaller prime. -/
theorem weakPolignac_sequence {d : ℕ} (hd : IsWeakPolignac d) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i, (p i).Prime ∧ (p i + d).Prime := by
  have hfreq : ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p + d).Prime :=
    Filter.frequently_atTop.mpr hd.2
  exact Filter.extraction_of_frequently_atTop hfreq

/-- The fixed factorial wheel for the verified tuple dimension. -/
def wheelFactor : ℕ := Nat.factorial 1476

theorem wheelFactor_pos : 0 < wheelFactor := Nat.factorial_pos _

/-- Normalizing a weak Polignac difference by the factorial wheel gives a
set of natural positions with a global 1,476-point difference property. -/
def scaledWeakSet : Set ℕ := {m | IsWeakPolignac (wheelFactor * m)}

theorem scaledWeakSet_global :
    ∀ T : Finset ℕ, T.card = 1476 →
      ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y - x ∈ scaledWeakSet := by
  classical
  intro T hcard
  let q := wheelFactor
  let f : ℕ → ℕ := fun a => q * a
  let S := T.image f
  have hq : 0 < q := wheelFactor_pos
  have hinj : Function.Injective f := by
    intro a b hab
    exact Nat.mul_left_cancel hq hab
  have hS : S.card = 1476 := by
    rw [Finset.card_image_of_injective T hinj]
    exact hcard
  have hadm : GPY.SelbergBridge.Admissible S := by
    apply factorial_multiples_admissible 1476 S hS
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact dvd_mul_right _ _
  have hfreq : ∃ᶠ n : ℕ in atTop,
      ∃ ab ∈ T ×ˢ T, ab.1 < ab.2 ∧ (n + q * ab.1).Prime ∧ (n + q * ab.2).Prime := by
    apply Filter.frequently_atTop.mpr
    intro N
    obtain ⟨n, hn, a, ha, b, hb, hne, hpa, hpb⟩ := dhl_1476_2 S hS hadm N
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hne' : a₀ ≠ b₀ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hne' with hab | hba
    · exact ⟨n, hn, (a₀, b₀), Finset.mem_product.mpr ⟨ha₀, hb₀⟩, hab, hpa, hpb⟩
    · exact ⟨n, hn, (b₀, a₀), Finset.mem_product.mpr ⟨hb₀, ha₀⟩, hba, hpb, hpa⟩
  obtain ⟨ab, hab, hfreqab⟩ := (Filter.frequently_exists_finset (T ×ˢ T)).1 hfreq
  have habT := Finset.mem_product.mp hab
  obtain ⟨n₀, hn₀, hnprops⟩ := Filter.frequently_atTop.mp hfreqab 0
  have hlt : ab.1 < ab.2 := hnprops.1
  refine ⟨ab.1, habT.1, ab.2, habT.2, hlt, ?_⟩
  change IsWeakPolignac (q * (ab.2 - ab.1))
  constructor
  · exact Nat.mul_pos hq (Nat.sub_pos_of_lt hlt)
  · intro N
    obtain ⟨n, hn, hlt', hp, hp'⟩ := Filter.frequently_atTop.mp hfreqab N
    refine ⟨n + q * ab.1, by omega, hp, ?_⟩
    have heq : n + q * ab.1 + q * (ab.2 - ab.1) = n + q * ab.2 := by
      rw [Nat.mul_sub_left_distrib]
      have hqle : q * ab.1 ≤ q * ab.2 := Nat.mul_le_mul_left q hlt.le
      omega
    simpa only [heq] using hp'

/-- **Unconditional, weak version of Pintz's bounded-hole result:** there is
one finite `L` such that every interval `[M,M+L]` contains a positive even
integer occurring as the difference of infinitely many prime pairs.  The
pairs are not claimed consecutive. -/
theorem weakPolignac_syndetic :
    ∃ L : ℕ, 0 < L ∧ ∀ M : ℕ, ∃ d : ℕ,
      M ≤ d ∧ d ≤ M + L ∧ 0 < d ∧ Even d ∧
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i, (p i).Prime ∧ (p i + d).Prime := by
  obtain ⟨L₀, hL₀, hs⟩ := nat_syndetic_of_finite_pair_property
    (S := scaledWeakSet) (k := 1476) (by norm_num) scaledWeakSet_global
  let q := wheelFactor
  have hq : 0 < q := wheelFactor_pos
  let L := q * (L₀ + 1)
  have hL : 0 < L := Nat.mul_pos hq (by omega)
  refine ⟨L, hL, ?_⟩
  intro M
  let R := M / q + 1
  obtain ⟨m, hmR, hmL, hm⟩ := hs R
  have hmod : M % q < q := Nat.mod_lt M hq
  have hdiv : M % q + q * (M / q) = M := Nat.mod_add_div M q
  have hlo : M ≤ q * R := by dsimp [R]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hhi : q * R ≤ M + q := by dsimp [R]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hqmlo : q * R ≤ q * m := Nat.mul_le_mul_left q hmR
  have hqmhi : q * m ≤ q * (R + L₀) := Nat.mul_le_mul_left q hmL
  have hqmhi' : q * m ≤ M + L := by
    dsimp [L]
    rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_add] at hqmhi
    omega
  change IsWeakPolignac (q * m) at hm
  refine ⟨q * m, hlo.trans hqmlo, hqmhi', hm.1, weakPolignac_even hm, ?_⟩
  exact weakPolignac_sequence hm

#print axioms weakPolignac_even
#print axioms weakPolignac_sequence
#print axioms scaledWeakSet_global
#print axioms weakPolignac_syndetic

end Maynard.WeakPolignac
