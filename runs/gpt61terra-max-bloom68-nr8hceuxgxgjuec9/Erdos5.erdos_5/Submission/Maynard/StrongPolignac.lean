import Submission.Maynard.StrongDHL
import Submission.Maynard.WeakPolignac
import Submission.Maynard.MovingGaps

/-!
# Strong Polignac numbers have bounded holes

The qualitative fixed-tuple consecutive-prime theorem yields a global
finite-difference property for repeatedly occurring *consecutive* prime
gaps on a fixed factorial grid.  A maximal avoiding set then proves
Pintz's qualitative bounded-hole theorem for strong Polignac numbers.
The constant is finite but noncomputable; this does not assert that every
even integer is a prime gap or that every normalized gap limit occurs.
-/

open Filter Finset Set
open scoped Topology

namespace Maynard.StrongPolignac

open Maynard.Admissible Maynard.StrongDHL Maynard.DifferenceSyndetic
open Maynard.WeakPolignac Maynard.MovingGaps

/-- A positive integer occurring infinitely often as an actual consecutive
prime gap. -/
def IsPolignac (d : ℕ) : Prop :=
  0 < d ∧ ∀ N : ℕ, ∃ m ≥ N, primeGap m = d

/-- A strong Polignac number is even. -/
theorem polignac_even {d : ℕ} (hd : IsPolignac d) : Even d := by
  obtain ⟨m, hm, hgap⟩ := hd.2 1
  rw [← hgap]
  exact Maynard.ExplicitGap.primeGap_even hm

/-- A strong Polignac number occurs on a strictly increasing index sequence. -/
theorem polignac_sequence {d : ℕ} (hd : IsPolignac d) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d := by
  have hfreq : ∃ᶠ m : ℕ in atTop, primeGap m = d :=
    Filter.frequently_atTop.mpr hd.2
  exact Filter.extraction_of_frequently_atTop hfreq

/-- The scaled strong Polignac set on the fixed factorial grid. -/
def scaledPolignacSet : Set ℕ := {m | IsPolignac (wheelFactor * m)}

/-- The qualitative consecutive-prime tuple theorem supplies a strong
Polignac difference from every 1,476-point factorial grid. -/
theorem scaledPolignacSet_global :
    ∀ T : Finset ℕ, T.card = 1476 →
      ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y - x ∈ scaledPolignacSet := by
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
  have hfreq : ∃ᶠ m : ℕ in atTop,
      ∃ ab ∈ T ×ˢ T, ab.1 < ab.2 ∧ primeGap m = q * (ab.2 - ab.1) := by
    apply Filter.frequently_atTop.mpr
    intro M
    obtain ⟨n, hn, a, ha, b, hb, hab, hp, hqprime, hvoid⟩ :=
      dhl_star_1476_2 S hS hadm (Nat.nth Nat.Prime M)
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    change q * a₀ < q * b₀ at hab
    change (n + q * a₀).Prime at hp
    change (n + q * b₀).Prime at hqprime
    change ∀ r : ℕ, n + q * a₀ < r → r < n + q * b₀ → ¬ r.Prime at hvoid
    have hab₀ : a₀ < b₀ := (Nat.mul_lt_mul_left hq).mp hab
    let m := Nat.count Nat.Prime (n + q * a₀)
    have hnth : Nat.nth Nat.Prime m = n + q * a₀ := Nat.nth_count hp
    have hMm : M ≤ m := by
      apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).1
      rw [hnth]
      exact hn.trans (Nat.le_add_right n _)
    have hpq : n + q * a₀ < n + q * b₀ := by omega
    have hgap := consecutive_gap_at_count hp hqprime hpq hvoid
    have heq : (n + q * b₀) - (n + q * a₀) = q * (b₀ - a₀) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    refine ⟨m, hMm, (a₀, b₀), Finset.mem_product.mpr ⟨ha₀, hb₀⟩, hab₀, ?_⟩
    simpa only [m, heq] using hgap
  obtain ⟨ab, hab, hfreqab⟩ := (Filter.frequently_exists_finset (T ×ˢ T)).1 hfreq
  have habT := Finset.mem_product.mp hab
  obtain ⟨m₀, hm₀, hmprops⟩ := Filter.frequently_atTop.mp hfreqab 0
  have hlt : ab.1 < ab.2 := hmprops.1
  refine ⟨ab.1, habT.1, ab.2, habT.2, hlt, ?_⟩
  change IsPolignac (q * (ab.2 - ab.1))
  constructor
  · exact Nat.mul_pos hq (Nat.sub_pos_of_lt hlt)
  · intro M
    obtain ⟨m, hm, hlt', hgap⟩ := Filter.frequently_atTop.mp hfreqab M
    exact ⟨m, hm, hgap⟩

/-- **Unconditional Pintz bounded-hole conclusion:** there is one finite
`L` such that every integer interval `[M,M+L]` contains a positive even
gap that occurs infinitely often between consecutive primes. -/
theorem polignac_syndetic :
    ∃ L : ℕ, 0 < L ∧ ∀ M : ℕ, ∃ d : ℕ,
      M ≤ d ∧ d ≤ M + L ∧ 0 < d ∧ Even d ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d := by
  obtain ⟨L₀, hL₀, hs⟩ := nat_syndetic_of_finite_pair_property
    (S := scaledPolignacSet) (k := 1476) (by norm_num) scaledPolignacSet_global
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
  change IsPolignac (q * m) at hm
  exact ⟨q * m, hlo.trans hqmlo, hqmhi', hm.1, polignac_even hm, polignac_sequence hm⟩

#print axioms polignac_even
#print axioms polignac_sequence
#print axioms scaledPolignacSet_global
#print axioms polignac_syndetic

end Maynard.StrongPolignac
