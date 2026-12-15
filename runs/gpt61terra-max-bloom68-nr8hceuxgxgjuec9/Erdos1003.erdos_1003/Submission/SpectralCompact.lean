import Submission.SpectralEuler

/-!
# Compactness lemmas for bounded prime support

Coordinatewise limits of finite supports of bounded cardinality remain finite,
and their Euler products converge. The Fermat-product map is continuous for
coordinatewise convergence, thanks to its uniform tail bound.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter

/-- Convergence into the discrete Boolean space is eventual equality. -/
lemma eventually_bool_eq_of_tendsto {α : Type*} {l : Filter α} {f : α → Bool} {b : Bool}
    (h : Tendsto f l (𝓝 b)) : ∀ᶠ i in l, f i = b := by
  rw [nhds_discrete Bool] at h
  exact tendsto_pure.mp h

/-- A coordinatewise limit of finite supports of size at most `K` is finite. -/
theorem bounded_coordinate_support_finite {α : Type*} {l : Filter α} [NeBot l]
    (S : α → Finset ℕ) (σ : ℕ → Bool) (K : ℕ)
    (hcard : ∀ i, (S i).card ≤ K)
    (hconv : ∀ p, ∀ᶠ i in l, p ∈ S i ↔ σ p = true) :
    {p : ℕ | σ p = true}.Finite := by
  classical
  by_contra hn
  have hinf : {p : ℕ | σ p = true}.Infinite := hn
  obtain ⟨U, hU, hUcard⟩ := hinf.exists_subset_card_eq (K+1)
  have hev : ∀ᶠ i in l, U ⊆ S i := by
    apply (eventually_all_finset U).mpr
    intro p hp
    have hpσ : σ p = true := hU hp
    exact (hconv p).mono (fun i hi => hi.mpr hpσ)
  obtain ⟨i, hi⟩ := hev.exists
  have h := (Finset.card_le_card hi).trans (hcard i)
  omega

/-- Coordinatewise convergence plus a uniform cardinality bound gives a
finite limiting odd-prime support and convergence of the corresponding Euler
products. All prime factors that move to infinity disappear from the limit. -/
theorem bounded_prime_products_tendsto {α : Type*} {l : Filter α} [NeBot l]
    (S : α → Finset ℕ) (σ : ℕ → Bool) (K : ℕ)
    (hcard : ∀ i, (S i).card ≤ K)
    (hprime : ∀ i p, p ∈ S i → Nat.Prime p ∧ p ≠ 2)
    (hconv : ∀ p, ∀ᶠ i in l, p ∈ S i ↔ σ p = true) :
    ∃ T : Finset ℕ,
      (∀ p, p ∈ T ↔ σ p = true) ∧ T.card ≤ K ∧
      (∀ p ∈ T, Nat.Prime p ∧ p ≠ 2) ∧
      Tendsto (fun i => primeEulerProd (S i)) l (𝓝 (primeEulerProd T)) := by
  classical
  have hfin := bounded_coordinate_support_finite S σ K hcard hconv
  let T : Finset ℕ := hfin.toFinset
  have hmem : ∀ p, p ∈ T ↔ σ p = true := by
    intro p
    exact hfin.mem_toFinset
  have hTevent : ∀ᶠ i in l, T ⊆ S i := by
    apply (eventually_all_finset T).mpr
    intro p hp
    exact (hconv p).mono (fun i hi => hi.mpr ((hmem p).mp hp))
  have hTcard : T.card ≤ K := by
    obtain ⟨i, hi⟩ := hTevent.exists
    exact (Finset.card_le_card hi).trans (hcard i)
  have hTprime : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨i, hi⟩ := ((hconv p).mono (fun i hi => hi.mpr ((hmem p).mp hp))).exists
    exact hprime i p hi
  refine ⟨T, hmem, hTcard, hTprime, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt ((K:ℝ)/ε)
  have hcut : (K:ℝ) / ((B+1 : ℕ) : ℝ) < ε := by
    have hbpos : (0:ℝ) < ((B+1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < B+1 by omega)
    apply (div_lt_iff₀ hbpos).mpr
    have hB' := (div_lt_iff₀ hε).mp hB
    push_cast
    nlinarith
  have hsmall : ∀ᶠ i in l, ∀ p ∈ Finset.range (B+1), p ∈ S i ↔ p ∈ T := by
    apply (eventually_all_finset (Finset.range (B+1))).mpr
    intro p hp
    exact (hconv p).mono (fun i hi => hi.trans (hmem p).symm)
  filter_upwards [hTevent, hsmall] with i hiT hiSmall
  let R : Finset ℕ := S i \ T
  have hRprime : ∀ p ∈ R, Nat.Prime p := by
    intro p hp
    exact (hprime i p (Finset.mem_sdiff.mp hp).1).1
  have hRcard : R.card ≤ K :=
    (Finset.card_le_card (Finset.sdiff_subset : R ⊆ S i)).trans (hcard i)
  have hRlarge : ∀ p ∈ R, B < p := by
    intro p hp
    obtain ⟨hpS, hpT⟩ := Finset.mem_sdiff.mp hp
    by_contra hn
    have hpRange : p ∈ Finset.range (B+1) := Finset.mem_range.mpr (by omega)
    exact hpT ((hiSmall p hpRange).mp hpS)
  have hdef : 1 - primeEulerProd R ≤ (K:ℝ) / ((B+1 : ℕ) : ℝ) :=
    primeEulerProd_large_defect hRprime hRcard hRlarge
  have hfactor : primeEulerProd (S i) = primeEulerProd T * primeEulerProd R := by
    have hU : T ∪ R = S i := Finset.union_sdiff_of_subset hiT
    calc
      primeEulerProd (S i) = primeEulerProd (T ∪ R) := congrArg primeEulerProd hU.symm
      _ = primeEulerProd T * primeEulerProd R := by
        unfold primeEulerProd
        rw [Finset.prod_union (show Disjoint T R from Finset.disjoint_sdiff)]
  have hT0 : 0 ≤ primeEulerProd T := (primeEulerProd_pos (fun p hp => (hTprime p hp).1)).le
  have hT1 : primeEulerProd T ≤ 1 := primeEulerProd_le_one (fun p hp => (hTprime p hp).1)
  have hR0 : 0 ≤ primeEulerProd R := (primeEulerProd_pos hRprime).le
  have hR1 : primeEulerProd R ≤ 1 := primeEulerProd_le_one hRprime
  have hdiff0 : 0 ≤ primeEulerProd T - primeEulerProd (S i) := by
    rw [hfactor]
    nlinarith
  have hdiff : primeEulerProd T - primeEulerProd (S i) ≤
      (K:ℝ) / ((B+1 : ℕ) : ℝ) := by
    rw [hfactor]
    have hm := mul_nonneg (sub_nonneg.mpr hT1) (sub_nonneg.mpr hR1)
    nlinarith
  rw [Real.dist_eq, abs_of_nonpos (by linarith : primeEulerProd (S i) - primeEulerProd T ≤ 0)]
  linarith

/-- The selected Fermat product is continuous for coordinatewise convergence
of Boolean selections. -/
theorem fermatLimit_tendsto_of_coordinatewise {α : Type*} {l : Filter α} [NeBot l]
    (s : α → (ℕ → Bool)) (σ : ℕ → Bool)
    (hconv : ∀ j, ∀ᶠ i in l, s i j = σ j) :
    Tendsto (fun i => fermatLimit (s i)) l (𝓝 (fermatLimit σ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hev : ∀ᶠ j : ℕ in atTop, 1 / (fermatPower j : ℝ) < ε :=
    fermatPower_inv_tendsto_zero.eventually (eventually_lt_nhds hε)
  obtain ⟨J, hJ⟩ := hev.exists
  have hprefix : ∀ᶠ i in l, ∀ j < J, s i j = σ j := by
    have hh := (eventually_all_finset (Finset.range J)).mpr (fun j hj => hconv j)
    exact hh.mono (fun i hi j hj => hi j (Finset.mem_range.mpr hj))
  filter_upwards [hprefix] with i hi
  have heq : fermatPartial (s i) J = fermatPartial σ J := fermatPartial_congr hi
  have h1 := fermatLimit_tail_bound (s i) J
  have h2 := fermatLimit_tail_bound σ J
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hJ
  apply abs_le.mpr
  constructor <;> linarith

end Erdos1003.Spectral
