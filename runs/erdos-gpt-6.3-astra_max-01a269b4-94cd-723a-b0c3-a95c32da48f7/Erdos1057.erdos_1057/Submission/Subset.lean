import Mathlib

/-!
# Cancellation in products over subsets

We bound the elementary symmetric sums of a family in the complex unit disk in terms
of the cancellation in its first sum. Character orthogonality then gives a count of
subsets whose products correct a prescribed residue.
-/

namespace Erdos1057

open Finset

section Subset

variable {ι : Type*}

private noncomputable def subsetSum (P : Finset ι) (z : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ S ∈ P.powersetCard j, ∏ p ∈ S, z p

section Recurrence

variable [DecidableEq ι] (P : Finset ι) (z : ι → ℂ)

/-- Remove a distinguished member of the subset. -/
private lemma subsetSum_mem {p : ι} (hp : p ∈ P) (j : ℕ) :
    ∑ S ∈ P.powersetCard (j + 1) with p ∈ S, ∏ q ∈ S, z q =
      z p * subsetSum (P.erase p) z j := by
  unfold subsetSum
  rw [mul_sum]
  refine sum_bij' (fun S _ ↦ S.erase p) (fun T _ ↦ insert p T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hpS⟩ := mem_filter.mp hS
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨erase_subset_erase p hsub, by
      rw [card_erase_of_mem hpS, hcard, Nat.add_sub_cancel]⟩
  · intro T hT
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
    obtain ⟨hsub, hpT⟩ := subset_erase.mp hsub
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp hsub, by
      rw [card_insert_of_notMem hpT, hcard]⟩, mem_insert_self ..⟩
  · exact fun S hS ↦ insert_erase (mem_filter.mp hS).2
  · exact fun T hT ↦ erase_insert (subset_erase.mp (mem_powersetCard.mp hT).1).2
  · exact fun S hS ↦ (mul_prod_erase S z (mem_filter.mp hS).2).symm

/-- Count each subset once for each of its members. -/
private lemma subsetSum_pointed (j : ℕ) :
    ((j + 1 : ℕ) : ℂ) * subsetSum P z (j + 1) =
      ∑ p ∈ P, z p * subsetSum (P.erase p) z j := by
  calc
    _ = ∑ p ∈ P, ∑ S ∈ P.powersetCard (j + 1) with p ∈ S, ∏ q ∈ S, z q := by
      simp_rw [sum_filter]
      rw [sum_comm, subsetSum, mul_sum]
      refine sum_congr rfl fun S hS ↦ ?_
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
      rw [← sum_filter, filter_mem_eq_of_subset hsub, sum_const, nsmul_eq_mul, hcard]
    _ = _ := sum_congr rfl fun p hp ↦ subsetSum_mem P z hp j

/-- Split the product of sums according to whether the new point was already present. -/
private lemma subsetSum_recurrence (j : ℕ) :
    ((j + 2 : ℕ) : ℂ) * subsetSum P z (j + 2) =
      (∑ p ∈ P, z p) * subsetSum P z (j + 1) -
        ∑ p ∈ P, z p ^ 2 * subsetSum (P.erase p) z j := by
  rw [subsetSum_pointed, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have herase : (P.powersetCard (j + 1)).filter (fun S ↦ p ∉ S) =
      (P.erase p).powersetCard (j + 1) := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_erase]
    tauto
  have h := sum_filter_add_sum_filter_not (P.powersetCard (j + 1)) (fun S ↦ p ∈ S)
    (fun S ↦ ∏ q ∈ S, z q)
  rw [subsetSum_mem P z hp j, herase] at h
  change z p * subsetSum (P.erase p) z j + subsetSum (P.erase p) z (j + 1) =
    subsetSum P z (j + 1) at h
  rw [← h]
  ring

end Recurrence

/-- Both hypotheses on `P` propagate to the smaller sets needed by the recurrence:
erasing a point can increase the norm of the first sum by at most one. -/
private lemma subsetSum_factorial_le (z : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (j : ℕ) (P : Finset ι) (hP : (P.card : ℝ) ≤ 2 * B)
    (hz : ∀ p ∈ P, ‖z p‖ ≤ 1) (hs : ‖∑ p ∈ P, z p‖ + 2 * (j : ℝ) ≤ B) :
    (j.factorial : ℝ) * ‖subsetSum P z j‖ ≤ B ^ j := by
  classical
  induction j using Nat.twoStepInduction generalizing P with
  | zero => simp [subsetSum, powersetCard_zero]
  | one =>
    have h : ‖∑ p ∈ P, z p‖ ≤ B := by norm_num at hs; linarith
    simpa [subsetSum, powersetCard_one] using h
  | more j ih ih' =>
    have hs' : ‖∑ p ∈ P, z p‖ + 2 * ((j + 1 : ℕ) : ℝ) ≤ B := by
      push_cast at hs ⊢
      linarith
    have hfirst := ih' P hP hz hs'
    let err := ∑ p ∈ P, z p ^ 2 * subsetSum (P.erase p) z j
    have herr : (j.factorial : ℝ) * ‖err‖ ≤ (P.card : ℝ) * B ^ j := by
      unfold err
      refine (mul_le_mul_of_nonneg_left (norm_sum_le ..)
        (Nat.cast_nonneg (α := ℝ) j.factorial)).trans ?_
      rw [mul_sum]
      conv_rhs => rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
      have hpe : ((P.erase p).card : ℝ) ≤ 2 * B :=
        (Nat.cast_le.mpr (card_le_card (erase_subset p P))).trans hP
      have hse : ‖∑ q ∈ P.erase p, z q‖ + 2 * (j : ℝ) ≤ B := by
        rw [sum_erase_eq_sub hp]
        push_cast at hs
        linarith [norm_sub_le (∑ q ∈ P, z q) (z p), hz p hp]
      have hsq : ‖z p ^ 2‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hz p hp)
      rw [norm_mul]
      calc
        _ ≤ (j.factorial : ℝ) * (1 * ‖subsetSum (P.erase p) z j‖) := by gcongr
        _ ≤ _ := by
          rw [one_mul]
          exact ih (P.erase p) hpe (fun q hq ↦ hz q (mem_of_mem_erase hq)) hse
    calc
      _ = ((j + 1).factorial : ℝ) * ‖((j + 2 : ℕ) : ℂ) * subsetSum P z (j + 2)‖ := by
        rw [norm_mul, Complex.norm_natCast, Nat.factorial_succ (j + 1), Nat.cast_mul]
        ring
      _ ≤ ((j + 1).factorial : ℝ) *
          (‖(∑ p ∈ P, z p) * subsetSum P z (j + 1)‖ + ‖err‖) := by
        rw [subsetSum_recurrence]
        exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity)
      _ = ‖∑ p ∈ P, z p‖ * (((j + 1).factorial : ℝ) * ‖subsetSum P z (j + 1)‖) +
          ((j + 1 : ℕ) : ℝ) * ((j.factorial : ℝ) * ‖err‖) := by
        rw [norm_mul, Nat.factorial_succ j, Nat.cast_mul]
        ring
      _ ≤ ‖∑ p ∈ P, z p‖ * B ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * ((P.card : ℝ) * B ^ j) :=
        add_le_add (mul_le_mul_of_nonneg_left hfirst (norm_nonneg _))
          (mul_le_mul_of_nonneg_left herr (by positivity))
      _ ≤ ‖∑ p ∈ P, z p‖ * B ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * (2 * B * B ^ j) := by gcongr
      _ = (‖∑ p ∈ P, z p‖ + 2 * ((j + 1 : ℕ) : ℝ)) * B ^ (j + 1) := by
        rw [pow_succ]; ring
      _ ≤ B * B ^ (j + 1) := mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = B ^ (j + 2) := (pow_succ' B (j + 1)).symm

/-- Comparison with the falling factorial allows for the loss from sampling without
replacement. -/
private lemma subsetSum_compare (N k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hk : 64 * (k : ℝ) ≤ δ * N) :
    ((1 - δ / 2) * N) ^ k ≤
      (k.factorial : ℝ) * ((N.choose k : ℝ) * Real.exp (-(δ * k) / 4)) := by
  have hN : (0 : ℝ) ≤ N := by positivity
  have hkn : k ≤ N + 1 := by
    have : (k : ℝ) ≤ (N : ℝ) + 1 := by
      linarith [mul_le_mul_of_nonneg_right hδ' hN]
    exact_mod_cast this
  have hB : (1 - δ / 2) * N ≤ ((N + 1 - k : ℕ) : ℝ) * Real.exp (-δ / 4) := by
    calc
      _ ≤ ((N + 1 - k : ℕ) : ℝ) * (-δ / 4 + 1) := by
        rw [Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one]
        linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) k)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have hpow : ((N + 1 - k : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * (N.choose k : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial N k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact_mod_cast h
  calc
    _ ≤ (((N + 1 - k : ℕ) : ℝ) * Real.exp (-δ / 4)) ^ k :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hN) hB _
    _ = ((N + 1 - k : ℕ) : ℝ) ^ k * Real.exp (-(δ * k) / 4) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (k : ℝ) * (-δ / 4) = -(δ * k) / 4 by ring]
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Cancellation in the sum of a family in the unit disk gives exponential decay for
the average product on uniformly sampled `k`-element subsets. -/
theorem subset_decay (P : Finset ι) (z : ι → ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (k : ℕ) (hk : 64 * (k : ℝ) ≤ δ * P.card) (hz : ∀ p ∈ P, ‖z p‖ ≤ 1)
    (hs : ‖∑ p ∈ P, z p‖ ≤ (1 - δ) * P.card) :
    ‖∑ S ∈ P.powersetCard k, ∏ p ∈ S, z p‖ ≤
      (P.card.choose k : ℝ) * Real.exp (-(δ * (k : ℝ)) / 4) := by
  let B := (1 - δ / 2) * P.card
  have hN : (0 : ℝ) ≤ P.card := by positivity
  have hB : 0 ≤ B := mul_nonneg (by linarith) hN
  have hP : (P.card : ℝ) ≤ 2 * B := by
    unfold B
    linarith [mul_le_mul_of_nonneg_right hδ' hN]
  have hs' : ‖∑ p ∈ P, z p‖ + 2 * (k : ℝ) ≤ B := by
    unfold B
    linarith [Nat.cast_nonneg (α := ℝ) k]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.factorial_pos k) : (0 : ℝ) < k.factorial)
  exact (subsetSum_factorial_le z hB k P hP hz hs').trans (subsetSum_compare P.card k hδ hδ' hk)

end Subset

section Characters

open DirichletCharacter

variable {α : Type*} (T : Finset α) (f : α → ℕ)

/-- Orthogonality gives the number of points at the residue `1`. -/
private lemma sum_char_count (m : ℕ) [NeZero m] :
    (∑ χ : DirichletCharacter ℂ m, ∑ x ∈ T, χ (f x)) =
      ((m.totient * (T.filter fun x ↦ f x ≡ 1 [MOD m]).card : ℕ) : ℂ) := by
  rw [sum_comm]
  simp_rw [sum_characters_eq]
  rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  have h : (f x : ZMod m) = 1 ↔ f x ≡ 1 [MOD m] := by
    simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff (f x) 1 m
  simp only [h]

/-- Lift a lower bound for the count at level `L` to any multiple `M`, provided the
characters not factoring through `L` have small total contribution. -/
private lemma count_via_characters {L M : ℕ} [NeZero L] [NeZero M] (hLM : L ∣ M)
    (hf : ∀ x ∈ T, (f x).Coprime M) {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : 2 * (M : ℝ) * ε ≤ 1)
    (hs : ∀ χ : DirichletCharacter ℂ M, ¬χ.FactorsThrough L →
      ‖∑ x ∈ T, χ (f x)‖ ≤ (N : ℝ) * ε)
    (hcount : N ≤ L.totient * (T.filter fun x ↦ f x ≡ 1 [MOD L]).card) :
    N ≤ 2 * M * (T.filter fun x ↦ f x ≡ 1 [MOD M]).card := by
  classical
  let w := fun χ : DirichletCharacter ℂ M ↦ ∑ x ∈ T, χ (f x)
  let E := univ.filter fun χ : DirichletCharacter ℂ M ↦ ¬χ.FactorsThrough L
  have hlift : (∑ χ : DirichletCharacter ℂ M with χ.FactorsThrough L, w χ) =
      ((L.totient * (T.filter fun x ↦ f x ≡ 1 [MOD L]).card : ℕ) : ℂ) := by
    rw [← sum_char_count T f L]
    symm
    refine sum_bij (fun χ _ ↦ changeLevel hLM χ) ?_ ?_ ?_ ?_
    · exact fun χ _ ↦ mem_filter.mpr ⟨mem_univ _, changeLevel_factorsThrough χ hLM⟩
    · exact fun _ _ _ _ h ↦ changeLevel_injective hLM h
    · intro χ hχ
      have h := (mem_filter.mp hχ).2
      exact ⟨h.χ₀, mem_univ _, h.eq_changeLevel.symm⟩
    · intro χ _
      refine sum_congr rfl fun x hx ↦ ?_
      have h := changeLevel_eq_cast_of_dvd χ hLM (ZMod.unitOfCoprime (f x) (hf x hx))
      rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hLM] at h
      exact h.symm
  have hEcard : E.card ≤ M := by
    refine E.card_le_univ.trans ?_
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.totient_le M
  have herr : ‖∑ χ ∈ E, w χ‖ ≤ (N : ℝ) / 2 := by
    calc
      _ ≤ ∑ χ ∈ E, ‖w χ‖ := norm_sum_le ..
      _ ≤ ∑ _χ ∈ E, (N : ℝ) * ε := sum_le_sum fun χ hχ ↦ hs χ (mem_filter.mp hχ).2
      _ = (E.card : ℝ) * ((N : ℝ) * ε) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((N : ℝ) * ε) := by gcongr
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) N)]
  have hsplit : (∑ χ : DirichletCharacter ℂ M with χ.FactorsThrough L, w χ) +
      (∑ χ ∈ E, w χ) = ∑ χ, w χ := sum_filter_add_sum_filter_not univ _ w
  rw [hlift, show (∑ χ, w χ) = _ from sum_char_count T f M] at hsplit
  have htri := (congrArg norm (eq_sub_of_add_eq hsplit)).trans_le (norm_sub_le ..)
  rw [Complex.norm_natCast, Complex.norm_natCast] at htri
  have h : (N : ℝ) ≤ 2 * ((M.totient * (T.filter fun x ↦ f x ≡ 1 [MOD M]).card : ℕ) : ℝ) := by
    linarith [Nat.cast_le (α := ℝ) |>.mpr hcount]
  have h' : N ≤ 2 * (M.totient * (T.filter fun x ↦ f x ≡ 1 [MOD M]).card) := by
    exact_mod_cast h
  rw [← mul_assoc] at h'
  exact h'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.totient_le M)))

end Characters

/-- Lift a lower bound for products correcting `A` from level `L` to level `L * D`.
Only characters that do not factor through `L` need a cancellation hypothesis.
In fact, the proof does not require coprimality of `L` and `D`. -/
theorem corrected_subsets (P : Finset ℕ) (L D A k : ℕ) (hL : 0 < L) (hD : 0 < D)
    (_hLD : L.Coprime D) (hA : A.Coprime (L * D)) (hp : ∀ p ∈ P, p.Coprime (L * D))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hk : 64 * (k : ℝ) ≤ δ * P.card)
    (hsmall : (2 : ℝ) * (L * D) * Real.exp (-(δ * (k : ℝ)) / 4) ≤ 1)
    (hs : ∀ χ : DirichletCharacter ℂ (L * D), ¬χ.FactorsThrough L →
      ‖∑ p ∈ P, χ p‖ ≤ (1 - δ) * P.card)
    (hcount : P.card.choose k ≤ L.totient *
      ((P.powersetCard k).filter fun S ↦ A * (∏ p ∈ S, p) ≡ 1 [MOD L]).card) :
    P.card.choose k ≤ 2 * (L * D) *
      ((P.powersetCard k).filter fun S ↦ A * (∏ p ∈ S, p) ≡ 1 [MOD L * D]).card := by
  let : NeZero L := ⟨hL.ne'⟩
  let : NeZero (L * D) := ⟨(Nat.mul_pos hL hD).ne'⟩
  refine count_via_characters (P.powersetCard k) (fun S ↦ A * ∏ p ∈ S, p)
    (Nat.dvd_mul_right L D) ?_ (Real.exp_pos (-(δ * k) / 4)).le ?_ ?_ hcount
  · intro S hS
    exact hA.mul_left (Nat.Coprime.prod_left fun p hpS ↦ hp p ((mem_powersetCard.mp hS).1 hpS))
  · simpa only [Nat.cast_mul] using hsmall
  · intro χ hχ
    have hsub := subset_decay P (fun p ↦ χ p) hδ hδ' k hk
      (fun _ _ ↦ χ.norm_le_one _) (hs χ hχ)
    simp only [Nat.cast_mul, Nat.cast_prod, map_mul, map_prod, ← mul_sum, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hsub

end Erdos1057
