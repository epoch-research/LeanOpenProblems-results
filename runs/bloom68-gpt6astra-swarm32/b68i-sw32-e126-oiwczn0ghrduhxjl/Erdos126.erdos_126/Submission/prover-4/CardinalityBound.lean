import Submission.PrimeSupport
import Submission.GcdWitness
import Submission.AnchorProducts
import Submission.HeavyAssembly
import Submission.ScalarTail
import Submission.PrimitiveBridge

/-!
# A polynomial bound for the cardinality of a sum-prime clique

The maximum-containing gcd witnesses supply the product lower bound. The scalar
Cauchy determinant supplies the essential-prime tail, and finite heavy-coordinate
counting removes the height. Finally we delete zero and divide by the common gcd.
-/

namespace Erdos126Cardinality

open Finset Erdos126Anchor

lemma eq_prod_padicValNat_of_support (S : Finset ℕ) {q : ℕ}
    (hq : q ≠ 0) (hS : ∀ p ∈ S, p.Prime) (hsupp : q.primeFactors ⊆ S) :
    q = ∏ p ∈ S, p ^ padicValNat p q := by
  have hs : q.factorization.support ⊆ S := by
    simpa only [Nat.support_factorization] using hsupp
  calc
    q = q.factorization.prod (fun p e => p ^ e) :=
      (Nat.prod_factorization_pow_eq_self hq).symm
    _ = ∏ p ∈ S, p ^ q.factorization p :=
      Finsupp.prod_of_support_subset _ hs _ (fun _ _ => pow_zero _)
    _ = ∏ p ∈ S, p ^ padicValNat p q := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_def q (hS p hp)]

/-- The polynomial estimate for positive primitive sets. -/
theorem primitive_card_bound (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hprimitive : A.gcd id = 1) :
    A.card ≤ 6 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 2) ^ 5 := by
  classical
  let S : Finset ℕ := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors
  change A.card ≤ 6 * (S.card + 2) ^ 5
  by_cases hcard : 2 ≤ A.card
  · have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let M := A.max' hne
    have hMA : M ∈ A := A.max'_mem hne
    have hmax : ∀ a ∈ A, a ≤ M := fun a ha => A.le_max' a ha
    have hM : 2 ≤ M := by
      obtain ⟨a, ha, hne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) M
      have := hpos a ha
      have := hmax a ha
      omega
    obtain ⟨B, hBA, hMB, hBgcd, hBcard⟩ :=
      Erdos126.exists_small_gcd_one_subset_containing hprimitive hcard hMA (hpos M hMA)
    let I : Finset (ℕ × ℕ) := B ×ˢ S
    let w : (ℕ × ℕ) → ℕ → ℕ := fun i x => i.2 ^ padicValNat i.2 (essentialDenom i.1 x)
    have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hqprod : ∀ c ∈ B, ∀ x ∈ A \ B,
        essentialDenom c x = ∏ p ∈ S, p ^ padicValNat p (essentialDenom c x) := by
      intro c hc x hx
      have hxA := (Finset.mem_sdiff.mp hx).1
      have hcx : c ≠ x := by
        intro h
        exact (Finset.mem_sdiff.mp hx).2 (h ▸ hc)
      apply eq_prod_padicValNat_of_support S (essentialDenom_pos_of_pos_left (hpos c (hBA hc))).ne' hS
      exact (Nat.primeFactors_mono (essentialDenom_dvd_add c x)
        (by have := hpos c (hBA hc); omega)).trans
        (Erdos126.add_primeFactors_subset_offDiag_sum_prod (hBA hc) hxA hcx)
    apply Erdos126Assembly.card_le_six_mul_pow_five A B I w (r := S.card) hBA hBcard
    · exact le_of_eq (Finset.card_product B S)
    · exact hM
    · intro x hx
      calc
        M ≤ ∏ c ∈ B, essentialDenom c x ^ 2 :=
          anchor_le_prod_essentialDenom_sq B hMB hBgcd
            (fun c hc => hpos c (hBA hc)) (hpos x (Finset.mem_sdiff.mp hx).1)
        _ = ∏ i ∈ I, (w i x) ^ 2 := by
          dsimp [I, w]
          rw [Finset.prod_product]
          apply Finset.prod_congr rfl
          intro c hc
          rw [hqprod c hc x hx, Finset.prod_pow]
    · intro i hi T hTA x hx hmin hheavy hTcard
      obtain ⟨hbB, hpS⟩ := Finset.mem_product.mp hi
      have hp := hS i.2 hpS
      have he : 0 < padicValNat i.2 (essentialDenom i.1 x) := by
        by_contra hn
        have hz : padicValNat i.2 (essentialDenom i.1 x) = 0 := by omega
        simp only [w, hz, pow_zero] at hheavy
        omega
      apply Erdos126Tail.essential_tail T S hTcard hp hpS (hpos i.1 (hBA hbB)) he
      · intro y hy
        exact hpos y (Finset.mem_sdiff.mp (hTA hy)).1
      · intro y hy
        exact hmax y (Finset.mem_sdiff.mp (hTA hy)).1
      · intro y hy z hz hyz
        exact Erdos126.add_primeFactors_subset_offDiag_sum_prod
          (Finset.mem_sdiff.mp (hTA hy)).1 (Finset.mem_sdiff.mp (hTA hz)).1 hyz
      · intro y hy
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hmin y hy)
  · have hp : 0 < (S.card + 2) ^ 5 := by positivity
    omega

/-- A uniform cardinality bound for every finite set of natural numbers. -/
theorem card_bound (A : Finset ℕ) :
    A.card ≤ 2 + 6 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 2) ^ 5 := by
  by_cases hcard : 2 ≤ A.card
  · obtain ⟨B, hABcard, _, hBpos, hBgcd, hsupport⟩ :=
      Erdos126.exists_positive_primitive_subset_model hcard
    have hBbound := primitive_card_bound B hBpos hBgcd
    have hs := Finset.card_le_card hsupport
    have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hs 2) 5
    have hBbound' : B.card ≤
        6 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 2) ^ 5 :=
      hBbound.trans (Nat.mul_le_mul_left 6 hpow)
    omega
  · omega

end Erdos126Cardinality
