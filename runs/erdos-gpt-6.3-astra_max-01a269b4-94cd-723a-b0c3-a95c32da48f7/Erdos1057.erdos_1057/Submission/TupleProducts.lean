import Submission.Candidates
import Submission.Products
import Submission.Subset

/-!
# Carmichael products with a fixed tuple of correcting primes

The correcting primes lie in one dyadic interval, so adjoining their
remainder parts to the modulus keeps the whole tuple invertible.
-/

namespace Erdos1057
open Finset

/-- In this interval the only possible positive multiple of `p` that could be
`q - 1` is `p` itself, but `q - 1` is even and `p` is odd. -/
private lemma dyadic_coprime_sub_one {Y p q : ℕ} (hY : 2 ≤ Y)
    (hp : p.Prime) (hpl : Y < p) (hq : q.Prime) (hql : Y < q) (hqu : q ≤ 2 * Y) :
    p.Coprime (q - 1) := by
  refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
  have he : q - 1 = p := Nat.eq_of_dvd_of_lt_two_mul (Nat.sub_pos_of_lt hq.one_lt).ne'
    hd (by omega)
  have heven := hq.even_sub_one (hY.trans_lt hql).ne'
  rw [he] at heven
  exact (hY.trans_lt hpl).ne' (hp.even_iff.mp heven)

/-- Lift a popular product of classes modulo `L` to the modulus containing all
prime predecessors, and count the resulting distinct Carmichael numbers. -/
theorem tuple_products {L Y Z V X s k : ℕ} [NeZero L] (P : Finset ℕ)
    (q : Fin s → ℕ) (b : Fin s → (ZMod L)ˣ)
    (hL : 2 ≤ L) (hX : X ≤ L) (hY : L ≤ Y) (hV : Z ^ s ≤ V)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ p - 1 ∣ L)
    (hq : ∀ i, (q i).Prime ∧ q i ≤ Z ∧ Y < q i ∧ q i ≤ 2 * Y ∧ asUnit L (q i) = b i)
    (hinj : Function.Injective q)
    (hD : 0 < ∏ i, remainderPart L (q i))
    (hLD : L.Coprime (∏ i, remainderPart L (q i)))
    (hp : ∀ p ∈ P, p.Coprime (L * (∏ i, remainderPart L (q i))))
    (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hk' : 64 * (k : ℝ) ≤ δ * P.card)
    (hsmall : (2 : ℝ) * (L * V) * Real.exp (-(δ * (k : ℝ)) / 4) ≤ 1)
    (hmix : ∀ χ : DirichletCharacter ℂ (L * (∏ i, remainderPart L (q i))),
      ¬χ.FactorsThrough L → ‖∑ p ∈ P, χ p‖ ≤ (1 - δ) * P.card)
    (hpop : P.card.choose k ≤ Fintype.card (ZMod L)ˣ *
      ((P.powersetCard k).filter fun S => (∏ i, b i) * (∏ p ∈ S, asUnit L p) = 1).card) :
    ∃ C : Finset ℕ, P.card.choose k ≤ 2 * (L * V) * C.card ∧
      ∀ n ∈ C, IsCarmichael n ∧ n ≤ V * X ^ k := by
  let A := ∏ i, q i
  let D := ∏ i, remainderPart L (q i)
  have hAV : A ≤ V := by
    refine le_trans ?_ hV
    simpa only [card_univ, Fintype.card_fin] using
      prod_le_pow_card univ q Z (fun i _ => (hq i).2.1)
  have hDV : D ≤ V := by
    refine le_trans ?_ hAV
    exact prod_le_prod' fun i _ => (Nat.div_le_self (q i - 1) _).trans (Nat.sub_le ..)
  have hqL (i : Fin s) : (q i).Coprime L :=
    (hq i).1.coprime_iff_not_dvd.mpr fun hd =>
      (hY.trans_lt (hq i).2.2.1).not_ge (Nat.le_of_dvd (NeZero.pos L) hd)
  have hA : A.Coprime (L * D) := by
    refine Nat.Coprime.prod_left fun i _ => (hqL i).mul_right ?_
    refine Nat.Coprime.prod_right fun j _ => ?_
    exact (dyadic_coprime_sub_one (hL.trans hY) (hq i).1 (hq i).2.2.1 (hq j).1
      (hq j).2.2.1 (hq j).2.2.2.1).of_dvd_right (remainderPart_dvd ..)
  -- The unit equation implies the corresponding natural-number congruence.
  have hcount : P.card.choose k ≤ L.totient *
      ((P.powersetCard k).filter fun S => A * (∏ p ∈ S, p) ≡ 1 [MOD L]).card := by
    rw [ZMod.card_units_eq_totient] at hpop
    refine hpop.trans (Nat.mul_le_mul_left _ (card_le_card (monotone_filter_right _ ?_)))
    intro S hS heq
    have hsub := (mem_powersetCard.mp hS).1
    have hb (i : Fin s) : (b i : ZMod L) = q i := by
      rw [← (hq i).2.2.2.2, coe_asUnit (hqL i)]
    have hs : (∏ p ∈ S, (asUnit L p : ZMod L)) = ∏ p ∈ S, (p : ZMod L) :=
      prod_congr rfl fun p h => coe_asUnit ((hp p (hsub h)).of_dvd_right (Nat.dvd_mul_right L D))
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Units.val_mul, Units.val_one, Units.coe_prod, hb, hs, A, Nat.cast_prod,
      Nat.cast_mul, Nat.cast_one] using congrArg Units.val heq
  have hcorrect := corrected_subsets P L D A k (NeZero.pos L) hD hLD hA hp hδ hδ' hk'
    (le_trans (by gcongr) hsmall) hmix hcount
  -- The enlarged modulus contains every predecessor, and the tuple contributes
  -- distinct primes disjoint from the primes of `P`.
  let Q := univ.image q
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ p - 1 ∣ L * D := fun p h =>
    ⟨(hP p h).1, (hP p h).2.1, (hP p h).2.2.trans (Nat.dvd_mul_right L D)⟩
  have hQ : ∀ p ∈ Q, p.Prime ∧ p - 1 ∣ L * D := by
    intro p h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    have hd : remainderPart L (q i) ∣ D :=
      dvd_prod_of_mem (fun j => remainderPart L (q j)) (mem_univ i)
    exact ⟨(hq i).1, (dvd_mul_remainderPart L (q i)).trans (Nat.mul_dvd_mul_left L hd)⟩
  have hd : Disjoint Q P := by
    refine disjoint_left.mpr fun p hQp hPp => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hQp
    exact (hq i).2.2.1.not_ge (((hP _ hPp).2.1.trans hX).trans hY)
  have hprod : A = ∏ p ∈ Q, p := by
    unfold Q
    rw [prod_image hinj.injOn]
  obtain ⟨C, hC, hn⟩ := products_supply hP' hQ hd hk hprod
  rw [← hC] at hcorrect
  refine ⟨C, hcorrect.trans (by gcongr), fun n h => ?_⟩
  exact ⟨(hn n h).1, (hn n h).2.trans (Nat.mul_le_mul_right _ hAV)⟩

end Erdos1057
