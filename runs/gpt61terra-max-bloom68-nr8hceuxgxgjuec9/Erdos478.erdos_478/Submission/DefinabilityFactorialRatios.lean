import Submission.CollisionBounds

/-!
# Every nonzero residue is a ratio of two factorial values

This elementary finite result uses the actual adjacent-factorial recurrence.
It implies `p - 1 ≤ |A_p|²`; it is not an asymptotic positive-density bound.
The statement is phrased in `ZMod p` and then linked to the exact natural-
remainder image appearing in Erdős 478.  No part of `Spec.lean` is changed.
-/

namespace Erdos478Definability

/-- The factorial image, now viewed inside the field `ZMod p`. -/
def factorialImage (p : ℕ) : Finset (ZMod p) :=
  (Finset.Ico 1 p).image (fun n : ℕ => (n.factorial : ZMod p))

/-- Any integer `1 ≤ n < p` is the quotient of two values in the image. -/
theorem factorial_quotient_for_index (p n : ℕ) (hp : p.Prime)
    (hn1 : 1 ≤ n) (hnp : n < p) :
    ∃ a ∈ factorialImage p, ∃ b ∈ factorialImage p,
      b ≠ 0 ∧ a = (n : ZMod p) * b := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : n = 1
  · subst n
    have hmem : (1 : ZMod p) ∈ factorialImage p := by
      apply Finset.mem_image.mpr
      refine ⟨1, Finset.mem_Ico.mpr ⟨by omega, hp.one_lt⟩, ?_⟩
      simp
    exact ⟨1, hmem, 1, hmem, one_ne_zero, by simp⟩
  · have hpred : 1 ≤ n - 1 := by omega
    have hpredlt : n - 1 < p := by omega
    have hsucc : n - 1 + 1 = n := by omega
    have hne : ((n - 1).factorial : ZMod p) ≠ 0 :=
      Erdos478.factorial_cast_ne_zero_of_lt_prime p (n - 1) hp hpredlt
    refine ⟨(n.factorial : ZMod p), ?_, ((n - 1).factorial : ZMod p), ?_, hne, ?_⟩
    · exact Finset.mem_image.mpr ⟨n, Finset.mem_Ico.mpr ⟨hn1, hnp⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨n - 1, Finset.mem_Ico.mpr ⟨hpred, hpredlt⟩, rfl⟩
    · conv_lhs => rw [← hsucc, Nat.factorial_succ]
      push_cast
      have hcast : ((n - 1 : ℕ) : ZMod p) + 1 = (n : ZMod p) := by
        have hc := congrArg (fun k : ℕ => (k : ZMod p)) hsucc
        simpa only [Nat.cast_add, Nat.cast_one] using hc
      rw [hcast]

/-- Every nonzero field element is a quotient of two factorial residues. -/
theorem factorial_quotient_surjective (p : ℕ) (hp : p.Prime) :
    ∀ z : ZMod p, z ≠ 0 →
      ∃ a ∈ factorialImage p, ∃ b ∈ factorialImage p, b ≠ 0 ∧ a = z * b := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  intro z hz
  have hval : 1 ≤ z.val := by
    have h0 : z.val ≠ 0 := by
      intro h
      apply hz
      have hc := ZMod.natCast_zmod_val z
      rw [h] at hc
      simpa using hc.symm
    omega
  obtain ⟨a, ha, b, hb, hb0, hab⟩ :=
    factorial_quotient_for_index p z.val hp hval z.val_lt
  refine ⟨a, ha, b, hb, hb0, ?_⟩
  simpa only [ZMod.natCast_zmod_val] using hab

/-- Counting ordered pairs proves `p - 1 ≤ |A_p|²`. -/
theorem prime_pred_le_factorialImage_sq (p : ℕ) (hp : p.Prime) :
    p - 1 ≤ (factorialImage p).card ^ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let Q : Finset (ZMod p) := ((factorialImage p) ×ˢ (factorialImage p)).image
    (fun ab => ab.1 / ab.2)
  have hsub : Finset.univ.erase (0 : ZMod p) ⊆ Q := by
    intro z hz
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := factorial_quotient_surjective p hp z hz0
    apply Finset.mem_image.mpr
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, (div_eq_iff hb0).2 hab⟩
  have hQ : Q.card ≤ (factorialImage p).card ^ 2 := by
    calc
      Q.card ≤ ((factorialImage p) ×ˢ (factorialImage p)).card := Finset.card_image_le
      _ = (factorialImage p).card ^ 2 := by simp [pow_two]
  have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    simp [ZMod.card]
  rw [← hcard]
  exact (Finset.card_le_card hsub).trans hQ


/-- Excluding the quotient 1 gives the sharper off-diagonal estimate. -/
theorem prime_sub_two_le_factorialImage_mul_pred (p : ℕ) (hp : p.Prime) :
    p - 2 ≤ (factorialImage p).card * ((factorialImage p).card - 1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let Q : Finset (ZMod p) := (factorialImage p).offDiag.image
    (fun ab => ab.1 / ab.2)
  have hsub : (Finset.univ.erase (0 : ZMod p)).erase 1 ⊆ Q := by
    intro z hz
    have hz1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := factorial_quotient_surjective p hp z hz0
    have hquot : a / b = z := (div_eq_iff hb0).2 hab
    have hne : a ≠ b := by
      intro heq
      have hq : a / b = 1 := by rw [heq]; exact div_self hb0
      exact hz1 (hquot.symm.trans hq)
    apply Finset.mem_image.mpr
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, hquot⟩
  have hQ : Q.card ≤ (factorialImage p).card * ((factorialImage p).card - 1) := by
    calc
      Q.card ≤ (factorialImage p).offDiag.card := Finset.card_image_le
      _ = (factorialImage p).card * (factorialImage p).card -
          (factorialImage p).card := Finset.offDiag_card _
      _ = (factorialImage p).card * ((factorialImage p).card - 1) := by
        simp [Nat.mul_sub_left_distrib]
  have hcard : ((Finset.univ.erase (0 : ZMod p)).erase 1).card = p - 2 := by
    have hmem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) := by simp
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, ZMod.card]
    omega
  rw [← hcard]
  exact (Finset.card_le_card hsub).trans hQ

/-- Field cardinality and the specification's natural remainder cardinality agree. -/
theorem factorialImage_card_eq_spec_image (p : ℕ) (hp : p.Prime) :
    (factorialImage p).card =
      ((Finset.Ico 1 p).image (fun n => n.factorial % p)).card := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Function.Injective (fun z : ZMod p => z.val) := by
    intro a b h
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) h
    simpa only [ZMod.natCast_zmod_val] using hc
  have himage : (factorialImage p).image (fun z : ZMod p => z.val) =
      (Finset.Ico 1 p).image (fun n => n.factorial % p) := by
    simp [factorialImage, Finset.image_image, Function.comp_def, ZMod.val_natCast]
  rw [← Finset.card_image_of_injective (factorialImage p) hinj, himage]

/-- The same square-root lower bound, exactly in the notation of the Spec. -/
theorem prime_pred_le_spec_factorial_image_sq (p : ℕ) (hp : p.Prime) :
    p - 1 ≤ (((Finset.Ico 1 p).image (fun n => n.factorial % p)).card) ^ 2 := by
  simpa only [factorialImage_card_eq_spec_image p hp] using
    prime_pred_le_factorialImage_sq p hp

/-- The off-diagonal quotient estimate in the exact notation of the Spec. -/
theorem prime_sub_two_le_spec_factorial_image_mul_pred (p : ℕ) (hp : p.Prime) :
    p - 2 ≤
      (((Finset.Ico 1 p).image (fun n => n.factorial % p)).card) *
        ((((Finset.Ico 1 p).image (fun n => n.factorial % p)).card) - 1) := by
  simpa only [factorialImage_card_eq_spec_image p hp] using
    prime_sub_two_le_factorialImage_mul_pred p hp

end Erdos478Definability
