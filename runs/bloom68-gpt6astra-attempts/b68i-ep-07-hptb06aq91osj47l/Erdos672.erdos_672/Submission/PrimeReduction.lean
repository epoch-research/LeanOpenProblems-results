import Submission.ProgressionCore

/-!
# Indexed progressions and prime-exponent reductions

These elementary equivalences do not exclude any prime-exponent case.
-/

set_option autoImplicit false

namespace Erdos672

lemma ap_image_card {k n d : ℕ} (hd : 0 < d) :
    ((Finset.range k).image (fun i => n + i * d)).card = k := by
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)

lemma ap_image_isAP {k n d : ℕ} (hd : 0 < d) :
    Set.IsAPOfLengthWith ((Finset.range k).image (fun i => n + i * d)) k n d := by
  constructor
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, ap_image_card hd]
  · ext x
    simp

/-- A perfect power with exponent greater than one is a prime-exponent power. -/
lemma power_eq_has_prime_exponent {N q l : ℕ} (hl : 1 < l) (h : N = q ^ l) :
    ∃ p r : ℕ, p.Prime ∧ p ∣ l ∧ N = r ^ p := by
  obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  obtain ⟨m, hm⟩ := hpl
  refine ⟨p, q ^ m, hp, ⟨m, hm⟩, ?_⟩
  rw [← pow_mul, Nat.mul_comm m p, ← hm]
  exact h

end Erdos672
