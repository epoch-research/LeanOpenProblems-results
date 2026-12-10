import Submission.Cover
import Submission.Witness

/-! # The finite positive-integer cardinality reduction -/

namespace Erdos126

theorem positive_card_bound (A S : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hpr : ∀ p ∈ S, p.Prime)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    (hoff : ∀ D : ℕ, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ht a b ≤ D →
      ∑ p ∈ S, kernel p (Nat.log p D) a b * Real.log p ≤ 0) :
    A.card ≤ 289 + 289*S.card^3 := by
  classical
  have h := card_le_of_far A hpos (4*S.card^3) (by
    intro D hbdd hD x hx
    apply far_card_of_prime_witness _ S (fun p => Nat.log p D) D x (by omega) (hpos _ hx).ne'
      (fun y hy => (hpos _ (Finset.mem_filter.mp hy).1).ne') hpr (fun _ _ => log_layer_le (by omega))
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).1
      have hb' := (Finset.mem_filter.mp hb).1
      exact hoff _ a ha' b hb' hab (hbdd a ha' b hb')
    · intro y hy
      obtain ⟨hy,hfar⟩ := Finset.mem_filter.mp hy
      have hxy : x ≠ y := by
        rintro rfl
        have hxx : ht x x = 2 := by
          have h := ht_mul_gcd x x
          rw [Nat.gcd_self, ← two_mul] at h
          exact Nat.eq_of_mul_eq_mul_right (hpos _ hx) h
        rw [hxx] at hfar
        omega
      exact far_prime_witness hpr (hpos _ hx) (hpos _ hy) (hs _ hx _ hy hxy) hD (hbdd x hx y hy) hfar)
  omega

end Erdos126
