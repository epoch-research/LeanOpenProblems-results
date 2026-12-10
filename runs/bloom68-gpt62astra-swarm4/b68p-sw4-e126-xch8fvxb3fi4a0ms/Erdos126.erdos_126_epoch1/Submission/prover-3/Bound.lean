import Submission.Offdiag
import Submission.Cover
import Submission.Witness
import Submission.Finish

/-! # A polynomial bound in the number of prime divisors of off-diagonal sums -/

namespace Erdos126

private theorem card_poly_pos (B S : Finset ℕ) (hp : ∀ b ∈ B, 0 < b) (hS : ∀ p ∈ S, p.Prime)
    (hs : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ S) :
    B.card ≤ 289 + 289*S.card^3 := by
  have h := card_le_of_far B hp (4*S.card^3) (by
    intro D hmax hD x hx
    let F := B.filter fun y => D ≤ ht x y * ht x y
    have hF : F ⊆ B := Finset.filter_subset _ _
    have hxx : ht x x = 2 := by simp [ht, ← two_mul, Nat.mul_div_cancel _ (hp x hx)]
    exact far_card_of_prime_witness F S (fun p => Nat.log p D) D x (by omega) (hp x hx).ne'
      (fun y hy => (hp y (hF hy)).ne') hS (fun p hp' => cut_valid D p (by omega) (hS p hp'))
      (fun a ha b hb hab => offDiag_le S hS (hp a (hF ha)) (hp b (hF hb)) hab
        (hs a (hF ha) b (hF hb) hab) (hmax a (hF ha) b (hF hb))) (by
        intro y hy
        obtain ⟨hy, hyfar⟩ := Finset.mem_filter.mp hy
        have hxy : x ≠ y := by rintro rfl; simp [hxx] at hyfar; omega
        exact far_prime_witness hS (hp x hx) (hp y hy) (hs x hx y hy hxy) hD
          (hmax x hx y hy) hyfar))
  omega

theorem card_poly (A : Finset ℕ) : A.card ≤ 290 + 290 *
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a+b)).primeFactors.card^3 :=
  bound_all_of_pos 289 card_poly_pos A

end Erdos126
