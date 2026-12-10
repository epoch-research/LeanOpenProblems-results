import Submission.NonFano.NFRowNormalize

/-! Almost-associativity, as a bound on the sum of distances from each
product of translations to the translation indexed by its product label. -/
namespace NonFano.RowReduction
open Finset

variable {N k : ℕ}

noncomputable def prodErr (F : Fin N → Perm N) (a b : Fin N) :=
  hdist (F a * F b) (F (F a b))

lemma assoc_bound (A : Named N k) : k * (∑ a, ∑ b, prodErr A.tr a b) ≤ 27*N^3 := by
  let F := A.tr
  let swap (a b : Fin N) := miss (F a b = F b a)
  let C := ∑ b, ∑ c, swap b c
  -- a(bc) = a(cb) = c(ab) = (ab)c, except on the three indicated tests.
  have pt (a b c : Fin N) : miss (F a (F b c) = F (F a b) c) ≤
      swap b c + clash (F a) (F c) b + swap (F a b) c := by
    apply miss_three
    intro h₁ h₂ h₃
    exact ((congrArg (F a) h₁).trans h₂).trans h₃.symm
  have h₁ (a : Fin N) : (∑ b, ∑ c, clash (F a) (F c) b) = ∑ c, ∑ b, clash (F a) (F c) b := sum_comm
  have h₂ (a : Fin N) : (∑ b, ∑ c, swap (F a b) c) = C :=
    Equiv.sum_comp (F a) (fun d => ∑ c, swap d c)
  calc
    _ ≤ k * (∑ a, ∑ b, ∑ c, (swap b c + clash (F a) (F c) b + swap (F a b) c)) := by
      simp only [prodErr, hd_sum]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => pt a b c)
    _ = (k*C)*N + k*(∑ a, ∑ c, ∑ b, clash (F a) (F c) b) + (k*C)*N := by
      simp only [sum_add_distrib, h₁, h₂]
      change k * ((∑ _ : Fin N, C) + _ + ∑ _ : Fin N, C) = _
      simp; ring
    _ ≤ (12*N^2)*N + 3*N^3 + (12*N^2)*N :=
      add_le_add (add_le_add (Nat.mul_le_mul_right N A.swaps) A.clashes) (Nat.mul_le_mul_right N A.swaps)
    _ = _ := by ring

end NonFano.RowReduction
