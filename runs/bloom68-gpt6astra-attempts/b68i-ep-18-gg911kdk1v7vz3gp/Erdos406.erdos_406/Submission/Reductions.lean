import Mathlib

/- Elementary reductions for the weak Erdős ternary-powers conjecture. -/
namespace Erdos406

def solutions : Set ℕ := {n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1]}
def exponents : Set ℕ := {k | Nat.digits 3 (2 ^ k) ⊆ [0, 1]}

theorem digits01_iff_no_two (n : ℕ) :
    Nat.digits 3 n ⊆ [0, 1] ↔ 2 ∉ Nat.digits 3 n := by
  constructor
  · intro h htwo
    have := h htwo
    simp at this
  · intro h d hd
    have hlt : d < 3 := Nat.digits_lt_base (by decide) hd
    have hne : d ≠ 2 := by
      intro heq
      exact h (heq ▸ hd)
    simp only [List.mem_cons]
    omega

theorem solutions_eq_image : solutions = (fun k : ℕ => 2 ^ k) '' exponents := by
  ext n
  constructor
  · rintro ⟨⟨k, rfl⟩, hd⟩
    exact ⟨k, hd, rfl⟩
  · rintro ⟨k, hd, rfl⟩
    exact ⟨⟨k, rfl⟩, hd⟩

theorem solutions_finite_iff_exponents_finite : solutions.Finite ↔ exponents.Finite := by
  rw [solutions_eq_image]
  have hinj : Function.Injective (fun k : ℕ => 2 ^ k) :=
    (show StrictMono (fun k : ℕ => 2 ^ k) from
      fun _ _ h => Nat.pow_lt_pow_right (by decide) h).injective
  exact Set.finite_image_iff hinj.injOn

theorem finite_iff_cutoff :
    solutions.Finite ↔ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 ∈ Nat.digits 3 (2 ^ k) := by
  rw [solutions_finite_iff_exponents_finite]
  constructor
  · intro h
    obtain ⟨B, hB⟩ := h.bddAbove
    refine ⟨B + 1, ?_⟩
    intro k hk
    by_contra hnot
    have hkE : k ∈ exponents := (digits01_iff_no_two (2 ^ k)).mpr hnot
    have hle : k ≤ B := hB hkE
    omega
  · rintro ⟨K, hK⟩
    apply (Set.finite_Iio K).subset
    intro k hk
    change k < K
    by_contra hnot
    have htwo := hK k (by omega)
    exact (digits01_iff_no_two (2 ^ k)).mp hk htwo

example : Nat.digits 3 1 = [1] := by decide
example : Nat.digits 3 4 = [1, 1] := by decide
example : Nat.digits 3 256 = [1, 1, 1, 0, 0, 1] := by decide

end Erdos406
