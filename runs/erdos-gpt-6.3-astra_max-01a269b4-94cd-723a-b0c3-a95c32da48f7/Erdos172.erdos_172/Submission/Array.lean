import Submission.Coupling
import Submission.ProductGrid
import Submission.Preserve

/-!
# The affine array induction

A pattern on each word of a bit cube is produced, not just one good tuple.
The scalars are common to all words; the remaining factors are affine on
the cube and coprime at distinct nodes. Enlarging the cube in the induction
hypothesis allows the internal grid labels and the CRT masks to be used as
bits of this same cube.
-/

namespace Erdos172.Tri
open Finset Function

/-- All bounds are fixed uniformly in the coloring and in the choice of
sufficiently divisible `D`. The bit levels indicate the first row where
each bit can enter the pattern. -/
theorem arrays (K : Type) [Fintype K] [Nonempty K] (n : ℕ) :
    ∀ (C : ℕ) (B : Type) [Fintype B] (l : B → ℕ), (∀ i, l i < n) →
    ∀ (L : ℕ), 0 < L → ∀ η : ℝ, 0 < η →
    ∃ H D₀ : ℕ, 0 < H ∧ 0 < D₀ ∧ ∀ D : ℕ, 0 < D → D₀ ∣ D → ∀ χ : ℤ → K,
      ∃ (k : ℕ → ℕ) (m : Cube.Word B → ℕ → ℕ),
        (∀ i < n, 0 < k i ∧ k i ≤ H) ∧ Cube.Family n L η l m ∧
        ∀ a, Good n C χ (pattern D k (m a)) := by
  induction n with
  | zero =>
    intro C B _ l hl L hL η hη
    refine ⟨1,1,one_pos,one_pos,fun _ _ _ _ ↦ ⟨fun _ ↦ 1,fun _ _ ↦ 1,?_,?_,?_⟩⟩
    · simp
    · constructor <;> simp
    · simp [Good]
  | succ n ih =>
    intro C B _ l hl L hL η hη
    -- The box and step bound are independent of every arithmetic choice.
    obtain ⟨box, hb, t, R, hR, ht, hgrid⟩ := product_grid n C K
    obtain ⟨E, iE, r, hr, L', hL', ε, hε, hc⟩ := Cube.couple n box hb B l hl L hL η hη
    -- Now the required coefficient budget for all the old rows is known.
    obtain ⟨H, D₁, hH, hD₁, hold⟩ := ih (C * (R^n)^(n+1)) E r hr L' hL' ε hε
    obtain ⟨D₂, hD₂, hw⟩ := hgrid L' H hL' hH
    refine ⟨H * R^n, D₁ * D₂, Nat.mul_pos hH (Nat.pow_pos hR), Nat.mul_pos hD₁ hD₂, ?_⟩
    intro D hD hdiv χ
    obtain ⟨k, m, hk, hm, hgood⟩ := hold D hD ((Nat.dvd_mul_right ..).trans hdiv) χ
    have htest := hw D hD ((Nat.dvd_mul_left ..).trans hdiv) k hk χ
    obtain ⟨p, _, g, q, hnew, hnext⟩ := hc m hm _ htest
    -- The same path `p` gives the same rescaling for every output word.
    exact ⟨update (grow k (t p)) n 1, fun a ↦ update (m (g a)) n (q a),
      grow_bound hH hR hk (ht p), hnew,
      fun a ↦ preserve hR (ht p) (hgood (g a)) (hnext a)⟩

/-- Forget the auxiliary words and use only unit coefficients. -/
theorem triangular (K : Type) [Fintype K] (χ : ℤ → K) (n : ℕ) :
    ∃ x : ℕ → ℤ, (∀ j < n, 0 < x j) ∧
      ∀ j < n, ∀ A ⊆ range j, ∀ T : Finset (Finset ℕ),
        (∀ B ∈ T, B ⊆ range j ∧ A.card + 2 ≤ B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a < b) →
        χ (x j * (∏ a ∈ A, x a) + ∑ B ∈ T, ∏ b ∈ B, x b) = χ (x j * (∏ a ∈ A, x a)) := by
  let _ : Nonempty K := ⟨χ 0⟩
  obtain ⟨H, D, _, hD, h⟩ := arrays K n 1 Empty Empty.elim (fun i ↦ i.elim) 1 one_pos 1 one_pos
  obtain ⟨k, m, hk, hm, hg⟩ := h D hD (dvd_refl _) χ
  let a : Cube.Word Empty := Empty.elim
  refine ⟨pattern D k (m a), ?_, ?_⟩
  · intro j hj
    have hrun : 0 < run (m a) j := by
      refine prod_pos fun i hi ↦ Nat.zero_lt_one.trans (hm.clean a i ?_).1
      exact (mem_range.mp hi).trans_le hj
    have hkj := (hk j hj).1
    unfold pattern
    positivity
  · intro j hj A hA T hT
    have he := hg a j hj A hA 1 one_pos le_rfl T hT (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
    simpa only [coeff, Nat.cast_one, one_mul, mul_comm] using he

end Erdos172.Tri
