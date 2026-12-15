import Submission.DensificationCounting

/-!
# Rectangular edge bounds from square blocks

A deterministic block decomposition transfers an upper bound for every block
of at most `k` vertices on one side to a bound for an arbitrarily long side.
This replaces a random-sampling argument and works for an arbitrary relation.
-/

open Finset
open scoped BigOperators Classical

namespace E571DensificationRectangular

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
variable (R : X → Y → Prop) [DecidableRel R]

/-- If every block of at most `k` vertices of `B` contributes at most `K`
edges, the entire rectangle contributes at most `K (|B|+k)/k`. -/
theorem block_bound (A : Finset X) (k : ℕ) (hk : 0 < k) (K : ℝ) (hK : 0 ≤ K)
    (B : Finset Y)
    (hblock : ∀ T ⊆ B, T.card ≤ k → (#(Rel.interedges R A T) : ℝ) ≤ K) :
    (k : ℝ) * (#(Rel.interedges R A B) : ℝ) ≤ K * ((B.card : ℝ) + k) := by
  classical
  have aux : ∀ n : ℕ, ∀ B : Finset Y, B.card = n →
      (∀ T ⊆ B, T.card ≤ k → (#(Rel.interedges R A T) : ℝ) ≤ K) →
      (k : ℝ) * (#(Rel.interedges R A B) : ℝ) ≤ K * ((B.card : ℝ) + k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B hBn hB
      by_cases hsmall : B.card ≤ k
      · have h := hB B (Finset.Subset.rfl) hsmall
        have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have hbR : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
        have h1 := mul_le_mul_of_nonneg_left h hkR
        have h2 := mul_nonneg hK hbR
        nlinarith
      · have hbig : k < B.card := Nat.lt_of_not_ge hsmall
        obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hbig)
        let B' := B \ T
        have hcard : B'.card + k = B.card := by
          dsimp [B']
          rw [Finset.card_sdiff_of_subset hTB, hTcard]
          omega
        have hlt : B'.card < n := by omega
        have hB' : ∀ S ⊆ B', S.card ≤ k → (#(Rel.interedges R A S) : ℝ) ≤ K := by
          intro S hSB' hS
          apply hB S (hSB'.trans ?_) hS
          exact Finset.sdiff_subset
        have hrec := ih B'.card hlt B' rfl hB'
        have hT := hB T hTB (by omega)
        have hdisj : Disjoint (Rel.interedges R A T) (Rel.interedges R A B') :=
          Rel.interedges_disjoint_right R A (Finset.disjoint_sdiff)
        have hunion : Rel.interedges R A T ∪ Rel.interedges R A B' =
            Rel.interedges R A B := by
          ext ⟨x,y⟩
          simp only [Finset.mem_union, Rel.mk_mem_interedges_iff, B', Finset.mem_sdiff]
          constructor
          · rintro (⟨hx, hy, hr⟩ | ⟨hx, ⟨hy, _⟩, hr⟩)
            · exact ⟨hx, hTB hy, hr⟩
            · exact ⟨hx, hy, hr⟩
          · rintro ⟨hx, hy, hr⟩
            by_cases ht : y ∈ T
            · exact Or.inl ⟨hx, ht, hr⟩
            · exact Or.inr ⟨hx, ⟨hy, ht⟩, hr⟩
        have hsplit : #(Rel.interedges R A T) + #(Rel.interedges R A B') =
            #(Rel.interedges R A B) := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hsplitR : (#(Rel.interedges R A T) : ℝ) + #(Rel.interedges R A B') =
            #(Rel.interedges R A B) := by exact_mod_cast hsplit
        have hcardR : (B'.card : ℝ) + k = B.card := by exact_mod_cast hcard
        have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hT hkR
        rw [← hsplitR]
        nlinarith
  exact aux B.card B rfl hblock

/-- When the long side has at least `k` vertices, the preceding estimate is
a density bound with coefficient `2K/k`. -/
theorem block_bound_large (A : Finset X) (k : ℕ) (hk : 0 < k)
    (K : ℝ) (hK : 0 ≤ K) (B : Finset Y) (hB : k ≤ B.card)
    (hblock : ∀ T ⊆ B, T.card ≤ k → (#(Rel.interedges R A T) : ℝ) ≤ K) :
    (k : ℝ) * (#(Rel.interedges R A B) : ℝ) ≤ 2*K*B.card := by
  have h := block_bound R A k hk K hK B hblock
  have hBk : (k : ℝ) ≤ B.card := by exact_mod_cast hB
  have h' := mul_le_mul_of_nonneg_left hBk hK
  nlinarith

end E571DensificationRectangular
