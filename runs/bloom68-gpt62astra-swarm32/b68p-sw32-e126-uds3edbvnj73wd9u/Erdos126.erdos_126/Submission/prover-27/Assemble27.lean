import FormalConjecturesUtil

/-! A covering bound for large prime-weight clusters. -/
namespace Erdos126

/-- Combine a small set of anchors, a large-prime witness, and bounds on the fibres. -/
theorem assemble27 {A S P : Finset ℕ} {H : ℝ} {K : ℕ} (hH : 0 < H) (hK : 0 < K)
    (W : ℕ → ℕ → ℕ → ℝ)
    (hfar : ∀ b ∈ A, b ∉ P → ∃ a ∈ P, ∃ p ∈ S, H ≤ (K:ℝ) * W p a b)
    (hcluster : ∀ a ∈ P, ∀ p ∈ S, ∀ B ⊆ A, ∀ T : ℝ, 0 < T →
      (∀ b ∈ B, T ≤ W p a b) → (B.card:ℝ) * T ≤ T + (S.card:ℝ) * H) :
    A.card ≤ P.card + (P.card * S.card) * (1 + K * S.card) := by
  classical
  let T : ℝ := H / K
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  have hT : 0 < T := div_pos hH hK'
  let F (u : ℕ × ℕ) : Finset ℕ := A.filter fun b => T ≤ W u.2 u.1 b
  have hcard (u : ℕ × ℕ) (hu : u ∈ P ×ˢ S) : (F u).card ≤ 1 + K * S.card := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hu
    have hh := hcluster u.1 h₁ u.2 h₂ (F u) (Finset.filter_subset _ _) T hT
        fun b hb => (Finset.mem_filter.mp hb).2
    have hKT : (K:ℝ) * T = H := by dsimp [T]; field_simp
    have hr : ((F u).card:ℝ) ≤ 1 + (K:ℝ)*S.card := by
      apply le_of_mul_le_mul_right (a := T) _ hT
      calc
        _ ≤ T + S.card*H := hh
        _ = _ := by rw [← hKT]; ring
    exact_mod_cast hr
  have hsub : A ⊆ P ∪ (P ×ˢ S).biUnion F := by
    intro b hb
    by_cases hbP : b ∈ P
    · exact Finset.mem_union_left _ hbP
    obtain ⟨a,ha,p,hp,hw⟩ := hfar b hb hbP
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a,p),Finset.mem_product.mpr ⟨ha,hp⟩,
        Finset.mem_filter.mpr ⟨hb, ?_⟩⟩)
    exact (div_le_iff₀ hK').mpr (by simpa [mul_comm] using hw)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  simpa only [Finset.card_product] using Nat.add_le_add_left
    (Finset.card_biUnion_le_card_mul _ F _ hcard) P.card

/-- Convenient single-polynomial upper bound for the real-height normalization. -/
theorem poly27 (N s : ℕ) (h : N ≤ (s+2) + ((s+2)*s)*(1+4*(s+2)^2*s)) :
    N+1 ≤ 200 * (s+1)^5 := by
  apply (Nat.add_le_add_right h 1).trans
  ring_nf
  omega

end Erdos126
