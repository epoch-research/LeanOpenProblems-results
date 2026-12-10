import Submission.Reduction

/-!
# A high-richness tail estimate for Erdős problem 104

The number of circles containing at least `k` input points is at most the pair budget
`2 * choose n 2 / choose k 2`. Consequently, the desired little-o bound is equivalent to
its restriction, for each fixed `k`, to qualifying circles containing fewer than `k`
input points. This is only a counting reduction: it does not assert a bounded-complexity
semialgebraic description of a truncated incidence relation.
-/

open Filter EuclideanGeometry

namespace Erdos104Aux

/-- Qualifying circles containing at least `k` input points. -/
def richQualifying (P : Finset E) (k : ℕ) : Set (Sphere E) :=
  {s ∈ qualifying P | k ≤ {p ∈ (P : Set E) | p ∈ s}.ncard}

/-- Qualifying circles containing fewer than `k` input points. -/
def lowQualifying (P : Finset E) (k : ℕ) : Set (Sphere E) :=
  qualifying P \ richQualifying P k

lemma richQualifying_subset (P : Finset E) (k : ℕ) :
    richQualifying P k ⊆ qualifying P := fun _ h => h.1

lemma lowQualifying_subset (P : Finset E) (k : ℕ) :
    lowQualifying P k ⊆ qualifying P := fun _ h => h.1

lemma richQualifying_finite (P : Finset E) (k : ℕ) :
    (richQualifying P k).Finite :=
  (qualifying_finite P).subset (richQualifying_subset P k)

lemma lowQualifying_finite (P : Finset E) (k : ℕ) :
    (lowQualifying P k).Finite :=
  (qualifying_finite P).subset (lowQualifying_subset P k)

/-- The same circle/pair double count applies at every richness threshold. -/
lemma richQualifying_ncard_mul_choose_le (P : Finset E) (k : ℕ) :
    (richQualifying P k).ncard * k.choose 2 ≤ P.card.choose 2 * 2 := by
  classical
  let r : Sphere E → Finset E → Prop := fun s q => ∀ p ∈ q, p ∈ s
  rw [Set.ncard_eq_toFinset_card _ (richQualifying_finite P k),
    ← Finset.card_powersetCard]
  apply Finset.card_mul_le_card_mul r
  · intro s hs
    have hs' : s ∈ richQualifying P k :=
      ((richQualifying_finite P k).mem_toFinset).mp hs
    let T := P.filter (fun p => p ∈ s)
    have hT : k ≤ T.card := by
      simpa only [T, ← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_coe] using hs'.2
    have hsub : T.powersetCard 2 ⊆ (P.powersetCard 2).bipartiteAbove r s := by
      intro q hq
      obtain ⟨hqT, hq2⟩ := Finset.mem_powersetCard.mp hq
      refine (Finset.mem_bipartiteAbove r).mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hqT.trans (Finset.filter_subset _ _), hq2⟩, ?_⟩
      intro p hp
      exact (Finset.mem_filter.mp (hqT hp)).2
    calc
      k.choose 2 ≤ T.card.choose 2 := Nat.choose_le_choose 2 hT
      _ = (T.powersetCard 2).card := (Finset.card_powersetCard _ _).symm
      _ ≤ ((P.powersetCard 2).bipartiteAbove r s).card := Finset.card_le_card hsub
  · intro q hq
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
    apply card_unit_spheres_through_pair_le_two _ a b hab
    intro s hs
    obtain ⟨hs, hsq⟩ := (Finset.mem_bipartiteBelow r).mp hs
    exact ⟨(((richQualifying_finite P k).mem_toFinset).mp hs).1.1,
      hsq a (by simp), hsq b (by simp)⟩

/-- The low- and high-richness parts partition the finite qualifying family. -/
lemma qualifying_ncard_eq_low_add_rich (P : Finset E) (k : ℕ) :
    (qualifying P).ncard = (lowQualifying P k).ncard + (richQualifying P k).ncard := by
  exact (Set.ncard_sdiff_add_ncard_of_subset (richQualifying_subset P k)
    (qualifying_finite P)).symm

/-- A real-valued version with a simpler quadratic numerator. -/
lemma richQualifying_mul_choose_le_square (P : Finset E) (k : ℕ) :
    ((richQualifying P k).ncard : ℝ) * (k.choose 2 : ℝ) ≤ (P.card : ℝ) ^ 2 := by
  have h : ((richQualifying P k).ncard : ℝ) * (k.choose 2 : ℝ) ≤
      (P.card.choose 2 : ℝ) * 2 := by
    exact_mod_cast richQualifying_ncard_mul_choose_le P k
  apply h.trans
  rw [Nat.cast_choose_two]
  have hn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  nlinarith

/-- Choosing a large fixed threshold makes the high-richness tail arbitrarily small. -/
lemma richQualifying_uniform_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ P : Finset E,
      ((richQualifying P k).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  let k := m + 3
  have hk : (3 : ℝ) ≤ k := by
    exact_mod_cast (show 3 ≤ k by dsimp [k]; omega)
  have hm' : 1 / ε < (k : ℝ) := by
    dsimp [k]
    push_cast
    linarith
  have hchoose : (k : ℝ) ≤ (k.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith
  have hprod : 1 ≤ ε * (k.choose 2 : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hm'
    nlinarith
  refine ⟨k, by dsimp [k]; omega, fun P => ?_⟩
  have ht := richQualifying_mul_choose_le_square P k
  have hc : 0 ≤ ((richQualifying P k).ncard : ℝ) := Nat.cast_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left hprod hc
  have h₂ := mul_le_mul_of_nonneg_left ht (le_of_lt hε)
  nlinarith

/-- It suffices to prove the uniform little-o estimate for every fixed upper
richness threshold. The threshold may depend on the desired error tolerance. -/
theorem maximum_isLittleO_iff_low_richness :
    ((fun n : ℕ => ((sSup (counts n) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset E, N ≤ P.card →
      ((lowQualifying P k).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  rw [maximum_isLittleO_iff_uniform]
  constructor
  · intro h k ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun P hP => ?_⟩
    have hle : (lowQualifying P k).ncard ≤ (qualifying P).ncard :=
      Set.ncard_le_ncard (lowQualifying_subset P k) (qualifying_finite P)
    exact (Nat.cast_le.mpr hle).trans (hN P hP)
  · intro h ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    obtain ⟨k, _, hk⟩ := richQualifying_uniform_tail (ε / 2) hhalf
    obtain ⟨N, hN⟩ := h k (ε / 2) hhalf
    refine ⟨N, fun P hP => ?_⟩
    have hl := hN P hP
    have hr := hk P
    rw [qualifying_ncard_eq_low_add_rich P k, Nat.cast_add]
    linarith

end Erdos104Aux
