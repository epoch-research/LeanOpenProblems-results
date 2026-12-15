import Submission.Erdos39Compactness

/-! A tiny finite example showing that separately optimal endpoint counts
need not be simultaneously attainable by a single Sidon set. -/

namespace Erdos39Compact

def finitelySidon (F : Finset ℕ) : Prop :=
  ∀ i₁ ∈ F, ∀ j₁ ∈ F, ∀ i₂ ∈ F, ∀ j₂ ∈ F,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

instance (F : Finset ℕ) : Decidable (finitelySidon F) := by
  unfold finitelySidon
  infer_instance

theorem finitelySidon_iff (F : Finset ℕ) : finitelySidon F ↔ IsSidon (F : Set ℕ) := Iff.rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem no_simultaneous_prefix_optima (F : Finset ℕ)
    (hF : F ⊆ Finset.Icc 1 7) (hSid : IsSidon (F : Set ℕ)) :
    ¬ (3 ≤ windowCount F 4 ∧ 4 ≤ windowCount F 7) := by
  have hcheck : ∀ F ∈ (Finset.Icc 1 7).powerset,
      3 ≤ windowCount F 4 → 4 ≤ windowCount F 7 → ¬ finitelySidon F := by
    decide
  rintro ⟨h4, h7⟩
  exact hcheck F (Finset.mem_powerset.mpr hF) h4 h7 ((finitelySidon_iff F).2 hSid)

/-- Three is the optimal Sidon count in `[1,4]`. -/
theorem optimum_four :
    (∃ F : Finset ℕ, F ⊆ Finset.Icc 1 4 ∧ IsSidon (F : Set ℕ) ∧
      windowCount F 4 = 3) ∧
    (∀ F : Finset ℕ, F ⊆ Finset.Icc 1 4 → IsSidon (F : Set ℕ) →
      windowCount F 4 ≤ 3) := by
  constructor
  · refine ⟨{1, 2, 4}, ?_, ?_, ?_⟩
    · decide
    · apply (finitelySidon_iff _).1
      decide
    · decide
  · intro F hF hSid
    have hcheck : ∀ F ∈ (Finset.Icc 1 4).powerset,
        finitelySidon F → windowCount F 4 ≤ 3 := by decide
    exact hcheck F (Finset.mem_powerset.mpr hF) ((finitelySidon_iff F).2 hSid)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Four is the optimal Sidon count in `[1,7]`. -/
theorem optimum_seven :
    (∃ F : Finset ℕ, F ⊆ Finset.Icc 1 7 ∧ IsSidon (F : Set ℕ) ∧
      windowCount F 7 = 4) ∧
    (∀ F : Finset ℕ, F ⊆ Finset.Icc 1 7 → IsSidon (F : Set ℕ) →
      windowCount F 7 ≤ 4) := by
  constructor
  · refine ⟨{1, 2, 5, 7}, ?_, ?_, ?_⟩
    · decide
    · apply (finitelySidon_iff _).1
      decide
    · decide
  · intro F hF hSid
    have hcheck : ∀ F ∈ (Finset.Icc 1 7).powerset,
        finitelySidon F → windowCount F 7 ≤ 4 := by decide
    exact hcheck F (Finset.mem_powerset.mpr hF) ((finitelySidon_iff F).2 hSid)

/-- In particular, no finite-horizon envelope can demand both endpoint
optima.  This does not rule out a sparser near-square-root envelope. -/
theorem incompatible_envelope (b : ℕ → ℕ) (h4 : 3 ≤ b 4) (h7 : 4 ≤ b 7) :
    ¬ (∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 H ∧ IsSidon (F : Set ℕ) ∧
      ∀ N ≤ H, b N ≤ windowCount F N) := by
  intro h
  obtain ⟨F, hF, hSid, hcount⟩ := h 7
  exact no_simultaneous_prefix_optima F hF hSid
    ⟨h4.trans (hcount 4 (by decide)), h7.trans (hcount 7 (by decide))⟩

/-- The largest cardinality of a Sidon subset of `[1,N]`. -/
def optimalCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter finitelySidon).sup Finset.card

/-- Every finite Sidon set inside the interval is bounded by `optimalCount`. -/
theorem card_le_optimalCount {N : ℕ} (F : Finset ℕ)
    (hF : F ⊆ Finset.Icc 1 N) (hSid : IsSidon (F : Set ℕ)) :
    F.card ≤ optimalCount N := by
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF, (finitelySidon_iff F).2 hSid⟩

/-- At every single cutoff, the optimal cardinality is actually attained. -/
theorem exists_optimalCount (N : ℕ) :
    ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 N ∧ IsSidon (F : Set ℕ) ∧
      F.card = optimalCount N := by
  let candidates := (Finset.Icc 1 N).powerset.filter finitelySidon
  have hempty : ∅ ∈ candidates := by
    simp [candidates, finitelySidon]
  obtain ⟨F, hF, hcard⟩ := Finset.exists_mem_eq_sup candidates ⟨∅, hempty⟩ Finset.card
  have hmem := Finset.mem_filter.mp hF
  refine ⟨F, Finset.mem_powerset.mp hmem.1, (finitelySidon_iff F).1 hmem.2, ?_⟩
  exact hcard.symm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem optimalCount_four : optimalCount 4 = 3 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem optimalCount_seven : optimalCount 7 = 4 := by decide

/-- Choosing the maximum achievable count independently at each cutoff
cannot furnish a common finite-horizon envelope. -/
theorem pointwise_optima_not_envelope :
    ¬ (∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 H ∧ IsSidon (F : Set ℕ) ∧
      ∀ N ≤ H, optimalCount N ≤ windowCount F N) := by
  apply incompatible_envelope optimalCount
  · rw [optimalCount_four]
  · rw [optimalCount_seven]

/-- Even though each pointwise optimum is attained, no single finite
Sidon set attains all pointwise optima up to every horizon. -/
theorem endpoint_optima_are_not_a_common_envelope :
    (∀ N, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 N ∧ IsSidon (F : Set ℕ) ∧
      windowCount F N = optimalCount N) ∧
    ¬ (∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 H ∧ IsSidon (F : Set ℕ) ∧
      ∀ N ≤ H, optimalCount N ≤ windowCount F N) := by
  refine ⟨?_, pointwise_optima_not_envelope⟩
  intro N
  obtain ⟨F, hF, hSid, hcard⟩ := exists_optimalCount N
  refine ⟨F, hF, hSid, ?_⟩
  simpa [windowCount, Finset.inter_eq_right.mpr hF] using hcard

/-- No infinite or finite Sidon set can attain all endpoint optima. -/
theorem no_sidon_set_realizes_every_pointwise_optimum :
    ¬ (∃ A : Set ℕ, IsSidon A ∧
      ∀ N, optimalCount N ≤ (Set.Icc 1 N ∩ A).ncard) := by
  rw [← finite_envelope_iff]
  exact pointwise_optima_not_envelope




end Erdos39Compact
