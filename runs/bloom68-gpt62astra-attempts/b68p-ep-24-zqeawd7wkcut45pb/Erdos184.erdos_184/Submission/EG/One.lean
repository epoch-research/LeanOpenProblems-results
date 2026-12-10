import Submission.EG.Contracts

namespace EG

/-- Compression of the edges crossing from `L` to a single core `B`, with an
arbitrary graph away from `B` supplied later to the lift. `cost` pays cycles
already made from paired contacts; `proxies` bounds vertices replacing `B`. -/
def Simulation (B L : VSet) (E F : Edges) (proxies cost left : ℝ) : Prop :=
  ∃ (P : VSet) (J : Edges), P ⊆ B ∧ Across L P J ∧ J.card ≤ F.card ∧
    (P.card : ℝ) ≤ proxies ∧ ∀ (T : VSet) (W : Edges), Disjoint T B → On T W →
    ∀ b : ℝ, Cover (W ∪ J) b → ∃ U ⊆ E,
      Expands (E \ U) B left ∧ Cover ((W ∪ F) ∪ U) (b+cost)

/-- The general-purpose contact-pairing lemma with explicit load parameters. -/
def HasPairReduction : Prop :=
  ∀ (B L Z : VSet) (E F : Edges) (h : ℝ) (s m D mid len : ℕ), Disjoint L B →
  B.card ≤ s → On B E → Expands E B h → Across L B F → F.card ≤ m → 0 < D →
  (∀ v ∈ B \ Z, (nbr F v L).card ≤ D) → (∀ x ∈ L, (nbr F x B).card ≤ mid) →
  Route.Budget h s m D D 0 len →
  ∃ F₁ ⊆ F, (∀ x ∈ L, (nbr F₁ x (B \ Z)).card ≤ 1) ∧
    ∃ U ⊆ E, Expands (E \ U) B (3*h/4) ∧
      Cover ((F \ F₁) ∪ U) (10*((D:ℝ)+mid+(m:ℝ)/D+1))

/-- Unpaired contacts can be relabelled at a single aggregate proxy, preserving
arbitrary exterior partitions one piece at a time. -/
def HasProxyLift : Prop :=
  ∀ (B L Z : VSet) (E F : Edges) (h : ℝ) (s m D len : ℕ), Disjoint L B →
  B.card ≤ s → Z ⊆ B → On B E → Expands E B h → Across L B F → F.card ≤ m →
  (∀ v ∈ B \ Z, (nbr F v L).card ≤ D) → (∀ x ∈ L, (nbr F x (B \ Z)).card ≤ 1) →
  Route.Budget h s m D 1 Z.card len →
  Simulation B L E F (Z.card+1) 0 (3*h/4)

/-- Raw bounds consumed by both the stop-case compressor and dense block cleanup. -/
def HasCompression : Prop :=
  ∀ (B L : VSet) (E F : Edges) (h : ℝ) (s m D mid len : ℕ), Disjoint L B →
  B.card ≤ s → On B E → Expands E B h → Across L B F → F.card ≤ m → 0 < D →
  (∀ x ∈ L, (nbr F x B).card ≤ mid) → Route.Budget h s m D D 0 len →
  Route.Budget (3*h/4) s m D 1 (m / D) len →
  Simulation B L E F ((m:ℝ)/D+1) (10*((D:ℝ)+mid+(m:ℝ)/D+1)) (h/2)

end EG
