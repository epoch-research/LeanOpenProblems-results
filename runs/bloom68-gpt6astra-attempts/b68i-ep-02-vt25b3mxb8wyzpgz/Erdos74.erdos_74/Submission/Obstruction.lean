import Submission.Reduction
import Submission.Profile

/-!
# A divergent obstruction to infinite chromatic number

The finite-prefix reduction supplies a slowly growing, monotone function
whose hereditary edge-bipartization bound forces three-colorability.
-/

namespace E74

open SimpleGraph Filter

universe u

/-- Package the finite-graph envelope for the abstract minimum-total argument. -/
noncomputable def graphProfile {V : Type u} [Finite V] (G : SimpleGraph V) :
    ProfileTheory.Profile where
  val := profile G
  total := tau G
  mono := profile_mono G
  bounded := profile_le_tau G
  attained := profile_attained G

/-- Profiles of finite graphs which cannot be colored with three colors. -/
def obstructedProfiles : Set ProfileTheory.Profile :=
  {p | ∃ H : FGraph.{u}, ¬ H.graph.Colorable 3 ∧ p = graphProfile H.graph}

/-- The required counterprofile works on finite graphs in any vertex universe. -/
theorem exists_obstruction :
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧
      ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
        (∀ n, profile H n ≤ f n) → H.Colorable 3 := by
  have hpos : ∀ p, p ∈ obstructedProfiles.{u} → 0 < p.total := by
    rintro p ⟨H, hH, rfl⟩
    exact positive_of_not_colorable3 H.graph hH
  have hred : ProfileTheory.PrefixReduction obstructedProfiles.{u} reductionBound := by
    rintro p ⟨G, hG, rfl⟩ s N hN hp
    obtain ⟨H, hH, ht, hprefix⟩ :=
      finite_prefix_reduction G.graph (tau G.graph) s N hG le_rfl hN hp
    exact ⟨graphProfile H.graph, ⟨H, hH, rfl⟩, ht, hprefix⟩
  obtain ⟨f, hmono, hf, hbad⟩ := ProfileTheory.divergent_obstruction hpos hred
  refine ⟨f, hmono, hf, ?_⟩
  intro W hW H hbound
  by_contra hH
  have hmem : graphProfile H ∈ obstructedProfiles.{u} :=
    ⟨⟨W, hW, H⟩, hH, rfl⟩
  obtain ⟨n, hn⟩ := hbad (graphProfile H) hmem
  exact (not_lt_of_ge (hbound n)) hn

end E74
