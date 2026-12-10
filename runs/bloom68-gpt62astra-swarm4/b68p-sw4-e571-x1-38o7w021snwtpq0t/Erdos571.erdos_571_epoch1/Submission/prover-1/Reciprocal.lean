import Submission.Lower
import Submission.AllRatPatterns
import Submission.KST

/-!
# Turán exponents of complete bipartite graphs

Root the leaves of a star. Its power with `t` copies has one vertex per leaf and
one center per copy; this gives exactly the complete bipartite graph `K s t`.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos571
namespace Pattern

/-- The `s` edges of a star are labelled by its `s` rooted leaves. -/
def rootedStar (s : ℕ) : Pattern (Fin s) Unit (Fin s) where
  endpt e j := if j then .inr () else .inl e

theorem rootedStar_balanced (s : ℕ) : (rootedStar s).Balanced := by
  apply balanced_of_allocation _ (Equiv.prodComm _ _).toEmbedding
  rintro ⟨⟩ e
  exact ⟨true, rfl⟩

theorem rootedStar_simpleEdges (s : ℕ) : (rootedStar s).SimpleEdges := by
  intro o e f hef
  have h₀ := congrFun hef false
  have h₁ := congrFun hef true
  cases he : o e <;> cases hf : o f <;> simp [flip, he, hf, rootedStar] at h₀ h₁ <;> assumption

theorem rootedStar_hasInternalEnd (s : ℕ) : (rootedStar s).HasInternalEnd :=
  fun _ => ⟨true, (), rfl⟩

theorem rootedStar_noLoops (s : ℕ) : (rootedStar s).NoLoops := fun _ => Sum.inl_ne_inr

/-- Across the two shores all pairs are edges, and within a shore none are. -/
theorem rootedStar_power_eq (s t : ℕ) :
    (rootedStar s).power t = completeBipartiteGraph (Fin s) (Fin t × Unit) := by
  ext (r | ⟨i, ⟨⟩⟩) (u | ⟨l, ⟨⟩⟩) <;>
    simp [power, rootedStar, atCopy, Bool.exists_bool, exists_or, and_comm]

/-- Forget the trivial `Unit` coordinate on each copy's center. -/
def rootedStarPowerIso (s t : ℕ) : (rootedStar s).power t ≃g KST.K s t := by
  rw [rootedStar_power_eq]
  exact completeBipartiteGraphCongr (.refl _) (Equiv.prodUnique _ _)

theorem rootedStar_power_not_isIsolated {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ∀ v, ¬ ((rootedStar s).power t).IsIsolated v := by
  rw [rootedStar_power_eq]
  rintro (r | z)
  · exact exists_adj_iff_not_isIsolated.mp ⟨.inr (⟨0, ht⟩, ()), by simp⟩
  · exact exists_adj_iff_not_isIsolated.mp ⟨.inl ⟨0, hs⟩, by simp⟩

end Pattern

/-- KST is sharp for every positive `s` and some fixed `t`, independent of `n`. -/
theorem exists_completeBipartite_isTheta (s : ℕ) (hs : 0 < s) :
    ∃ t > 0, IsTheta atTop (fun n : ℕ => (extremalNumber n (KST.K s t) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ((2 - 1 / (s : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨t, ht, lower⟩ := (Pattern.rootedStar s).exists_power_bigO_lower
    (Pattern.rootedStar_balanced s) (Pattern.rootedStar_simpleEdges s)
    (Pattern.rootedStar_hasInternalEnd s) (Pattern.rootedStar_noLoops s)
    (fun _ ht => Pattern.rootedStar_power_not_isIsolated hs ht) (by simpa using (show 1 ≤ s by omega))
  refine ⟨t, ht, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    simpa [one_div] using KST.upper k t
  · simpa [extremalNumber_congr_right (Pattern.rootedStarPowerIso s t), one_div] using lower

/-- Transfer an extremal estimate for a finite bipartite graph to the vertex type of the Spec. -/
theorem exists_fin_isTheta_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V} {α : ℚ}
    (hb : G.IsBipartite) (h : IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (α : ℝ))) :
    ∃ q : ℕ, ∃ H : SimpleGraph (Fin q), H.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  let e := G.overFinIso rfl
  exact ⟨_, _, Colorable.of_hom e.symm.toHom hb, by
    simpa only [extremalNumber_congr_right e] using h⟩

/-- Erdős 571 in the form of the Spec for `α = 2 - 1/s`. Only `s > 0` is needed,
so the result also includes the endpoint `α = 1`. -/
theorem erdos_571_reciprocal (s : ℕ) (hs : 0 < s) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((2 - 1 / (s : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨t, _, h⟩ := exists_completeBipartite_isTheta s hs
  exact exists_fin_isTheta_of_isBipartite
    (by simpa using (CompleteBipartiteGraph.bicoloring (Fin s) (Fin t)).colorable) h

/-- The same statement for an integer parameter at least two. -/
theorem erdos_571_reciprocal_int (s : ℤ) (hs : 2 ≤ s) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((2 - 1 / (s : ℚ) : ℚ) : ℝ)) := by
  lift s to ℕ using (by omega : 0 ≤ s)
  simpa using erdos_571_reciprocal s (by omega)

end Erdos571
