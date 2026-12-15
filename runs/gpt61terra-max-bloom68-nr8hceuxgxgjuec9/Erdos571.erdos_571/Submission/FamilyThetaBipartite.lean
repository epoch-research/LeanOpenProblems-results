import Submission.FamilyThetaCut

/-!
# Bipartite members of an overlap family

The full overlap family may contain non-bipartite graphs.  Instead of
assuming otherwise, take its subfamily consisting of its bipartite members.
For *any* finite graph family this removal changes its extremal number by at
most a factor of two: take a half-edge spanning bipartite subgraph of a host.
This proves a separate, genuinely all-bipartite finite-family theorem while
preserving the theorem for the original full overlap family.
-/

open Finset Filter Asymptotics
open E571CanonicalGraph E571CanonicalTree E571TreeCount

namespace E571FamilyTheta

/-- The bipartite members of a family of packed finite graphs. -/
def bipartitePart {M : ℕ} (F : Set (PackedGraphs M)) : Set (PackedGraphs M) :=
  {K | K ∈ F ∧ K.2.IsBipartite}

theorem bipartitePart_subset {M : ℕ} (F : Set (PackedGraphs M)) : bipartitePart F ⊆ F :=
  fun _ h => h.1

theorem bipartitePart_finite {M : ℕ} (F : Set (PackedGraphs M)) : (bipartitePart F).Finite := by
  classical
  exact Set.toFinite _

/-- Forbidding fewer graphs can only increase the edge maximum. -/
theorem familyExtremalNumber_le_bipartitePart {M : ℕ} (F : Set (PackedGraphs M)) (n : ℕ) :
    familyExtremalNumber F n ≤ familyExtremalNumber (bipartitePart F) n :=
  familyExtremalNumber_antitone (bipartitePart F) F (bipartitePart_subset F) n

/-- Conversely, any graph avoiding the bipartite members has a spanning
bipartite subgraph with at least half its edges, and that subgraph avoids
*every* member of the original family. -/
theorem familyExtremalNumber_bipartitePart_le_twice {M : ℕ}
    (F : Set (PackedGraphs M)) (n : ℕ) :
    familyExtremalNumber (bipartitePart F) n ≤ 2 * familyExtremalNumber F n := by
  classical
  have hbound (G : SimpleGraph (Fin n))
      (hG : ∀ K ∈ bipartitePart F, K.2.Free G) :
      G.edgeFinset.card ≤ 2 * familyExtremalNumber F n := by
    obtain ⟨c, hc⟩ := exists_cutGraph_half G
    let B := cutGraph G c
    have hb : B.IsBipartite := cutGraph_bipartite G c
    have hfreeB : ∀ K ∈ F, K.2.Free B := by
      intro K hK hcopy
      by_cases hk : K.2.IsBipartite
      · exact hG K ⟨hK, hk⟩ (hcopy.mono_right (cutGraph_le G c))
      · obtain ⟨copy⟩ := hcopy
        exact hk (SimpleGraph.Colorable.of_hom copy.toHom hb)
    have hB : B.edgeFinset.card ≤ familyExtremalNumber F n := by
      unfold familyExtremalNumber
      refine @Finset.le_sup ℕ (SimpleGraph (Fin n)) _ _
        {H : SimpleGraph (Fin n) | ∀ K ∈ F, K.2.Free H}
        (fun H => H.edgeFinset.card) B ?_
      simpa using hfreeB
    exact hc.trans (Nat.mul_le_mul_left 2 hB)
  unfold familyExtremalNumber
  apply Finset.sup_le
  intro G hG
  apply hbound G
  simpa using hG

/-- The original family and its bipartite part have the same extremal order,
including the zero-extremal-number cases. -/
theorem familyExtremalNumber_bipartitePart_theta {M : ℕ} (F : Set (PackedGraphs M)) :
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (familyExtremalNumber (bipartitePart F) n : ℝ))
      (fun n : ℕ => (familyExtremalNumber F n : ℝ)) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [] with n
    have h : (familyExtremalNumber (bipartitePart F) n : ℝ) ≤
        2 * (familyExtremalNumber F n : ℝ) := by
      exact_mod_cast familyExtremalNumber_bipartitePart_le_twice F n
    simpa [Real.norm_eq_abs] using h
  · apply Asymptotics.isBigO_of_le
    intro n
    have h : (familyExtremalNumber F n : ℝ) ≤
        (familyExtremalNumber (bipartitePart F) n : ℝ) := by
      exact_mod_cast familyExtremalNumber_le_bipartitePart F n
    simpa [Real.norm_eq_abs] using h

/-- The bipartite members of the canonical overlap family still realize the
canonical exponent.  Every member of this new family is bipartite by its
definition; no such claim is made for the full overlap family. -/
theorem canonical_bipartite_part_theta (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∃ p : ℕ, 0 < p ∧
      (bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p)).Finite ∧
      (bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p)).Nonempty ∧
      (∀ K ∈ bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p),
        K.2.IsBipartite) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (familyExtremalNumber
          (bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p)) n : ℝ))
        (fun n : ℕ => (n : ℝ)^(2 - (a : ℝ)/b)) := by
  obtain ⟨p, _, hp, _, hmember, _, htheta⟩ := canonical_family_theta a b ha hab
  let F := graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p
  have htheta' : Asymptotics.IsTheta atTop
      (fun n : ℕ => (familyExtremalNumber F n : ℝ))
      (fun n : ℕ => (n : ℝ)^(2 - (a : ℝ)/b)) := by
    simpa only [F, familyExtremalNumber_graphDistinct] using htheta
  refine ⟨p, hp, bipartitePart_finite F, ?_, ?_,
    (familyExtremalNumber_bipartitePart_theta F).trans htheta'⟩
  · obtain ⟨K, hK, hbip⟩ := hmember
    exact ⟨K, hK, hbip⟩
  · intro K hK
    exact hK.2

/-- Every rational exponent in `(1,2)` is realized by the nonempty finite
subfamily of *bipartite* members of the actual canonical graph-distinct
`p`-copy overlap family. -/
theorem rational_bipartite_part_theta (α : ℚ) (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∃ (a b : ℕ) (ha : 0 < a) (hab : a < b) (p : ℕ),
      0 < p ∧ 2 - (a : ℚ)/b = α ∧
      (bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p)).Finite ∧
      (bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p)).Nonempty ∧
      (∀ K ∈ bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p),
        K.2.IsBipartite) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (familyExtremalNumber
          (bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p)) n : ℝ))
        (fun n : ℕ => (n : ℝ)^(α : ℝ)) := by
  obtain ⟨a, b, ha, hab, hα⟩ := rational_parameters α hα₁ hα₂
  obtain ⟨p, hp, hfinite, hnonempty, hbip, htheta⟩ :=
    canonical_bipartite_part_theta a b ha hab
  have hαR : (2 : ℝ) - (a : ℝ)/(b : ℝ) = (α : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      congrArg (fun z : ℚ => (z : ℝ)) hα
  exact ⟨a, b, ha, hab, p, hp, hα, hfinite, hnonempty, hbip, hαR ▸ htheta⟩

/-- The *same* parameters realize the exponent both for the actual full
graph-distinct overlap family and for its nonempty, all-bipartite subfamily. -/
theorem rational_full_and_bipartite_family_theta
    (α : ℚ) (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∃ (a b : ℕ) (ha : 0 < a) (hab : a < b) (p : ℕ),
      0 < p ∧ 2 - (a : ℚ)/b = α ∧
      (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p).Finite ∧
      (bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p)).Finite ∧
      (bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p)).Nonempty ∧
      (∀ K ∈ bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p),
        K.2.IsBipartite) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (graphDistinctExtremalNumber (tree a b ha hab)
          (roots a (b-a)) p n : ℝ))
        (fun n : ℕ => (n : ℝ)^(α : ℝ)) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (familyExtremalNumber
          (bipartitePart (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p)) n : ℝ))
        (fun n : ℕ => (n : ℝ)^(α : ℝ)) := by
  obtain ⟨a, b, ha, hab, p, hp, hα, hfinite, hmember, htheta⟩ :=
    rational_family_theta α hα₁ hα₂
  let F := graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p
  have htheta' : Asymptotics.IsTheta atTop
      (fun n : ℕ => (familyExtremalNumber F n : ℝ))
      (fun n : ℕ => (n : ℝ)^(α : ℝ)) := by
    simpa only [F, familyExtremalNumber_graphDistinct] using htheta
  refine ⟨a, b, ha, hab, p, hp, hα, hfinite, bipartitePart_finite F, ?_, ?_, htheta,
    (familyExtremalNumber_bipartitePart_theta F).trans htheta'⟩
  · obtain ⟨K, hK, hbip⟩ := hmember
    exact ⟨K, hK, hbip⟩
  · intro K hK
    exact hK.2

/-- Closed-interval finite-family theorem with every forbidden graph
bipartite.  At `1` the singleton path works; otherwise one may take precisely
the bipartite part of the canonical graph-distinct overlap family. -/
theorem rational_bipartite_finite_family_theta_closed
    (α : ℚ) (hα₁ : 1 ≤ α) (hα₂ : α < 2) :
    ∃ (M : ℕ) (F : Set (PackedGraphs M)), F.Finite ∧ F.Nonempty ∧
      (∀ K ∈ F, K.2.IsBipartite) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (familyExtremalNumber F n : ℝ))
        (fun n : ℕ => (n : ℝ)^(α : ℝ)) := by
  obtain ⟨M, F, _, _, hmember, htheta⟩ := rational_finite_family_theta_closed α hα₁ hα₂
  refine ⟨M, bipartitePart F, bipartitePart_finite F, ?_, ?_,
    (familyExtremalNumber_bipartitePart_theta F).trans htheta⟩
  · obtain ⟨K, hK, hbip⟩ := hmember
    exact ⟨K, hK, hbip⟩
  · intro K hK
    exact hK.2

end E571FamilyTheta
