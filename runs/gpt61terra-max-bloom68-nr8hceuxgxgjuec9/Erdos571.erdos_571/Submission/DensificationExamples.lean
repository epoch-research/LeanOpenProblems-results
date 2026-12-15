import Submission.DensificationFinite
import Submission.ThetaFamilyThreeUpper

/-!
# A concrete densification family

Take the three-edge path, rooted at its two endpoints.  Its nonroots are
adjacent, so both sides contain a nonroot; its roots are independent and
its rooted powers are the usual three-edge theta graphs.  The existing
single-theta upper bound gives the required upper hypothesis for *every*
positive power.  Hence the structural transfer is nonvacuous and yields
single bipartite forbidden graphs with exponent `2 - 2/(3 + 2t)` for every
`t`, including `8/5` when `t = 1`.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical
open E571ThetaFamily

namespace E571DensificationExamples

/-- The two endpoints of the canonical three-edge path are independent. -/
theorem path_three_rootCover :
    E571Densification.RootCover (path 3 (by decide)) (interior 3) := by
  intro x y hxy
  cases x with
  | inl i => exact Or.inl (inl_mem_interior 3 i)
  | inr r =>
    cases y with
    | inl j => exact Or.inr (inl_mem_interior 3 j)
    | inr s =>
      dsimp only [E571ThetaFamily.path] at hxy
      rw [E571CanonicalGraph.root_adj_iff (by decide)] at hxy
      cases hxy

/-- Each colour occurs on an interior vertex: the two interior vertices
are adjacent.  This holds for either choice of the path's proper colouring. -/
theorem path_three_nonroots_both_sides (c : PathVertex 3 → Bool)
    (hc : ∀ ⦃x y⦄, (path 3 (by decide)).Adj x y → c x ≠ c y) :
    ∀ z : Bool, ∃ w ∈ interior 3, c w ≠ z := by
  let x : PathVertex 3 := .inl (0 : Fin (3-1))
  let y : PathVertex 3 := .inl (1 : Fin (3-1))
  have hxy : (path 3 (by decide)).Adj x y := by
    dsimp only [x, y, E571ThetaFamily.path]
    rw [E571CanonicalGraph.core_adj_iff, SimpleGraph.pathGraph_adj]
    norm_num
  have hcolors : c x ≠ c y := hc hxy
  intro z
  by_cases hx : c x ≠ z
  · exact ⟨x, inl_mem_interior 3 (0 : Fin (3-1)), hx⟩
  · have hy : c y ≠ z := by
      intro he
      apply hcolors
      exact (not_ne_iff.mp hx).trans he.symm
    exact ⟨y, inl_mem_interior 3 (1 : Fin (3-1)), hy⟩

/-- The old powers satisfy the matching `4/3` upper bound for every
positive copy count, using the existing elementary theta-graph theorem. -/
theorem path_three_power_upper :
    ∃ P : ℕ, ∀ p ≥ P,
      (fun n : ℕ => (SimpleGraph.extremalNumber n
        (E571RootedPower.graph (path 3 (by decide)) (interior 3) p) : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ)^(2-(2 : ℝ)/3)) := by
  refine ⟨1, ?_⟩
  intro p hp
  have h := E571ThetaFamilyThreeUpper.theta_three_upper p (by omega)
  have heq : (2 : ℝ) - 2/3 = 4/3 := by norm_num
  rw [heq]
  simpa only [E571ThetaFamily.extremalNumber_thetaFin, E571ThetaFamily.theta] using h

/-- All sufficiently large powers of the root-reduced, `t`-densified path
have the indicated exact exponent.  The witness is relabelled by `Fin`,
and the isomorphism to the actual constructed rooted power is retained. -/
theorem path_three_densified_all_large_p (c : PathVertex 3 → Bool)
    (hc : ∀ ⦃x y⦄, (path 3 (by decide)).Adj x y → c x ≠ c y) (t : ℕ) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P, ∃ m : ℕ, ∃ H : SimpleGraph (Fin m),
      Nonempty ((E571RootedPower.graph
        (E571Densification.reduced (path 3 (by decide)) c (interior 3) t)
        (E571Densification.oldSet (interior 3) t) p) ≃g H) ∧
      H.IsBipartite ∧ Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ)^(2-(2 : ℝ)/(3+t*2))) := by
  exact E571Densification.balanced_rootedPower_transfer_fin
    (path 3 (by decide)) c (interior 3) t 2 3
    (path_isTree 3 (by decide)).connected hc path_three_rootCover
    (path_balanced 3 (by decide)) (by simp) (path_edge_count 3 (by decide))
    (by decide) (by decide) ⟨left 3, left_not_mem_interior 3⟩
    (path_no_isolated 3 (by decide)) (path_three_nonroots_both_sides c hc)
    path_three_power_upper

/-- For every `t` there is a single finite bipartite graph with exponent
`2 - 2/(3+2t)`; these are obtained from the displayed rooted path. -/
theorem path_three_densification_attains (t : ℕ) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), H.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ)^(2-(2 : ℝ)/(3+t*2))) := by
  obtain ⟨c, hc⟩ := E571Densification.exists_bool_coloring _ (path_bipartite 3 (by decide))
  obtain ⟨P, _, h⟩ := path_three_densified_all_large_p c hc t
  obtain ⟨m, H, _, hbip, htheta⟩ := h P le_rfl
  exact ⟨m, H, hbip, htheta⟩

/-- In particular, one densification of the rooted three-edge path yields
an explicit (sufficiently large) powered graph of exponent `8/5`. -/
theorem eight_fifths :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), H.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ)^((8 : ℝ)/5)) := by
  obtain ⟨m, H, hbip, htheta⟩ := path_three_densification_attains 1
  refine ⟨m, H, hbip, ?_⟩
  norm_num at htheta ⊢
  exact htheta

/-- The reduced power has precisely two old roots, `2t` new roots, and
`2p` independently copied nonroots. -/
theorem path_three_power_vertex_card (t p : ℕ) :
    Fintype.card (E571RootedPower.Vertex
      (E571Densification.oldSet (interior 3) t) p) = 2+2*t+2*p := by
  rw [E571RootedPower.vertex_card, E571Densification.oldSet_card, interior_card]
  have hcount : Fintype.card (E571Densification.Vertex (PathVertex 3) t) = 4+2*t := by
    simp only [E571Densification.Vertex, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
  rw [hcount]
  omega

/-- Exact vertex relabelling for this family. -/
noncomputable def pathThreeFinEquiv (t p : ℕ) :
    E571RootedPower.Vertex (E571Densification.oldSet (interior 3) t) p ≃
      Fin (2+2*t+2*p) :=
  Fintype.equivFinOfCardEq (path_three_power_vertex_card t p)

/-- The actual root-reduced densified path power on its exact `Fin` type. -/
noncomputable def pathThreeFinGraph (c : PathVertex 3 → Bool) (t p : ℕ) :
    SimpleGraph (Fin (2+2*t+2*p)) :=
  (E571RootedPower.graph
    (E571Densification.reduced (path 3 (by decide)) c (interior 3) t)
    (E571Densification.oldSet (interior 3) t) p).map (pathThreeFinEquiv t p).toEmbedding

/-- The labelled graph is the stated power, not just an abstract witness. -/
noncomputable def pathThreeFinIso (c : PathVertex 3 → Bool) (t p : ℕ) :
    (E571RootedPower.graph
      (E571Densification.reduced (path 3 (by decide)) c (interior 3) t)
      (E571Densification.oldSet (interior 3) t) p) ≃g pathThreeFinGraph c t p :=
  SimpleGraph.Iso.map (pathThreeFinEquiv t p) _

/-- Explicitly labelled graphs in this family have the asserted exponent
for every sufficiently large, fixed copy count. -/
theorem path_three_fin_exact_all_large (c : PathVertex 3 → Bool)
    (hc : ∀ ⦃x y⦄, (path 3 (by decide)).Adj x y → c x ≠ c y) (t : ℕ) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
      (pathThreeFinGraph c t p).IsBipartite ∧ Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (pathThreeFinGraph c t p) : ℝ))
        (fun n : ℕ => (n : ℝ)^(2-(2 : ℝ)/(3+t*2))) := by
  obtain ⟨P, hP, h⟩ := path_three_densified_all_large_p c hc t
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨m, H, ⟨iso⟩, _, htheta⟩ := h p hp
  have heq (n : ℕ) : SimpleGraph.extremalNumber n (pathThreeFinGraph c t p) =
      SimpleGraph.extremalNumber n H :=
    (SimpleGraph.extremalNumber_congr_right (pathThreeFinIso c t p)).symm.trans
      (SimpleGraph.extremalNumber_congr_right iso)
  have hb : (E571RootedPower.graph
      (E571Densification.reduced (path 3 (by decide)) c (interior 3) t)
      (E571Densification.oldSet (interior 3) t) p).IsBipartite :=
    E571RootedPower.graph_bipartite _ _ _
      (E571Densification.reduced_bipartite _ _ _ _ hc)
  refine ⟨hb.map (pathThreeFinEquiv t p).toEmbedding, ?_⟩
  have hfun : (fun n : ℕ => (SimpleGraph.extremalNumber n (pathThreeFinGraph c t p) : ℝ)) =
      (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ)) := by
    funext n
    rw [heq n]
  rw [hfun]
  exact htheta

/-- The same infinite family, with the exponent explicitly typed as a
rational number, in the form used by the Erdős 571 specification. -/
theorem path_three_attains_rational (t : ℕ) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), H.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^
          (((2 : ℚ) - 2/(3+(t : ℚ)*2) : ℚ) : ℝ)) := by
  have hcast : (((2 : ℚ) - 2/(3+(t : ℚ)*2) : ℚ) : ℝ) =
      2-(2 : ℝ)/(3+t*2) := by push_cast; rfl
  rw [hcast]
  exact path_three_densification_attains t

/-- A `Fin`-labelled bipartite witness for the rational exponent `8/5`. -/
theorem eight_fifths_rational :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), H.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ)^(((8 : ℚ)/5 : ℚ) : ℝ)) := by
  obtain ⟨m, H, hbip, htheta⟩ := path_three_attains_rational 1
  refine ⟨m, H, hbip, ?_⟩
  norm_num at htheta ⊢
  exact htheta

end E571DensificationExamples
