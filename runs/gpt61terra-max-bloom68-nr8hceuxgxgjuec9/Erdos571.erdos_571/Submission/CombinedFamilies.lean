import Submission.ThetaFamilyExact
import Submission.DensificationFinite
import Submission.CompleteBipartite

/-!
# Theta powers followed by rooted densification

The endpoint-rooted `(a+1)`-edge path has `a` nonroots.  For `a ≥ 2`
these occur on both bipartition sides, and its sufficiently large powers
have the exact theta-graph exponent.  Repeated root-reduced densification
therefore gives the full `2 - a/(t*a+1)` family.  The case `a = 1` is
handled separately using complete bipartite graphs.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical
open E571ThetaFamily

namespace E571CombinedFamilies

/-- The two roots of every endpoint-rooted path are independent. -/
theorem path_rootCover (k : ℕ) (hk : 2 ≤ k) :
    E571Densification.RootCover (path k hk) (interior k) := by
  intro x y hxy
  cases x with
  | inl i => exact Or.inl (inl_mem_interior k i)
  | inr r =>
    cases y with
    | inl j => exact Or.inr (inl_mem_interior k j)
    | inr s =>
      dsimp only [E571ThetaFamily.path] at hxy
      rw [E571CanonicalGraph.root_adj_iff (by omega)] at hxy
      cases hxy

/-- A path with at least two interior vertices has a nonroot of each
colour in any proper two-colouring. -/
theorem path_nonroots_both_sides (k : ℕ) (hk : 3 ≤ k)
    (c : PathVertex k → Bool)
    (hc : ∀ ⦃x y⦄, (path k (by omega)).Adj x y → c x ≠ c y) :
    ∀ z : Bool, ∃ w ∈ interior k, c w ≠ z := by
  let i : Fin (k-1) := ⟨0, by omega⟩
  let j : Fin (k-1) := ⟨1, by omega⟩
  let x : PathVertex k := .inl i
  let y : PathVertex k := .inl j
  have hxy : (path k (by omega)).Adj x y := by
    dsimp only [x, y, E571ThetaFamily.path]
    rw [E571CanonicalGraph.core_adj_iff, SimpleGraph.pathGraph_adj]
    simp [i, j]
  have hcolors : c x ≠ c y := hc hxy
  intro z
  by_cases hx : c x ≠ z
  · exact ⟨x, inl_mem_interior k i, hx⟩
  · have hy : c y ≠ z := by
      intro he
      apply hcolors
      exact (not_ne_iff.mp hx).trans he.symm
    exact ⟨y, inl_mem_interior k j, hy⟩

/-- The old rooted powers satisfy the required upper estimate, with the
threshold uniform in the host order and fixed before the power is chosen. -/
theorem path_power_upper (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P,
      (fun n : ℕ => (SimpleGraph.extremalNumber n
        (E571RootedPower.graph (path k hk) (interior k) p) : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) ^ (2-((k-1 : ℕ) : ℝ)/(k : ℝ))) := by
  obtain ⟨P, hP, h⟩ := theta_exact_all_large_p k hk
  refine ⟨P, hP, ?_⟩
  intro p hp
  have h' := (h p hp).2.1
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hsub : ((k-1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hexp : (2 : ℝ) - ((k-1 : ℕ) : ℝ)/(k : ℝ) = 1 + 1/(k : ℝ) := by
    rw [hsub]
    field_simp
    ring
  have hcast : ((1 + 1/(k : ℚ) : ℚ) : ℝ) = 1 + 1/(k : ℝ) := by
    push_cast
    rfl
  rw [hexp, ← hcast]
  simpa only [extremalNumber_thetaFin, theta] using h'

/-- For every number of densification steps, all sufficiently large fixed
powers of the displayed root-reduced path are sharp single-graph witnesses.
The isomorphism identifies the finite-labelled witness with that power. -/
theorem path_densified_all_large_p (a : ℕ) (ha : 2 ≤ a)
    (c : PathVertex (a+1) → Bool)
    (hc : ∀ ⦃x y⦄, (path (a+1) (by omega)).Adj x y → c x ≠ c y)
    (s : ℕ) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P, ∃ m : ℕ, ∃ H : SimpleGraph (Fin m),
      Nonempty ((E571RootedPower.graph
        (E571Densification.reduced (path (a+1) (by omega)) c (interior (a+1)) s)
        (E571Densification.oldSet (interior (a+1)) s) p) ≃g H) ∧
      H.IsBipartite ∧ Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (2-(a : ℝ)/((a+1 : ℕ) + s*a))) := by
  have hupper : ∃ P : ℕ, ∀ p ≥ P,
      (fun n : ℕ => (SimpleGraph.extremalNumber n
        (E571RootedPower.graph (path (a+1) (by omega)) (interior (a+1)) p) : ℝ))
        =O[atTop] (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/(a+1 : ℕ))) := by
    obtain ⟨P, _, h⟩ := path_power_upper (a+1) (by omega)
    refine ⟨P, ?_⟩
    intro p hp
    simpa using h p hp
  exact E571Densification.balanced_rootedPower_transfer_fin
    (path (a+1) (by omega)) c (interior (a+1)) s a (a+1)
    (path_isTree (a+1) (by omega)).connected hc
    (path_rootCover (a+1) (by omega)) (path_balanced (a+1) (by omega))
    (by simp) (path_edge_count (a+1) (by omega))
    (by omega) (by omega) ⟨left (a+1), left_not_mem_interior (a+1)⟩
    (path_no_isolated (a+1) (by omega))
    (path_nonroots_both_sides (a+1) (by omega) c hc) hupper

/-- Exactly `t-1` densifications turn `a+1` edges into `t*a+1`.
The subtraction is on naturals and requires `1 ≤ t`. -/
theorem densification_denominator (a t : ℕ) (ht : 1 ≤ t) :
    a + 1 + (t-1)*a = t*a + 1 := by
  have ht' : t - 1 + 1 = t := Nat.sub_add_cancel ht
  calc
    a + 1 + (t-1)*a = ((t-1)+1)*a + 1 := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    _ = t*a + 1 := by rw [ht']

/-- The constructed path powers in the requested rational parameterization.
For each colouring and each `a ≥ 2`, `t ≥ 1`, a single threshold works
for every fixed power `p` above it. -/
theorem path_family_all_large_p (a : ℕ) (ha : 2 ≤ a) (t : ℕ) (ht : 1 ≤ t)
    (c : PathVertex (a+1) → Bool)
    (hc : ∀ ⦃x y⦄, (path (a+1) (by omega)).Adj x y → c x ≠ c y) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P, ∃ q : ℕ, ∃ G : SimpleGraph (Fin q),
      Nonempty ((E571RootedPower.graph
        (E571Densification.reduced (path (a+1) (by omega)) c (interior (a+1)) (t-1))
        (E571Densification.oldSet (interior (a+1)) (t-1)) p) ≃g G) ∧
      G.IsBipartite ∧ Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^
          (((2 : ℚ) - (a : ℚ) / ((t*a+1 : ℕ) : ℚ) : ℚ) : ℝ)) := by
  have hden : (t : ℝ) * (a : ℝ) + 1 =
      ((a+1 : ℕ) : ℝ) + ((t-1 : ℕ) : ℝ) * (a : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (densification_denominator a t ht)
    push_cast at h
    simpa using h.symm
  push_cast at hden
  have hcast : (((2 : ℚ) - (a : ℚ) / ((t*a+1 : ℕ) : ℚ) : ℚ) : ℝ) =
      2 - (a : ℝ) / (((a+1 : ℕ) : ℝ) + ((t-1 : ℕ) : ℝ) * (a : ℝ)) := by
    push_cast
    rw [hden]
  rw [hcast]
  obtain ⟨P, _, h⟩ := path_densified_all_large_p a ha c hc (t-1)
  refine ⟨max 2 P, le_max_left _ _, ?_⟩
  intro p hp
  exact h p ((le_max_right 2 P).trans hp)

/-- A `p`-fold reduced-power has two old endpoint roots, `2s` new
roots and `p*a` independently copied nonroots. -/
theorem path_densified_power_vertex_card (a s p : ℕ) :
    Fintype.card (E571RootedPower.Vertex
      (E571Densification.oldSet (interior (a+1)) s) p) = 2+2*s+p*a := by
  rw [E571RootedPower.vertex_card, E571Densification.oldSet_card, interior_card]
  have hcount : Fintype.card (E571Densification.Vertex (PathVertex (a+1)) s) =
      a+2+2*s := by
    simp only [E571Densification.Vertex, PathVertex,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_unit]
    omega
  rw [hcount]
  simp only [Nat.add_sub_cancel]
  omega

/-- Exact-size version of the path construction: for every sufficiently
large fixed `p`, the witness is isomorphic to the displayed reduced power
and has precisely `2t + pa` vertices. -/
theorem path_family_exact_size_all_large_p (a : ℕ) (ha : 2 ≤ a)
    (t : ℕ) (ht : 1 ≤ t) (c : PathVertex (a+1) → Bool)
    (hc : ∀ ⦃x y⦄, (path (a+1) (by omega)).Adj x y → c x ≠ c y) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P,
      ∃ G : SimpleGraph (Fin (2*t+p*a)),
        Nonempty ((E571RootedPower.graph
          (E571Densification.reduced (path (a+1) (by omega)) c (interior (a+1)) (t-1))
          (E571Densification.oldSet (interior (a+1)) (t-1)) p) ≃g G) ∧
        G.IsBipartite ∧ Asymptotics.IsTheta atTop
          (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^
            (((2 : ℚ) - (a : ℚ) / ((t*a+1 : ℕ) : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨P, hP, h⟩ := path_family_all_large_p a ha t ht c hc
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨q, G, ⟨iso⟩, hbip, htheta⟩ := h p hp
  have hcard := Fintype.card_congr iso.toEquiv
  simp only [path_densified_power_vertex_card, Fintype.card_fin] at hcard
  have hq : q = 2*t+p*a := by omega
  clear hcard
  subst q
  exact ⟨G, ⟨iso⟩, hbip, htheta⟩

/-- The small case also has an all-large fixed-power threshold: the
forbidden graph is a relabelled complete bipartite graph with part sizes
`t+1` and `p`, where the chosen threshold forces `p ≥ t+1`. -/
theorem one_family_all_large_p (t : ℕ) (ht : 1 ≤ t) :
    ∃ P : ℕ, t+1 ≤ P ∧ ∀ p ≥ P,
      ∃ G : SimpleGraph (Fin (t+1+p)),
        Nonempty (completeBipartiteGraph (Fin (t+1)) (Fin p) ≃g G) ∧
        G.IsBipartite ∧ Asymptotics.IsTheta atTop
          (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^
            (((2 : ℚ) - 1 / ((t+1 : ℕ) : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨P, _, h⟩ :=
    E571CompleteBipartite.fin_labeled_cases_all_large_p (t+1) (by omega)
  refine ⟨max P (t+1), le_max_right _ _, ?_⟩
  intro p hp
  obtain ⟨G, hiso, _, hbip, htheta⟩ := h p ((le_max_left P (t+1)).trans hp)
  exact ⟨G, hiso, hbip, htheta⟩

/-- Spec-shaped single-graph realization of the entire two-parameter
rational family.  For `a=1` the witness comes from complete bipartite
graphs; for `a≥2` it is a sufficiently large densified theta power. -/
theorem family (a t : ℕ) (ha : 1 ≤ a) (ht : 1 ≤ t) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^
          (((2 : ℚ) - (a : ℚ) / ((t*a+1 : ℕ) : ℚ) : ℚ) : ℝ)) := by
  by_cases ha1 : a = 1
  · subst a
    obtain ⟨P, _, h⟩ := one_family_all_large_p t ht
    obtain ⟨G, _, hbip, htheta⟩ := h P le_rfl
    refine ⟨t+1+P, G, hbip, ?_⟩
    simpa using htheta
  · have ha2 : 2 ≤ a := by omega
    obtain ⟨c, hc⟩ := E571Densification.exists_bool_coloring _
      (path_bipartite (a+1) (by omega))
    obtain ⟨P, _, h⟩ := path_family_all_large_p a ha2 t ht c hc
    obtain ⟨q, G, _, hbip, htheta⟩ := h P le_rfl
    exact ⟨q, G, hbip, htheta⟩

end E571CombinedFamilies
