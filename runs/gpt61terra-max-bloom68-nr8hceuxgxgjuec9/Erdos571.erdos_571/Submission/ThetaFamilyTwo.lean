import Submission.ThetaFamilyLower
import Submission.CompleteBipartiteUpper
import Submission.RootedTwoLower

/-!
# The unconditional two-edge theta upper bound

A two-edge theta graph is exactly `K_{2,p}`.  We construct an actual graph
isomorphism, including for `p = 0`, and transfer the checked Kővári–Sós–Turán
upper bound.  Together with the general rooted-tree lower bound this gives
an exact single-graph result for all sufficiently large fixed `p`.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical
open E571CanonicalGraph E571CompleteBipartiteUpper

namespace E571ThetaFamily

/-- The two endpoints of every rooted path are independent. -/
theorem path_roots_nonadj (k : ℕ) (hk : 2 ≤ k)
    (r s : E571RootedPower.Root (interior k)) : ¬ (path k hk).Adj r.val s.val := by
  have hcomp : (interior k)ᶜ = roots (k-1) 1 := by
    unfold interior
    rw [← E571CanonicalGraph.roots_compl_nonroots (k-1) 1]
    simp
  have hr : r.val ∈ roots (k-1) 1 := by
    rw [← hcomp]
    exact Finset.mem_compl.mpr r.property
  have hs : s.val ∈ roots (k-1) 1 := by
    rw [← hcomp]
    exact Finset.mem_compl.mpr s.property
  intro hadj
  exact (E571CanonicalGraph.roots_independent _)
    (by simpa using hr) (by simpa using hs) hadj.ne hadj

/-- For length two the interior subtype has a unique underlying vertex. -/
theorem path_two_interior_val (u : ↥(interior 2)) : u.val = Sum.inl 0 := by
  have hu := u.property
  change u.val ∈ (Finset.univ : Finset (Fin 1)).image Sum.inl at hu
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
  have hi0 : i = 0 := Subsingleton.elim _ _
  simpa only [hi0] using hi.symm

/-- The unique interior vertex of a two-edge path is adjacent to each endpoint. -/
theorem path_two_root_adj (r : E571RootedPower.Root (interior 2))
    (u : ↥(interior 2)) : (path 2 (by decide)).Adj r.val u.val := by
  apply ((pathIso 2 (by decide)).map_rel_iff).mp
  have hu := path_two_interior_val u
  rcases (root_iff 2 r.val).mp r.property with hr | hr
  · rw [hr, hu]
    norm_num [pathIso, pathEquiv_apply, pathLabel, left, SimpleGraph.pathGraph_adj]
  · rw [hr, hu]
    norm_num [pathIso, pathEquiv_apply, pathLabel, right, SimpleGraph.pathGraph_adj]

theorem theta_two_roots_nonadj (p : ℕ) (r s : E571RootedPower.Root (interior 2)) :
    ¬ (theta 2 (by decide) p).Adj (Sum.inl r) (Sum.inl s) := by
  intro h
  have hf := (E571RootedPower.foldHom (path 2 (by decide)) (interior 2) p).map_adj h
  exact path_roots_nonadj 2 (by decide) r s hf

theorem theta_two_cross_adj (p : ℕ) (r : E571RootedPower.Root (interior 2))
    (i : Fin p) (u : ↥(interior 2)) :
    (theta 2 (by decide) p).Adj (Sum.inl r) (Sum.inr (i,u)) := by
  refine ⟨i, r.val, u.val, path_two_root_adj r u, ?_, ?_⟩
  · exact E571RootedPower.vertexCopy_root _ _ _ _ r.property
  · exact E571RootedPower.vertexCopy_nonroot _ _ _ _ u.property

theorem theta_two_interiors_nonadj (p : ℕ) (x y : Fin p × ↥(interior 2)) :
    ¬ (theta 2 (by decide) p).Adj (Sum.inr x) (Sum.inr y) := by
  intro h
  have hf := (E571RootedPower.foldHom (path 2 (by decide)) (interior 2) p).map_adj h
  change (path 2 (by decide)).Adj x.2.val y.2.val at hf
  rw [path_two_interior_val x.2, path_two_interior_val y.2] at hf
  exact (path 2 (by decide)).irrefl hf

/-- Exactly two roots. -/
theorem path_root_card (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (E571RootedPower.Root (interior k)) = 2 := by
  rw [E571RootedPower.root_card, interior_card]
  have hc : Fintype.card (PathVertex k) = k+1 := by
    simpa using Fintype.card_congr (pathEquiv k hk)
  rw [hc]
  omega

theorem theta_two_interior_card (p : ℕ) :
    Fintype.card (Fin p × ↥(interior 2)) = p := by
  simp [Fintype.card_prod]

noncomputable def thetaTwoRootsEquiv : E571RootedPower.Root (interior 2) ≃ Fin 2 :=
  Fintype.equivFinOfCardEq (path_root_card 2 (by decide))

noncomputable def thetaTwoCentersEquiv (p : ℕ) : Fin p × ↥(interior 2) ≃ Fin p :=
  Fintype.equivFinOfCardEq (theta_two_interior_card p)

noncomputable def thetaTwoEquiv (p : ℕ) : ThetaVertex 2 p ≃ Fin 2 ⊕ Fin p :=
  Equiv.sumCongr thetaTwoRootsEquiv (thetaTwoCentersEquiv p)

/-- A genuine graph isomorphism `θ_{2,p} ≃ K_{2,p}`, with no conditions on `p`. -/
noncomputable def thetaTwoIso (p : ℕ) : theta 2 (by decide) p ≃g K 2 p where
  toEquiv := thetaTwoEquiv p
  map_rel_iff' := by
    intro x y
    cases x with
    | inl r =>
      cases y with
      | inl s => simp [thetaTwoEquiv, K, theta_two_roots_nonadj]
      | inr y =>
        obtain ⟨i,u⟩ := y
        simp [thetaTwoEquiv, K, theta_two_cross_adj]
    | inr x =>
      cases y with
      | inl r =>
        obtain ⟨i,u⟩ := x
        have h := (theta_two_cross_adj p r i u).symm
        simp [thetaTwoEquiv, K, h]
      | inr y => simp [thetaTwoEquiv, K, theta_two_interiors_nonadj]

/-- Kővári–Sós–Turán supplies the correct single-graph upper bound for all
fixed `p`, including the small and zero-copy edge cases. -/
theorem theta_two_upper (p : ℕ) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin 2 (by decide) p) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2)) := by
  have heq (n : ℕ) : SimpleGraph.extremalNumber n (thetaFin 2 (by decide) p) =
      SimpleGraph.extremalNumber n (K 2 p) := by
    rw [extremalNumber_thetaFin]
    exact SimpleGraph.extremalNumber_congr_right (thetaTwoIso p)
  have h := E571CompleteBipartiteUpper.extremalNumber_isBigO 2 p (by decide)
  norm_num at h
  simpa only [heq] using h

/-- For all sufficiently large fixed `p`, the concrete single graph
`θ_{2,p}` is bipartite and has the exact extremal exponent `3/2`. -/
theorem theta_two_exact_all_large_p :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P,
      (thetaFin 2 (by decide) p).IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin 2 (by decide) p) : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 + 1/(2 : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨P, hP, hN⟩ := rpow_lower_all_large_p 2 (by decide)
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨hbip, hlow⟩ := hN p hp
  refine ⟨hbip, ?_, ?_⟩
  · norm_num
    exact theta_two_upper p
  · norm_num at hlow ⊢
    exact hlow

/-- Every two-edge theta with at least two paths contains a 4-cycle. -/
theorem cycle_four_contained_theta_two (p : ℕ) (hp : 2 ≤ p) :
    (SimpleGraph.cycleGraph 4).IsContained (thetaFin 2 (by decide) p) := by
  have h₁ : (SimpleGraph.cycleGraph 4).IsContained (K 2 p) :=
    E571RootedTwoLower.cycle_four_contained_K22.trans (contained_right 2 2 p hp)
  exact (h₁.trans ⟨(thetaTwoIso p).symm.toCopy⟩).trans ⟨(thetaFinIso 2 (by decide) p).toCopy⟩

/-- The classical four-cycle construction improves the general
sufficiently-large-copy lower bound to every fixed `p ≥ 2`. -/
theorem theta_two_lower_all_p (p : ℕ) (hp : 2 ≤ p) :
    (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin 2 (by decide) p) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 23
  filter_upwards [Filter.eventually_ge_atTop 8] with n hn
  have hmono : SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) ≤
      SimpleGraph.extremalNumber n (thetaFin 2 (by decide) p) :=
    (cycle_four_contained_theta_two p hp).extremalNumber_le
  have hmonoR : (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) ≤
      (SimpleGraph.extremalNumber n (thetaFin 2 (by decide) p) : ℝ) := by exact_mod_cast hmono
  have h := (E571SquareLower.rpow_le_extremal n hn).trans
    (mul_le_mul_of_nonneg_left hmonoR (by norm_num : (0 : ℝ) ≤ 23))
  have hx : 0 ≤ (n : ℝ)^((3 : ℝ)/2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he : 0 ≤ (SimpleGraph.extremalNumber n (thetaFin 2 (by decide) p) : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg he] using h

/-- The exact single-graph exponent holds for *every* `p ≥ 2`. -/
theorem theta_two_exact_all_p (p : ℕ) (hp : 2 ≤ p) :
    (thetaFin 2 (by decide) p).IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin 2 (by decide) p) : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 + 1/(2 : ℚ) : ℚ) : ℝ)) := by
  refine ⟨thetaFin_bipartite 2 (by decide) p, ?_, ?_⟩
  · norm_num
    exact theta_two_upper p
  · norm_num
    exact theta_two_lower_all_p p hp

end E571ThetaFamily
