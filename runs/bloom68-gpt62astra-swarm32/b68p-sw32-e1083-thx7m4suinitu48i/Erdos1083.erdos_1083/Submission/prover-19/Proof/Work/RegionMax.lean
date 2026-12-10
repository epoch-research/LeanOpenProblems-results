import FormalConjecturesUtil

/-!
# Local maxima in truncated sign regions

Maximize on `closure U ∩ K`. A positive sample and nonpositive boundary values force
an optimizer into `U ∩ interior K`, where it is a local maximum in the ambient space.
For components of a strict positive set, the defining function vanishes on the frontier.
-/

namespace Erdos1083.Partition

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- Boundary estimates are needed only on the part of `frontier U` inside `K` and on
those points of `K` in `U` that are not interior to `K`. -/
theorem exists_isLocalMax_of_compact_truncation {U K : Set X} {H : X → ℝ} {x : X}
    (hU : IsOpen U) (hK : IsCompact K) (hH : ContinuousOn H (closure U ∩ K))
    (hx : x ∈ U ∩ interior K) (hpos : 0 < H x)
    (hfront : ∀ y ∈ frontier U ∩ K, H y ≤ 0)
    (hcut : ∀ y ∈ U ∩ (K \ interior K), H y ≤ 0) :
    ∃ z ∈ U ∩ interior K, IsMaxOn H (closure U ∩ K) z ∧ IsLocalMax H z := by
  have hsub : U ∩ interior K ⊆ closure U ∩ K := inter_subset_inter subset_closure interior_subset
  have hsmall : ∀ y ∈ (closure U ∩ K) \ (U ∩ interior K), H y < H x := by
    rintro y ⟨⟨hyc, hyK⟩, hy⟩
    refine lt_of_le_of_lt ?_ hpos
    by_cases hyU : y ∈ U
    · exact hcut y ⟨hyU, hyK, fun hi => hy ⟨hyU, hi⟩⟩
    · apply hfront y
      rw [hU.frontier_eq]
      exact ⟨⟨hyc, hyU⟩, hyK⟩
  obtain ⟨z, hz, hmax⟩ :=
    (hK.inter_left isClosed_closure).exists_isMaxOn_mem_subset hH (hsub hx) hsmall
  exact ⟨z, hz, hmax, hmax.isLocalMax (mem_nhds_iff.mpr ⟨_, hsub, hU.inter isOpen_interior, hz⟩)⟩

/-- A component of an open set in a locally connected space has no frontier points
inside that open set. -/
theorem frontier_connectedComponentIn_subset [LocallyConnectedSpace X] {S : Set X}
    (hS : IsOpen S) (x : X) : frontier (connectedComponentIn S x) ⊆ frontier S := by
  rw [hS.connectedComponentIn.frontier_eq, hS.frontier_eq]
  rintro y ⟨hy, hyout⟩
  refine ⟨closure_mono (connectedComponentIn_subset S x) hy, fun hyS => ?_⟩
  -- The open component of `y` meets the component of `x`, so they must coincide.
  obtain ⟨w, hwy, hwx⟩ := mem_closure_iff.mp hy _ hS.connectedComponentIn (mem_connectedComponentIn hyS)
  have heq : connectedComponentIn S x = connectedComponentIn S y :=
    (connectedComponentIn_eq hwx).trans (connectedComponentIn_eq hwy).symm
  exact hyout (heq ▸ mem_connectedComponentIn hyS)

/-- A continuous real function vanishes on the frontier of every component of `{f > 0}`. -/
theorem eq_zero_on_frontier_posComponent [LocallyConnectedSpace X] {f : X → ℝ}
    (hf : Continuous f) (x : X) :
    ∀ y ∈ frontier (connectedComponentIn {q | 0 < f q} x), f y = 0 := by
  intro y hy
  apply Eq.symm
  exact frontier_lt_subset_eq continuous_const hf
    (frontier_connectedComponentIn_subset (isOpen_lt continuous_const hf) x hy)

/-- Polynomial specialization on the real coordinate space, including `k = 0`. -/
theorem eval_eq_zero_on_frontier_posComponent {k : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (x : Fin k → ℝ) :
    ∀ y ∈ frontier (connectedComponentIn {q | 0 < MvPolynomial.eval q p} x),
      MvPolynomial.eval y p = 0 :=
  eq_zero_on_frontier_posComponent p.continuous_eval x

/-- The compact coordinate cube `[-B, B]^k`. -/
abbrev regionCube (k : ℕ) (B : ℝ) : Set (Fin k → ℝ) := Icc (fun _ => -B) (fun _ => B)

/-- A positive sample gives an ambient local maximum of `H` in its own positive component
of `f`, inside the truncating cube. The two estimates concern only the zero set of `f`
inside the cube and positive points on the cube's boundary, respectively. -/
theorem exists_isLocalMax_posComponent_cube {k : ℕ} {B : ℝ} {f H : (Fin k → ℝ) → ℝ}
    (hf : Continuous f) (hH : Continuous H) {x : Fin k → ℝ}
    (hfx : 0 < f x) (hx : x ∈ interior (regionCube k B)) (hpos : 0 < H x)
    (hzero : ∀ y ∈ regionCube k B, f y = 0 → H y ≤ 0)
    (hcut : ∀ y ∈ regionCube k B \ interior (regionCube k B), 0 < f y → H y ≤ 0) :
    ∃ z ∈ connectedComponentIn {q | 0 < f q} x ∩ interior (regionCube k B), IsLocalMax H z := by
  let S : Set (Fin k → ℝ) := {q | 0 < f q}
  have hS : IsOpen S := isOpen_lt continuous_const hf
  obtain ⟨z, hz, _, hloc⟩ := exists_isLocalMax_of_compact_truncation
    (U := connectedComponentIn S x) (K := regionCube k B) hS.connectedComponentIn isCompact_Icc
    hH.continuousOn ⟨mem_connectedComponentIn hfx, hx⟩ hpos
    (fun y hy => hzero y hy.2 (eq_zero_on_frontier_posComponent hf x y hy.1))
    (fun y hy => hcut y hy.2 (connectedComponentIn_subset S x hy.1))
  exact ⟨z, hz, hloc⟩

end Erdos1083.Partition
