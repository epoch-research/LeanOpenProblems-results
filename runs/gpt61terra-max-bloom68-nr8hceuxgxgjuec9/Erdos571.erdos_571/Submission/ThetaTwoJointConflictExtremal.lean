import Submission.ThetaTwoJointConflictUpper
import Submission.ThetaTwoConflictExtremal
import Submission.DiameterTwoConflictExtremal

/-!
# Extremal number for simultaneous vertex and edge conflicts

For `p > 0`, this maximizes over hosts and arbitrary symmetric locally
bounded vertex and physical-edge relations.  The exponent is the sharp
`3/2`.  At vertex-conflict bound zero, the value agrees with the
edge-only robust extremal number, and at both bounds zero it agrees with
the ordinary extremal number.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaTwoJointConflict

open E571EdgeConflict E571VertexEdgeConflict E571ThetaTwoConflict
open E571CompleteBipartiteUpper E571ThetaFamily

/-- Simultaneous cleanliness is invariant under the concrete finite
relabelling of the theta graph. -/
theorem joint_thetaFin_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop) (p : ℕ) :
    JointCleanCopy G RV RE (thetaFin 2 (by decide) p) ↔
      JointCleanCopy G RV RE (theta 2 (by decide) p) := by
  constructor
  · exact jointCleanCopy_of_copy G RV RE (thetaFinIso 2 (by decide) p).toCopy
  · exact jointCleanCopy_of_copy G RV RE (thetaFinIso 2 (by decide) p).symm.toCopy

/-- The complete bipartite representative of a nonempty two-edge theta
has no isolated vertices. -/
theorem no_isolated_K (p : ℕ) (hp : 0 < p) : ∀ b, ∃ c, (K 2 p).Adj c b := by
  intro b
  cases b with
  | inl i => exact ⟨Sum.inr ⟨0, hp⟩, by simp [K]⟩
  | inr i => exact ⟨Sum.inl (0 : Fin 2), by simp [K]⟩

/-- At zero local vertex bound, every edge-clean copy of a nonempty
finite-labelled `theta_{2,p}` is automatically jointly clean. -/
theorem joint_thetaFin_of_edge_clean_of_vertex_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop) (p : ℕ) (hp : 0 < p)
    (hV : LocallyVertexBounded G RV 0)
    (hcopy : CleanCopy (thetaFin 2 (by decide) p) G RE) :
    JointCleanCopy G RV RE (thetaFin 2 (by decide) p) := by
  have hcopyK : CleanCopy (K 2 p) G RE :=
    cleanCopy_of_copy (thetaTwoIso p).symm.toCopy ((clean_thetaFin_iff G RE p).mp hcopy)
  have hjointK : JointCleanCopy G RV RE (K 2 p) :=
    joint_of_edge_clean_locally_vertex_zero G RV RE (K 2 p) (no_isolated_K p hp) hV hcopyK
  have hjoint : JointCleanCopy G RV RE (theta 2 (by decide) p) :=
    jointCleanCopy_of_copy G RV RE (thetaTwoIso p).toCopy hjointK
  exact (joint_thetaFin_iff G RV RE p).mpr hjoint

/-- The joint all-orders estimate for the finite-labelled theta graph. -/
theorem edges_le_rpow_fin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (p qV qE : ℕ) (hp : 0 < p) (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (thetaFin 2 (by decide) p)) :
    (G.edgeFinset.card : ℝ) ≤ (jointConstant p qV qE : ℝ) *
      (Fintype.card V : ℝ)^(1 + 1/(2 : ℝ)) := by
  apply edges_le_rpow G RV RE p qV qE hp hsymV hsymE hV hE
  intro h
  exact hfree ((joint_thetaFin_iff G RV RE p).mpr h)

/-- A host is admissible when some symmetric, locally bounded vertex and
edge relations forbid a simultaneously conflict-free finite theta. -/
noncomputable def admissibleHosts (p qV qE n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter fun G => ∃ (RV : Fin n → Fin n → Prop) (RE : Sym2 (Fin n) → Sym2 (Fin n) → Prop),
    Std.Symm RV ∧ Std.Symm RE ∧ LocallyVertexBounded G RV qV ∧ LocallyBounded G RE qE ∧
      ¬ JointCleanCopy G RV RE (thetaFin 2 (by decide) p)

/-- Maximum number of host edges over all admissible joint conflicts. -/
noncomputable def robustExtremal (p qV qE n : ℕ) : ℕ :=
  (admissibleHosts p qV qE n).sup fun G => G.edgeFinset.card

/-- Every jointly admissible host contributes to the maximum. -/
theorem card_edges_le_robustExtremal (p qV qE n : ℕ) (G : SimpleGraph (Fin n))
    (RV : Fin n → Fin n → Prop) (RE : Sym2 (Fin n) → Sym2 (Fin n) → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE (thetaFin 2 (by decide) p)) :
    G.edgeFinset.card ≤ robustExtremal p qV qE n := by
  change G.edgeFinset.card ≤ (admissibleHosts p qV qE n).sup (fun H => H.edgeFinset.card)
  have hmem : G ∈ admissibleHosts p qV qE n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, RV, RE, hsymV, hsymE, hV, hE, hfree⟩
  exact Finset.le_sup (f := fun H : SimpleGraph (Fin n) => H.edgeFinset.card) hmem

/-- The explicit upper bound holds uniformly over both relations. -/
theorem robustExtremal_le_rpow (p qV qE : ℕ) (hp : 0 < p) (n : ℕ) :
    (robustExtremal p qV qE n : ℝ) ≤ (jointConstant p qV qE : ℝ) *
      (n : ℝ)^(1 + 1/(2 : ℝ)) := by
  classical
  by_cases h : (admissibleHosts p qV qE n).Nonempty
  · obtain ⟨G, hG, hmax⟩ := Finset.exists_mem_eq_sup (admissibleHosts p qV qE n) h
      (fun G => G.edgeFinset.card)
    obtain ⟨RV, RE, hsymV, hsymE, hV, hE, hfree⟩ := (Finset.mem_filter.mp hG).2
    have hbound := edges_le_rpow_fin G RV RE p qV qE hp hsymV hsymE hV hE hfree
    have heq : robustExtremal p qV qE n = G.edgeFinset.card := hmax
    rw [heq]
    simpa only [Fintype.card_fin] using hbound
  · have hempty : admissibleHosts p qV qE n = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hzero : robustExtremal p qV qE n = 0 := by simp [robustExtremal, hempty]
    rw [hzero, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The simultaneous robust extremal number is `O(n^(3/2))`. -/
theorem robustExtremal_isBigO (p qV qE : ℕ) (hp : 0 < p) :
    (fun n : ℕ => (robustExtremal p qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1 + 1/(2 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (jointConstant p qV qE : ℝ)
  filter_upwards [] with n
  have h₁ : (0 : ℝ) ≤ (robustExtremal p qV qE n : ℝ) := Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ (n : ℝ)^(1 + 1/(2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂] using
    robustExtremal_le_rpow p qV qE hp n

/-- Edge-only avoidance is a special case of joint avoidance: choose the
empty vertex relation. -/
theorem edgeRobust_le_joint (p qV qE n : ℕ) :
    E571ThetaTwoConflict.robustExtremal p qE n ≤ robustExtremal p qV qE n := by
  classical
  change (E571ThetaTwoConflict.admissibleHosts p qE n).sup
    (fun G => G.edgeFinset.card) ≤ robustExtremal p qV qE n
  apply Finset.sup_le
  intro G hG
  obtain ⟨RE, hsymE, hE, hfree⟩ := (Finset.mem_filter.mp hG).2
  let RV : Fin n → Fin n → Prop := fun _ _ => False
  have hsymV : Std.Symm RV := ⟨fun _ _ h => h.elim⟩
  have hV : LocallyVertexBounded G RV qV := by
    intro z v
    simp [RV]
  have hjointfree : ¬ JointCleanCopy G RV RE (thetaFin 2 (by decide) p) := by
    rintro ⟨f, _, he⟩
    exact hfree ⟨f, he⟩
  exact card_edges_le_robustExtremal p qV qE n G RV RE hsymV hsymE hV hE hjointfree

/-- With zero local vertex-conflict bound, the joint and edge-only robust
extremal numbers coincide for every nonempty theta. -/
theorem robustExtremal_vertex_zero_eq (p qE n : ℕ) (hp : 0 < p) :
    robustExtremal p 0 qE n = E571ThetaTwoConflict.robustExtremal p qE n := by
  classical
  apply Nat.le_antisymm _ (edgeRobust_le_joint p 0 qE n)
  change (admissibleHosts p 0 qE n).sup (fun G => G.edgeFinset.card) ≤ _
  apply Finset.sup_le
  intro G hG
  obtain ⟨RV, RE, _, hsymE, hV, hE, hfree⟩ := (Finset.mem_filter.mp hG).2
  have hfreeE : ¬ CleanCopy (thetaFin 2 (by decide) p) G RE := by
    intro hc
    exact hfree (joint_thetaFin_of_edge_clean_of_vertex_zero G RV RE p hp hV hc)
  exact E571ThetaTwoConflict.card_edges_le_robustExtremal p qE n G RE hsymE hE hfreeE

/-- The ordinary extremal number is recovered when both local bounds are
zero. -/
theorem robustExtremal_zero_eq (p n : ℕ) (hp : 0 < p) :
    robustExtremal p 0 0 n = SimpleGraph.extremalNumber n (thetaFin 2 (by decide) p) := by
  rw [robustExtremal_vertex_zero_eq p 0 n hp, E571ThetaTwoConflict.robustExtremal_zero_eq]

/-- The upper bound is sharp for `p ≥ 2`: the edge-only problem already
has a matching four-cycle lower bound. -/
theorem robustExtremal_isTheta (p qV qE : ℕ) (hp : 2 ≤ p) :
    (fun n : ℕ => (robustExtremal p qV qE n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ)^(1 + 1/(2 : ℝ))) := by
  constructor
  · exact robustExtremal_isBigO p qV qE (by omega)
  · have hmono :
        (fun n : ℕ => (E571ThetaTwoConflict.robustExtremal p qE n : ℝ)) =O[atTop]
          (fun n : ℕ => (robustExtremal p qV qE n : ℝ)) := by
      apply Asymptotics.isBigO_of_le
      intro n
      have h : (E571ThetaTwoConflict.robustExtremal p qE n : ℝ) ≤
          (robustExtremal p qV qE n : ℝ) := by
        exact_mod_cast edgeRobust_le_joint p qV qE n
      simpa [Real.norm_eq_abs] using h
    exact (E571ThetaTwoConflict.robustExtremal_isTheta p qE hp).2.trans hmono

/-- The finite-labelled nonempty theta is diameter two, via its explicit
isomorphism with the complete bipartite graph. -/
theorem diameterTwo_thetaFin (p : ℕ) (hp : 0 < p) :
    DiameterTwo (thetaFin 2 (by decide) p) :=
  diameterTwo_of_iso (thetaFinIso 2 (by decide) p)
    (diameterTwo_of_iso (thetaTwoIso p).symm (diameterTwo_K p hp))

/-- The generic edge-extremal definition specializes to the theta one. -/
theorem generic_edgeExtremal_eq (p q n : ℕ) :
    E571DiameterTwoConflict.edgeExtremal (thetaFin 2 (by decide) p) q n =
      E571ThetaTwoConflict.robustExtremal p q n := rfl

/-- The generic joint-extremal definition specializes to the theta one. -/
theorem generic_jointExtremal_eq (p qV qE n : ℕ) :
    E571DiameterTwoConflict.jointExtremal (thetaFin 2 (by decide) p) qV qE n =
      robustExtremal p qV qE n := rfl

/-- An independent application of the general diameter-two transfer
recovers the joint theta asymptotic upper bound from the edge-only one. -/
theorem joint_bigO_via_generic_transfer (p qV qE : ℕ) (hp : 0 < p) :
    (fun n : ℕ => (robustExtremal p qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1 + 1/(2 : ℝ))) := by
  have hedge : (fun n : ℕ => (E571DiameterTwoConflict.edgeExtremal
      (thetaFin 2 (by decide) p) (qE+2*qV+2) n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1 + 1/(2 : ℝ))) := by
    simpa only [generic_edgeExtremal_eq] using
      E571ThetaTwoConflict.robustExtremal_isBigO p (qE+2*qV+2) hp
  have h := E571DiameterTwoConflict.joint_isBigO_of_edge_isBigO
    (thetaFin 2 (by decide) p) (diameterTwo_thetaFin p hp) qV qE
    (1 + 1/(2 : ℝ)) (by norm_num) hedge
  simpa only [generic_jointExtremal_eq] using h

end E571ThetaTwoJointConflict
