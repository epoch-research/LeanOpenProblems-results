import Submission.Induction
import Submission.Targets
import Submission.NearTargets
import Submission.CutPartition
import Submission.SpokeRouter
import Submission.OuterResidue

/-!
# Assembly of the dense induction step

The quotient recursion is lifted through the reservoir left by the first router. Only
edges actually used by these two routers are deleted before calling the relative
near-dense step. Its unpaid edge set is the second recursive call.
-/

namespace EG
open CoreLadder OuterNumbers
universe u

private def outerCost : ℕ := 100 + 1000 * comparisonConstant

private theorem quotient_lt_parent {n s t H Q : ℕ} (hs : 0 < s) (hsn : s ≤ n)
    (hQ : Q ≤ n - s + H + t) (hsmall : t + H ≤ s / 4) : Q < n := by omega

private theorem pool_lt_parent {n s b : ℕ} (hs : 0 < s) (hsn : s ≤ n)
    (hb : 50 * b ≤ s) : b < n := by omega

/-- The budget in precisely the order of `ModelPacket.glue`: first routes, lifted
quotient, then the paid and recursive parts of the residual graph. -/
private theorem pay_outer {n s c q b : ℕ} {C : ℝ} (hC : 8 * (outerCost : ℝ) ≤ C)
    (hsize : (q : ℝ) + b ≤ (n : ℝ) - (s : ℝ) / 4) (hc : c ≤ comparisonConstant * s) :
    100*s + phiBudget C q + (1000*c + phiBudget C b) ≤ phiBudget C n := by
  have hcost : 100*s + 1000*c ≤ outerCost * s := calc
    _ ≤ 100*s + 1000*(comparisonConstant*s) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
    _ = _ := by rw [outerCost, Nat.add_mul, Nat.mul_assoc]
  have hpay := phiBudget_two_children ((by positivity : (0 : ℝ) ≤ 8 * (outerCost : ℝ)).trans hC)
    (Nat.cast_nonneg s) hC hsize (show ((100*s + 1000*c : ℕ) : ℝ) ≤ (outerCost : ℝ) * s by
      exact_mod_cast hcost)
  simpa only [add_assoc, add_left_comm, add_comm] using hpay

/-- A full part of the initial partition remains cut-dense after the first routes.
This concerns the graph induced on `D`, not merely the global edge deletion. -/
private theorem cut_after_first {V : Type u} [DecidableEq V] {E U : Finset (Sym2 V)}
    {A D : Finset V} {n z m : ℕ} (h : Hyp n z m) (hAD : A ⊆ D) (hA : n ≤ 2*z*A.card)
    (hd : CutDense (OuterResidue.graph E) A (partDensity z))
    (hU : ∀ x, RouteBatch.edgeDegree U x ≤ 2*Λ n z + R n z) :
    CutDense (OuterResidue.graph (OuterResidue.inside E D \ U)) A (partDensity z / 2) := by
  apply OuterResidue.cutDense_inside_sdiff hAD hd (fun v _ ↦ hU v)
  have hd0 : 0 ≤ partDensity z := by unfold partDensity; positivity
  have hm := h.cut_margin (u := (A.card : ℝ)) (by exact_mod_cast hA)
    (h.dMin_le_half_partDensity.trans (by linarith only [hd0] : partDensity z / 2 ≤ partDensity z))
  unfold Dcap at hm
  push_cast at hm ⊢
  linarith only [hm, Nat.cast_nonneg (α := ℝ) (Zcap n z), Nat.cast_nonneg (α := ℝ) (Λ n z),
    Nat.cast_nonneg (α := ℝ) (R n z)]

private theorem finish_ladder (first : FirstStep.{u}) (near : NearStep.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {S X D : Finset V} {E : Finset (Sym2 V)}
    (hOn : On S E) {z : ℕ} (hz : 10000 ≤ z)
    (lad : Ladder (OuterResidue.graph E) S 1001 comparisonConstant z X D)
    {C : ℝ} (hC : 8 * (outerCost : ℝ) ≤ C)
    (ih : ∀ (T : Finset V) (F : Finset (Sym2 V)), T.card < S.card → On T F →
      Part F.val (phiBudget C T.card)) : Part E.val (phiBudget C S.card) := by
  classical
  let G := OuterResidue.graph E
  let B := DenseBoundary.ofOnLadder hOn lad
  have h : Hyp S.card z B.mOut := of_ladder hz lad.scale_upper (B.ladder_bounds lad).1
  have hH : B.H.card ≤ B.mOut / R S.card z := B.high_div_of_pos h.R_pos
  have hsn : X.card ≤ S.card := Finset.card_le_card (lad.inner_subset.trans lad.outer_subset)
  have hs : 0 < X.card := lad.inner_nonempty.card_pos
  have hzR : 0 < (z : ℝ) := Nat.cast_pos.mpr h.z_pos
  have hdeg (x) (hx : x ∈ X) : (S.card : ℝ) / z ≤ degreeOn G X x := by
    apply (div_le_iff₀ hzR).2
    rw [mul_comm]
    exact_mod_cast lad.inner_degree x hx
  -- The partition is of the *inner* core, with threshold set by the *parent* order.
  obtain ⟨P, hcount, hparts⟩ := cutDensePartition_with_count G X (partDensity z) ((S.card : ℝ)/z)
    (by unfold partDensity; positivity) hdeg
  have ht := h.part_count hsn le_rfl hcount
  have horder (A) (ha : A ∈ P.parts) := h.part_order hsn le_rfl (hparts A ha).2
  obtain ⟨bd⟩ := first B z P hz h.scale rfl lad ht horder (fun A ha ↦ (hparts A ha).1)
  let M := B.model P bd.F bd.port bd.leaves bd.ports
  have q : B.ModelPacket P bd.F bd.port M := B.model_packet _ _ _ _ _
  let Q := M.W ∪ M.T
  have hQ : Q.card ≤ S.card - X.card + B.H.card + P.parts.card := q.ground_le
  have hsmall := h.quot_slack lad.scale_size ht hH
  have pQ := ih Q M.quotientEdges (quotient_lt_parent hs hsn hQ hsmall) q.quotient_on
  -- Lift the quotient partition, spending edges only from the residual full clusters.
  have hI : OuterResidue.inside E D = B.inside := OuterResidue.inside_eq_induced hOn
  have hcut (A) (ha : A ∈ P.parts) : CutDense (B.residualGraph bd.used) A (partDensity z / 2) := by
    change CutDense (OuterResidue.graph (B.inside \ bd.used)) A _
    rw [← hI]
    exact cut_after_first h ((P.subset ha).trans lad.inner_subset) (horder A ha) (hparts A ha).1 bd.degree_le
  let μ := (S.card : ℝ) / (2*(z : ℝ))
  have hμ : (S.card : ℝ) ≤ 2*(z : ℝ)*μ := by
    dsimp [μ]; field_simp; exact le_rfl
  have hd1 : partDensity z / 2 ≤ 1 := by
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z from h.z_pos)
    unfold partDensity
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
    linarith only [hz1]
  obtain ⟨U,hU,hdegU,_,support,_,pLift⟩ := SpokeRouter.liftAllowed M (B.residualGraph bd.used)
    P.part B.H (B.reservoir bd.used) (partDensity z / 2) μ
    q.heavy_outside (fun r _ ↦ q.C_eq r) (fun _ _ _ _ _ _ hab ↦ B.residual_adj.mp hab)
    (h.dMin_pos.trans_le h.dMin_le_half_partDensity) hd1 (fun r hr ↦ hcut _ (q.full_mem hr))
    (fun r hr ↦ h.cluster_two (horder _ (q.full_mem hr)))
    (fun r hr ↦ (h.part_lower hsn le_rfl).trans (hparts _ (q.full_mem hr)).2)
    q.load q.leaf_count (h.oracle_length h.dMin_le_half_partDensity) h.Λ_pos (h.spoke_cap hH le_rfl)
    (h.spoke_room hμ h.dMin_le_half_partDensity) pQ
  -- The two actual used sets are supported on X, so annular vertices lose no neighbors.
  have hX₁ := B.on_X_of_subset bd.inside
  have hX₂ := B.on_X_of_subset (q.used_subset_X hU fun e he ↦ (support e he).2)
  let Z := B.reservoir (bd.used ∪ U)
  have hZ : OuterResidue.dE E D bd.used U = Z := congrArg (· \ (bd.used ∪ U)) hI
  have hDdeg := OuterResidue.retained_degree (E := E) h lad.inner_subset
    (fun e he ↦ (hX₁ e he).2) (fun e he ↦ (hX₂ e he).2) lad.inner_degree lad.outer_degree
    bd.degree_le hdegU
  rw [hZ] at hDdeg
  have hDsize := (h.next_size lad.scale_size lad.scale_upper).trans (Finset.card_le_card lad.inner_subset)
  obtain ⟨T,F,hpool,hF,hTF,pNear⟩ := near D Z (z^200) poolK (by decide) h.poolK_le_next
    (hz.trans (Nat.le_self_pow (by decide : 200 ≠ 0) z)) hDsize (B.reservoir_on _)
    (fun x hx ↦ (Finset.card_le_card lad.outer_subset).trans (hDdeg x hx))
  have hT := pool_child_of_mul (s := X.card) lad.comparable hpool
  have pT := ih T F (pool_lt_parent hs hsn hT) hTF
  have pZ : Part Z.val (1000*D.card + phiBudget C T.card) := by
    simpa only [Finset.sdiff_val, tsub_add_cancel_of_le (Finset.val_le_iff.mpr hF)] using pNear.add pT
  have hin : bd.used ⊆ B.inside := bd.inside.trans (inducedEdges_mono G lad.inner_subset)
  exact (q.glue bd.exact_edges hin hU bd.partition pLift pZ).mono
    (pay_outer hC (child_orders hsn hQ hsmall hT) lad.comparable)

/-- First-phase boundary routing and the relative near-dense step suffice for the
uniform dense inductive step, in the same universe as the two components. -/
theorem dense_of_components (first : FirstStep.{u}) (near : NearStep.{u}) :
    ∃ K0 N0, DenseHL.{u} K0 N0 := by
  refine ⟨8 * (outerCost : ℝ), threshold 1001, ?_⟩
  intro V _ _ S E hOn hn hd C hC ih
  obtain ⟨z,X,D,lad⟩ := ladder_at_of_real_log (OuterResidue.graph E) S hn
    (by rwa [edgeCount_fromEdgeSet S E hOn])
  have hz : 10000 ≤ z := (by decide : 10000 ≤ 3^32).trans
    ((Nat.pow_le_pow_left (three_le_log hn) 32).trans lad.scale_lower)
  exact finish_ladder first near hOn hz lad hC ih

end EG
