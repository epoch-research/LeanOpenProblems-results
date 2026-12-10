import Submission.EarNumbers
import Submission.CutExecOracle
import Submission.PoorPlan
import Submission.PoorEdges
import Submission.EarExecute
import Submission.NearTargets

/-! Removal of intercomponent edges, paying the ear routing while preserving the internal cuts. -/
namespace EG
open Finset SimpleGraph EarNumbers NearNums PoorEdges
universe u

private theorem cut_loss {V : Type u} [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (U : Finset (Sym2 V)) {A B : Finset V}
    {D : ℕ} (hi : ∀ v, (U.filter (v ∈ ·)).card ≤ D)
    (hkeep : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → s(a,b) ∉ U → H.Adj a b) :
    cut G A B ≤ cut H A B + A.card * D := by
  classical
  let F := fromEdgeSet (U : Set (Sym2 V))
  have sub : Rel.interedges G.Adj A B ⊆ Rel.interedges H.Adj A B ∪ Rel.interedges F.Adj A B := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,he⟩ := Rel.mk_mem_interedges_iff.mp hab
    by_cases h : s(a,b) ∈ U
    · exact mem_union_right _ (Rel.mk_mem_interedges_iff.mpr ⟨ha,hb,(fromEdgeSet_adj _).mpr ⟨h,he.ne⟩⟩)
    · exact mem_union_left _ (Rel.mk_mem_interedges_iff.mpr ⟨ha,hb,hkeep _ ha _ hb he h⟩)
  have ub : (Rel.interedges F.Adj A B).card ≤ A.card * D := by
    rw [Rel.interedges_eq_biUnion]
    calc _ ≤ _ := card_biUnion_le
         _ ≤ ∑ _ ∈ A, D := by
           apply sum_le_sum
           intro a _
           simp only [card_map]; exact (RouteMany.degreeOn_le_incidence U B a).trans (hi a)
         _ = _ := by simp
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left ub _))

private theorem residual_density {V : Type u} [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {C : Finset V} {d : ℝ} (hd : 0 ≤ d)
    (hg : CutDense G C d) (U : Finset (Sym2 V)) {D : ℕ}
    (hi : ∀ v, (U.filter (v ∈ ·)).card ≤ D)
    (hkeep : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → s(a,b) ∉ U → H.Adj a b)
    (hD : (D : ℝ) < d*C.card / 8) : CutDense H C (d/2) := by
  classical
  have comm (J : SimpleGraph V) [DecidableRel J.Adj] (A B : Finset V) : cut J A B = cut J B A := by
    have := J.symm
    exact Rel.card_interedges_comm (r := J.Adj) A B
  intro A hA
  let B := C \ A
  have hB : B ⊆ C := sdiff_subset
  have hG := hg A hA
  change d * A.card * (B.card : ℝ) ≤ cut G A B at hG
  change d/2 * A.card * (B.card : ℝ) ≤ cut H A B
  have hsum : (A.card : ℝ) + B.card = C.card := by exact_mod_cast Nat.add_comm _ _ |>.trans (Finset.card_sdiff_add_card_eq_card hA)
  have hcap (A' B' : Finset V) (ha : A' ⊆ C) (hb : B' ⊆ C) :
      (cut G A' B' : ℝ) ≤ cut H A' B' + (A'.card : ℝ) * D := by
    exact_mod_cast cut_loss G H U hi (fun a ha' b hb' => hkeep a (ha ha') b (hb hb'))
  rcases le_total (A.card : ℝ) (B.card : ℝ) with h|h
  · have h' := mul_nonneg hd (sub_nonneg.mpr h)
    have hD' : (D : ℝ) ≤ d/2 * B.card := by nlinarith only [hD, h', congrArg (d * ·) hsum]
    have hA0 : 0 ≤ (A.card : ℝ) := by positivity
    nlinarith only [hG, hcap A B hA hB, mul_le_mul_of_nonneg_left hD' hA0]
  · have hs := hcap B A hB hA
    rw [comm G B A, comm H B A] at hs
    have h' := mul_nonneg hd (sub_nonneg.mpr h)
    have hD' : (D : ℝ) ≤ d/2 * A.card := by nlinarith only [hD, h', congrArg (d * ·) hsum]
    have hB0 : 0 ≤ (B.card : ℝ) := by positivity
    nlinarith only [hG, hs, mul_le_mul_of_nonneg_left hD' hB0]

/-- Uniform relative-dense cleanup on the components of the rich pair graph. -/
theorem poor_step : PoorStep.{u} := by
  classical
  intro V instF instD S E z P hOn hz hn ht hu hd
  let w := S.card*z^40
  let F := poor P E w
  let B := bounds (k := 2) le_rfl (by omega : 2 ≤ z) (by omega) hn
  have hM : F.card ≤ M S.card z := (card_poor_le P E w hOn).trans (B.poor_edges ht)
  obtain ⟨p,hp,hpe,hcost,hj,hl⟩ := poorPlan P F (poor_on P E w hOn) B.R_pos
  have hc := hcost.trans (poor_cost B ht hM (poorHigh_card S F (R S.card z)))
  have oracle := RouteMany.oracle_of_cutDense_parts (Zcap := poorZcap S.card z) (D := T0 S.card z)
    P Subset.rfl (d z) B.density.1 B.density.2 (fun C hC => ⟨B.cluster_two (hu C hC), hd C hC⟩)
    B.poor_length (fun C hC => B.poor_room (hu C hC) le_rfl)
  obtain ⟨U,hpart,_,hreg,_,hinc⟩ := p.execute hp (fun c => P.subset c.property) hl
    B.cap0_pos le_rfl (poor_execute_room B hM hj) oracle
  have st := nearSetup_of_routed P E w U hreg
  refine ⟨⟨residual P E w U, st.sub, ?_, richGraph P E w, st.parts, ?_, st.rich, st.connected⟩⟩
  · rw [st.paid_eq, ← hpe]
    obtain ⟨Q,hQ,hE,hk⟩ := hpart
    exact ⟨Q,hQ,hE,hk.trans (hc.trans (by omega))⟩
  · intro C hC
    have h := residual_density (graph E) (graph (residual P E w U)) B.density.1.le
      (hd C hC) U hinc (st.keep C hC) (B.deletion_room (hu C hC))
    rwa [show d z / 2 = 1 / (4*(z:ℝ)) by unfold d; rw [div_div]; congr 1; ring] at h
end EG
