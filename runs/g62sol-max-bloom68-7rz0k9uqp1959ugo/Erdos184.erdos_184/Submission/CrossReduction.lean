import Submission.CrossReductionStage
import Submission.ReductionInterface

/-! Iterate the crossing-edge reduction over a partition into independent clusters. -/

namespace Erdos184

open SimpleGraph CutDense
open scoped BigOperators

universe u

namespace CrossReduction

variable {V : Type u} [DecidableEq V]

/-- Every edge of the added graph is internal to one of the given parts. -/
def Localized (U : SimpleGraph V) (Q : Finset (Finset V)) : Prop :=
  ∀ ⦃v z⦄, U.Adj v z → ∃ W ∈ Q, v ∈ W ∧ z ∈ W

private theorem card_kept_sdiff {s W B C : Finset V} {w : V}
    (hw : w ∈ W \ B) (hwC : w ∉ C) :
    (kept s W B w \ (C \ B)).card = (s \ ((W ∪ C) \ B)).card + 1 := by
  have hwC' : w ∉ C \ B := fun h ↦ hwC (Finset.sdiff_subset h)
  have hs : kept s W B w \ (C \ B) = insert w (s \ ((W ∪ C) \ B)) := by
    rw [kept, Finset.insert_sdiff_of_notMem _ hwC', Finset.union_sdiff_distrib,
      Finset.sdiff_union_distrib, Finset.sdiff_sdiff_left']
  rw [hs, Finset.card_insert_of_notMem]
  exact fun h ↦ (Finset.mem_sdiff.mp h).2
    (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hw).1,
      (Finset.mem_sdiff.mp hw).2⟩)

/-- Vertex-disjoint supports allow the two degree bounds to be reused, not added. -/
private theorem degreeIn_local_sup_le [Fintype V] {Y U : SimpleGraph V} {W t : Finset V}
    {v : V} {d : ℕ} (hY : On Y (Finset.univ \ W)) (hU : On U W)
    (hYv : degreeIn Y t v ≤ d) (hUv : degreeIn U t v ≤ d) :
    degreeIn (Y ⊔ U) t v ≤ d := by
  classical
  have heq (G J : SimpleGraph V) (h : ∀ z, ¬ G.Adj v z) :
      degreeIn (G ⊔ J) t v = degreeIn J t v := by
    unfold degreeIn
    congr 1
    ext z
    simp [sup_adj, h z]
  by_cases hv : v ∈ W
  · rw [heq Y U (fun _ h ↦ (Finset.mem_sdiff.mp (hY h).1).2 hv)]
    exact hUv
  · rw [sup_comm Y U, heq U Y (fun _ h ↦ hv (hU h).1)]
    exact hYv

/-- Process any remaining disjoint family. The ports of earlier parts may still be in `B`;
only ports in the union of the remaining parts affect the current support count. -/
theorem reduce_parts [Fintype V] (Q : Finset (Finset V)) {B : Finset V} {H : SimpleGraph V}
    {α Λ : ℝ} {L D T b M : ℕ} (hdisjoint : (Q : Set (Finset V)).PairwiseDisjoint id)
    (budget : Budget B.card α Λ L D T b M) {s : Finset V} {F : SimpleGraph V}
    (hF : On F s) (hparts : ∀ W ∈ Q, ClusterInput F H s B W α Λ D M) :
    ∃ (s' : Finset V) (R : SimpleGraph V), s' ⊆ s ∧ On R s' ∧
      s'.card = (s \ (Q.biUnion id \ B)).card + Q.card ∧ edgeCount R ≤ edgeCount F ∧
      ∀ k : ℝ, Packed R k → ∃ U ≤ H, Localized U Q ∧
        (∀ t v, degreeIn U t v ≤ D + 2 * T) ∧
        Packed (F ⊔ U) (k + ∑ W ∈ Q, ((W.card : ℝ) + (M : ℝ) / b)) := by
  classical
  induction Q using Finset.induction_on generalizing s F with
  | empty =>
    refine ⟨s, F, Finset.Subset.rfl, hF, by simp, le_rfl, ?_⟩
    intro k hk
    exact ⟨⊥, bot_le, by simp [Localized], by simp [degreeIn], by simpa using hk⟩
  | @insert W Q hWnot ih =>
    have hW := hparts W (Finset.mem_insert_self _ _)
    have hmem ⦃J⦄ (hJ : J ∈ Q) : J ∈ insert W Q := Finset.mem_insert_of_mem hJ
    have hWJ {J} (hJ : J ∈ Q) : Disjoint W J :=
      hdisjoint (Finset.mem_insert_self _ _) (hmem hJ) (ne_of_mem_of_not_mem hJ hWnot).symm
    have hJout ⦃J v⦄ (hJ : J ∈ Q) (hv : v ∈ J) : v ∉ W :=
      fun hvW ↦ Finset.disjoint_left.mp (hWJ hJ) hvW hv
    obtain ⟨w, R₁, step⟩ := one_cluster hF hW budget
    have hparts' (J) (hJ : J ∈ Q) : ClusterInput R₁ H (kept s W B w) B J α Λ D M := by
      have hj := hparts J (hmem hJ)
      refine ⟨fun _ hv ↦ mem_kept_of_notMem (hj.subset hv) (hJout hJ hv), ?_,
        hj.nonempty, hj.capacity, hj.dense, hj.margin,
        (step.outside_cross J (hWJ hJ) hj.independent).trans hj.cross, ?_⟩
      · intro v z hv hz hadj
        exact hj.independent hv hz ((step.outside_adj (hJout hJ hv) (hJout hJ hz)).mp hadj)
      · intro v hv
        exact (step.outside_degree (hJout hJ (Finset.sdiff_subset hv))).trans (hj.degree v hv)
    have hdisjoint' : (Q : Set (Finset V)).PairwiseDisjoint id :=
      fun _ hJ _ hK hne ↦ hdisjoint (hmem hJ) (hmem hK) hne
    obtain ⟨s', R, hs', hR, hcard, hcount, hlift⟩ := ih hdisjoint' step.on hparts'
    have hwQ : w ∉ Q.biUnion id := by
      intro hwQ
      obtain ⟨J, hJ, hwJ⟩ := Finset.mem_biUnion.mp hwQ
      exact hJout hJ hwJ (Finset.sdiff_subset step.center_mem)
    have hcard' : s'.card = (s \ ((insert W Q).biUnion id \ B)).card + (insert W Q).card := by
      rw [hcard, Finset.biUnion_insert, Finset.card_insert_of_notMem hWnot,
        card_kept_sdiff step.center_mem hwQ]
      simp only [id_eq]
      omega
    refine ⟨s', R, hs'.trans (kept_subset hW.subset step.center_mem), hR, hcard',
      hcount.trans step.edgeCount_le, ?_⟩
    intro k hk
    obtain ⟨Y, hYH, hYloc, hYdeg, hYpack⟩ := hlift k hk
    have hYout : On Y (Finset.univ \ W) := by
      intro v z h
      obtain ⟨J, hJ, hv, hz⟩ := hYloc h
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hJout hJ hv⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hJout hJ hz⟩⟩
    -- Lift the whole packing, including edges on original vertices of later clusters.
    obtain ⟨U, hUH, hUon, hUdeg, hUpack⟩ := step.lift Y hYout _ hYpack
    have hUW : On U W := fun {_ _} h ↦
      ⟨Finset.sdiff_subset (hUon h).1, Finset.sdiff_subset (hUon h).2⟩
    refine ⟨Y ⊔ U, sup_le hYH hUH, ?_,
      fun t v ↦ degreeIn_local_sup_le hYout hUW (hYdeg t v) (hUdeg t v), ?_⟩
    · rintro v z (h | h)
      · obtain ⟨J, hJ, hv, hz⟩ := hYloc h
        exact ⟨J, hmem hJ, hv, hz⟩
      · exact ⟨W, Finset.mem_insert_self _ _, (hUW h).1, (hUW h).2⟩
    · rw [← sup_assoc, Finset.sum_insert hWnot]
      convert hUpack using 1
      ac_rfl

end CrossReduction

/-- Pair and route the crossing edges cluster by cluster, then undo the contractions
in reverse order to lift any packing of the final working graph. -/
theorem crossingPrinciple : CrossingPrinciple.{u} := by
  intro V _ _ F H s C B P α Λ L D T b M hF hCs hBC hind hP hdeg hα hL hb hT hd hs
  have hparts (W) (hW : W ∈ P.parts) : CrossReduction.ClusterInput F H s B W α Λ D M := by
    obtain ⟨hA, hcap, hdense, hΛ, hM⟩ := hP W hW
    exact ⟨(P.subset hW).trans hCs, hind W hW, hA, hcap, hdense, hΛ, hM,
      fun v hv ↦ hdeg v (Finset.mem_sdiff.mpr
        ⟨P.subset hW (Finset.sdiff_subset hv), (Finset.mem_sdiff.mp hv).2⟩)⟩
  obtain ⟨s', R, hs', hR, hcard, hcount, hlift⟩ :=
    CrossReduction.reduce_parts P.parts P.disjoint ⟨hα, hL, hb, hT, hd, hs⟩ hF hparts
  have hdisj : Disjoint (s \ C) B := disjoint_sdiff_self_left.mono_right hBC
  rw [P.biUnion_parts, Finset.sdiff_sdiff_eq_sdiff_union (hBC.trans hCs),
    Finset.card_union_of_disjoint hdisj] at hcard
  refine ⟨s', R, hs', hR, hcard, hcount, ?_⟩
  intro k hk
  obtain ⟨U, hUH, hloc, hUdeg, hUpack⟩ := hlift k hk
  refine ⟨U, hUH, ?_, ?_, hloc, hUdeg s, ?_⟩
  · intro v z h
    obtain ⟨W, hW, hv, hz⟩ := hloc h
    exact ⟨P.subset hW hv, P.subset hW hz⟩
  · rw [← disjoint_edgeSet]
    refine Set.disjoint_left.mpr fun e ↦ e.inductionOn fun v z hf hu ↦ ?_
    obtain ⟨W, hW, hv, hz⟩ := hloc (U.mem_edgeSet.mp hu)
    exact hind W hW hv hz (F.mem_edgeSet.mp hf)
  · have hsum : (∑ W ∈ P.parts, (W.card : ℝ)) = (C.card : ℝ) := by
      exact_mod_cast P.sum_card_parts
    have hcost : (∑ W ∈ P.parts, ((W.card : ℝ) + (M : ℝ) / b)) =
        (C.card : ℝ) + (P.parts.card : ℝ) * (M : ℝ) / b := by
      rw [Finset.sum_add_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    simpa only [hcost, ← add_assoc] using hUpack

end Erdos184
