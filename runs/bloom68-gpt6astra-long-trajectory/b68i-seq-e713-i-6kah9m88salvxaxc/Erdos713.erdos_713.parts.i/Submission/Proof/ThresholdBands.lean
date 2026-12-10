import Submission.Proof.ThresholdPaths

/-! Frozen ORIGINAL memberships with CURRENT all-root prices. No threshold
relation is recomputed after either physical cut. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset SimpleGraph
open scoped Classical
namespace InitialThreshold
noncomputable section
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

lemma frozen_antitone (G : SimpleGraph V) {u v : ℝ} (hvu : v ≤ u) :
    Retune713.frozen G u ≤ Retune713.frozen G v := by
  intro x z h
  refine ⟨h.1, le_trans ?_ h.2⟩
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right hvu (Real.sqrt_nonneg _)

/-- Original pairs whose codegree lies between two exact ceil thresholds. -/
def frozenBand (G : SimpleGraph V) (u v : ℝ) : Finset (Sym2 V) :=
  (Retune713.frozen G v).edgeFinset \ (Retune713.frozen G u).edgeFinset

/-- Distinct consecutive bands are literally disjoint sets of ORIGINAL pairs. -/
lemma frozenBands_disjoint (G : SimpleGraph V) (t : ℕ → ℝ) (ht : Antitone t)
    {i j : ℕ} (hij : i < j) :
    Disjoint (frozenBand G (t i) (t (i+1))) (frozenBand G (t j) (t (j+1))) := by
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  have hsub : (Retune713.frozen G (t (i+1))).edgeFinset ⊆
      (Retune713.frozen G (t j)).edgeFinset :=
    SimpleGraph.edgeFinset_mono (frozen_antitone G (ht (by omega)))
  exact (mem_sdiff.mp hpj).2 (hsub (mem_sdiff.mp hpi).1)

lemma frozenBand_price (G J : SimpleGraph V) {u v : ℝ} (hvu : v ≤ u) :
    rootPrice J (frozenBand G u v) =
      rootPrice J (Retune713.frozen G v).edgeFinset -
        rootPrice J (Retune713.frozen G u).edgeFinset := by
  exact sum_sdiff_eq_sub (SimpleGraph.edgeFinset_mono (frozen_antitone G hvu))

/-- Exact telescoping certifies the disjoint-band price ledger. -/
lemma frozenBands_price (G J : SimpleGraph V) (t : ℕ → ℝ) (ht : Antitone t) (m : ℕ) :
    (∑ i ∈ range m, rootPrice J (frozenBand G (t i) (t (i+1)))) =
      rootPrice J (Retune713.frozen G (t m)).edgeFinset -
        rootPrice J (Retune713.frozen G (t 0)).edgeFinset := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, frozenBand_price G J (ht (Nat.le_succ m))]
    ring

/-- Some original band is cheap at the CURRENT physical prices. -/
theorem exists_cheap_band (G J : SimpleGraph V) (t : ℕ → ℝ) (ht : Antitone t)
    {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hprice : rootPrice J (Retune713.frozen G (t m)).edgeFinset ≤ (m : ℝ) * q) :
    ∃ i ∈ range m, rootPrice J (frozenBand G (t i) (t (i+1))) ≤ q := by
  apply exists_le_of_sum_le (s := range m) (f := fun i => rootPrice J (frozenBand G (t i) (t (i+1))))
    (g := fun _ => q) (nonempty_range_iff.mpr hm.ne')
  rw [frozenBands_price G J t ht]
  simp only [sum_const, card_range, nsmul_eq_mul]
  linarith [rootPrice_nonneg J (Retune713.frozen G (t 0)).edgeFinset]

/-- Killing a band leaves every off-B endpoint pair capped by the NEXT
threshold: inside the next relation it has no roots at all; outside it the
original-host exact-ceil estimate applies. This is stronger than PathCap. -/
theorem bandCut_off_cap {G J : SimpleGraph V} (hJG : J ≤ G) {u v : ℝ}
    (hv : 0 ≤ v) (x z : V) (hne : x ≠ z)
    (hoff : ¬(Retune713.frozen G u).Adj x z) :
    (Gibbs713.codegree (J.deleteEdges (rootCut J (frozenBand G u v))) x z : ℝ) ≤
      v * Real.sqrt (Fintype.card V) := by
  let P := frozenBand G u v
  let H := J.deleteEdges (rootCut J P)
  by_cases hin : (Retune713.frozen G v).Adj x z
  · have hp : s(x,z) ∈ P :=
      mem_sdiff.mpr ⟨mem_edgeFinset.mpr hin, fun h => hoff (mem_edgeFinset.mp h)⟩
    have hz : Gibbs713.codegree H x z = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact rootCut_kills J P hp r
        ((Sector713.isWedge_mk H x z r).mpr
          ⟨hne, (Gibbs713.mem_commonRoots H x z r).mp hr⟩)
    change (Gibbs713.codegree H x z : ℝ) ≤ _
    rw [hz, Nat.cast_zero]
    exact mul_nonneg hv (Real.sqrt_nonneg _)
  · apply le_of_lt
    exact Retune713.off_frozen_codegree_real ((J.deleteEdges_le _).trans hJG) v x z hne
      (fun h => hin (mem_edgeFinset.mp h))

lemma bandCut_pathCap {G J : SimpleGraph V} (hJG : J ≤ G) {u v : ℝ} (hv : 0 ≤ v) :
    PathCap (J.deleteEdges (rootCut J (frozenBand G u v))) (Retune713.frozen G u)
      (v * Real.sqrt (Fintype.card V)) := by
  intro b a c _ _ hac hnac
  exact bandCut_off_cap hJG hv a c hac hnac

end
end InitialThreshold
