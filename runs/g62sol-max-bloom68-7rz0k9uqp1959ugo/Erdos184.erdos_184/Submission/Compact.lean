import Submission.CompactCore
import Submission.ReductionInterface

/-!
# Compact density reduction

We apply the crossing reduction to edges outside the graph reserved on the core and
its heavy attachments. The reserved edges not used by the lift are packed separately
using the high-minimum-degree bound.
-/

namespace Erdos184

open SimpleGraph CutDense CoreThreshold CoreThreshold.LocalRouting Erdos184.Compact

universe u

/-- The crossing reduction and the high-minimum-degree packing bound give the local
reduction, with the extra pieces bounded linearly in the order retired. -/
theorem compactPrinciple_of (hCross : CrossingPrinciple.{u}) (hHigh : HighMinBound.{u}) :
    CompactPrinciple.{u} := by
  classical
  obtain ⟨J, hJ⟩ := exists_selection_with_routing_budget.{u}
  obtain ⟨Khd, hKhd, hpackHd⟩ := hHigh
  let K₀ : ℝ := 2 + Khd * (1 + (growthFactor : ℝ))
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨J, 2 * K₀, mul_nonneg (by norm_num) hK₀, ?_⟩
  intro j hj V _ G s hG hlo hhi he
  have horder : (s.card : ℝ) ≤ 3 * (2 : ℝ) ^ j * orderFactor j ^ 2 := by
    simpa only [orderFactor, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using hhi
  obtain ⟨C, S, c, hsel, hbudget, _⟩ := hJ j hj G s hG hlo horder he
  obtain ⟨P, hcount, _, hparts⟩ := hsel.exists_cluster_partition
  let q : ℝ := s.card
  let A := C ∪ S
  let H := DFS.restrict G A
  let F := G \ H
  let B := C.filter (fun v ↦ endpointCap q c ≤ degreeIn F s v)
  have hq₀ : 0 < q := zero_lt_one.trans_le hsel.one_le_order
  have hq := hq₀.le
  have hc := hsel.scale_pos
  have hc₁ := hsel.scale_upper.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hCs := hsel.isCore.subset
  have hCA : C ⊆ A := Finset.subset_union_left
  have hF : On F s := fun _ _ h ↦ hG ((sdiff_adj _ _ _ _).mp h).1
  have hBC : B ⊆ C := Finset.filter_subset _ _
  have hB (v : V) : v ∈ B ↔ v ∈ C ∧ endpointCap q c ≤ degreeIn F s v := Finset.mem_filter
  have hportDegree (v : V) (hv : v ∈ B) : endpointCap q c ≤ degreeIn F (s \ C) v := by
    have heq : degreeIn F (s \ C) v = degreeIn F s v := working_degree_sdiff (hCA (hBC hv)) hCA
    rw [heq]
    exact ((hB v).mp hv).2
  -- Charge each port against the single cut of the whole core.
  have hports : (B.card : ℝ) ≤ q * c ^ 90 :=
    (hbudget.ports_le_of_crossEdges F hBC hportDegree
      (working_crossEdges_le hsel (Finset.Subset.refl C))).2
  have hgood (v : V) (hv : v ∈ C \ B) : degreeIn F s v ≤ endpointCap q c := by
    obtain ⟨hvC, hvB⟩ := Finset.mem_sdiff.mp hv
    exact (lt_of_not_ge (fun hd ↦ hvB ((hB v).mpr ⟨hvC, hd⟩))).le
  have hind (W : Finset V) (hW : W ∈ P.parts) {v w : V} (hv : v ∈ W) (hw : w ∈ W) :
      ¬F.Adj v w := working_independent (hCA (P.subset hW hv)) (hCA (P.subset hW hw))
  have hportSmall : (B.card : ℝ) < hostMin q c := by
    have hpos : 0 < hostMin q c := by unfold hostMin; positivity
    exact (hports.trans (portMass_le_half_host hq hc.le hsel.scale_upper)).trans_lt
      (by linarith only [hpos])
  have hcluster (W : Finset V) (hW : W ∈ P.parts) :
      (W \ B).Nonempty ∧ endpointCap q c ≤ W.card / 4 ∧
      IsCutDense H (cutDensity c) W ∧ lossScale q c ≤ cutDensity c * (W.card : ℝ) ∧
      crossEdges F W (s \ W) ≤ requestCap q c := by
    obtain ⟨hWsize, _, hdense⟩ := hparts W hW
    have hD : (endpointCap q c : ℝ) ≤ (W.card : ℝ) / 4 :=
      (endpoint_le_host_quarter hq hc.le hc₁ hbudget).trans
        (div_le_div_of_nonneg_right hWsize (by norm_num))
    have hDmul : (endpointCap q c : ℝ) * 4 ≤ (W.card : ℝ) := (le_div_iff₀ (by norm_num)).mp hD
    refine ⟨Finset.sdiff_nonempty.mpr (fun hWB ↦ ?_),
      (Nat.le_div_iff_mul_le (by decide)).mpr (by exact_mod_cast hDmul),
      cutDense_restrict ((P.subset hW).trans hCA) hdense, hbudget.lambda_le hWsize,
      request_le_cap (working_crossEdges_le hsel (P.subset hW))⟩
    exact (not_le_of_gt (hportSmall.trans_le hWsize)) (Nat.cast_le.mpr (Finset.card_le_card hWB))
  have hstatic : ((B.card + 2 * batchCap q c : ℕ) : ℝ) ≤ 2 * (batchCap q c : ℝ) + q * c ^ 90 := by
    push_cast
    linarith only [hports]
  have hsize := hbudget.size_le hstatic
  push_cast at hsize
  obtain ⟨s', R, hss', hR, hcard, hRedges, hlift⟩ := hCross F H s C B P
    (cutDensity c) (lossScale q c) (lengthCap c) (endpointCap q c) (visitCap q c)
    (batchCap q c) (requestCap q c) hF hCs hBC hind hcluster hgood hbudget.cut_pos
    hbudget.length_ge hbudget.endpoint_pos hbudget.visits_pos (degree_budget hbudget) hsize
  have hsc : ((s \ C).card : ℝ) + (C.card : ℝ) = q := by
    dsimp only [q]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hCs
  have hs' : (s'.card : ℝ) = ((s \ C).card : ℝ) + (B.card : ℝ) + (P.parts.card : ℝ) := by
    exact_mod_cast hcard
  have hRbound : (edgeCount R : ℝ) ≤ (2 : ℝ) ^ j * (s'.card : ℝ) := by
    have hd : 0 ≤ (2 : ℝ) ^ j := by positivity
    have hthreshold : c * q ≤ (2 : ℝ) ^ j := hsel.threshold_le.trans (by linarith only [hd])
    have hB₀ : 0 ≤ (B.card : ℝ) := Nat.cast_nonneg _
    have hP₀ : 0 ≤ (P.parts.card : ℝ) := Nat.cast_nonneg _
    have houtside₀ : 0 ≤ ((s \ C).card : ℝ) := Nat.cast_nonneg _
    have hrest : q - (C.card : ℝ) ≤ (s'.card : ℝ) := by linarith only [hsc, hs', hB₀, hP₀]
    have hrest₀ : 0 ≤ q - (C.card : ℝ) := by linarith only [hsc, houtside₀]
    calc
      (edgeCount R : ℝ) ≤ (edgeCount F : ℝ) := Nat.cast_le.mpr hRedges
      _ ≤ c * q * (q - (C.card : ℝ)) := working_edgeCount_le hsel hG
      _ ≤ _ := mul_le_mul hthreshold hrest hrest₀ hd
  have hkeep := retained_overhead_le_half hq hc hsel.scale_upper hbudget
    hsel.threshold_le_card hports hcount
  have hretired : (C.card : ℝ) ≤ 2 * (q - (s'.card : ℝ)) := by
    linarith only [hkeep, hsc, hs']
  refine ⟨s', R, hss', hR, hRbound, ?_⟩
  intro k hk
  obtain ⟨U, hUH, hUC, _, _, hUdeg, hFU⟩ := hlift k hk
  have hHU : On (H \ U) A := fun _ _ h ↦ restrict_on G A ((sdiff_adj _ _ _ _).mp h).1
  have hpacked := hpackHd (H \ U) A hHU (reserve_highMin hsel hbudget hUH hUC hUdeg)
  -- The lift spends only edges of U; the high-minimum-degree packing uses exactly H \ U.
  have hHle : H ≤ G := fun _ _ h ↦ (DFS.restrict_adj.mp h).1
  have hcover : (F ⊔ U) ⊔ (H \ U) = G := by
    rw [sup_assoc, sup_comm U (H \ U), sdiff_sup_cancel hUH]
    exact sdiff_sup_cancel hHle
  have hdisj : Disjoint (F ⊔ U) (H \ U) := disjoint_sup_left.mpr
    ⟨(disjoint_sdiff_self_left : Disjoint F H).mono_right sdiff_le, disjoint_sdiff_self_right⟩
  have hpack := hFU.sup hpacked hdisj
  rw [hcover] at hpack
  have hAcard : (A.card : ℝ) ≤ (1 + (growthFactor : ℝ)) * (C.card : ℝ) := by
    have hS : (S.card : ℝ) ≤ (growthFactor : ℝ) * (C.card : ℝ) := by exact_mod_cast hsel.heavy_card
    change ((C ∪ S).card : ℝ) ≤ _
    rw [Finset.card_union_of_disjoint hsel.disjoint, Nat.cast_add, add_mul, one_mul]
    exact add_le_add le_rfl hS
  have hcrossCost := crossing_overhead_le hq hc.le hsel.scale_upper hbudget hsel.threshold_le_card hcount
  apply hpack.mono
  calc
    _ ≤ k + K₀ * (C.card : ℝ) := by
      dsimp only [K₀]
      rw [add_mul]
      linarith only [hcrossCost, mul_le_mul_of_nonneg_left hAcard hKhd]
    _ ≤ k + 2 * K₀ * (q - (s'.card : ℝ)) := by
      rw [mul_comm (2 : ℝ) K₀, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hretired hK₀)

end Erdos184
