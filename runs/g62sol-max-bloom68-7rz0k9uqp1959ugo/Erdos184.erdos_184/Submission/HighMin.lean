import Submission.HighMinCross

/-!
# A linear packing bound from near-linear minimum degree

The crossing lift first removes the edges between components of the heavy
quotient. The deterministic prepared-pools theorem then gives a linear
packing outside a graph supported on at most `4 * n^0.98` vertices. The
small-power bound is used only on that last graph.
-/

namespace Erdos184

open SimpleGraph CutDense Pool HighMin HighMinScale

universe u

private theorem pack_cross_remainder {V : Type u} [Fintype V] [DecidableEq V]
    {s : Finset V} {P : Finpartition s} {G G₁ : SimpleGraph V} (h : CrossResult G G₁ P)
    (hn : 1 ≤ s.card) (hs : PoolBudget s.card) {K : ℝ} (hK : 0 ≤ K)
    (hsmall : ∀ (J : SimpleGraph V) (w : Finset V), On J w →
      Packed J (K * (w.card : ℝ) ^ (101 / 100 : ℝ))) :
    Packed G₁ ((6 + K * (4 : ℝ) ^ (101 / 100 : ℝ)) * (s.card : ℝ)) := by
  classical
  let n := s.card
  let E : ℝ := (heavyThreshold n : ℝ)
  let p := poolRate n
  let heavy := Heavy G s P.part E
  have hsym : ∀ ⦃i j⦄, heavy i j → heavy j i := fun {_ _} hh ↦ Heavy.symm hh
  have hirr : ∀ i, ¬heavy i i := not_heavy_self G s P.part E
  have hcover (v) (hv : v ∈ s) : P.part v ∈ P.parts := P.part_mem.mpr hv
  have hsize (i) (hi : i ∈ P.parts) : coreSize n ≤ ((core s P.part i).card : ℝ) := by
    rw [core_finpartition_full P hi]
    exact h.core_size i hi
  have hreheavy (i) (hi : i ∈ P.parts) (j) (hj : j ∈ P.parts) (hh : heavy i j) :
      E ≤ (crossEdges G₁ (core s P.part i) (core s P.part j) : ℝ) := by
    rw [h.heavy_counts i hi j hj hh]
    exact hh.2
  have hp := poolRate_pos hn
  have hE : 0 < E := Nat.cast_pos.mpr (heavyThreshold_pos hn)
  have hquot : 0 ≤ (n : ℝ) / ((p / 2) * E) := by positivity
  have hcap : 8 * (1 / coreSize n + 2 * (P.parts.card : ℝ) * ((n : ℝ) / ((p / 2) * E))) ≤ p := by
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.core_count (by norm_num : 0 ≤ (2 : ℝ)))
      hquot
    exact (mul_le_mul_of_nonneg_left (add_le_add_right h' (1 / coreSize n)) (by norm_num)).trans hs.seed_room
  have hd := density_pos hn
  have hd' : density n / 2 ≤ 2 := by linarith only [density_le_eightieth hn]
  have hdense (i) (hi : i ∈ P.parts) : IsCutDense G₁ (density n / 2) (core s P.part i) := by
    rw [core_finpartition_full P hi]
    exact h.core_density i hi
  have hdeg (v) (hv : v ∈ s) : coreDegree n ≤ (degreeIn G₁ (core s P.part (P.part v)) v : ℝ) := by
    rw [core_finpartition_full P (hcover v hv)]
    exact h.core_degree _ (hcover v hv) v (P.mem_part hv)
  have hquarter : density n / 2 / 2 = density n / 4 := by ring
  have hlist : (rankList n : ℝ) ≤ density n / 2 / 2 * coreDegree n := by
    rw [hquarter]
    exact hs.rank_room
  have hdecay : (1 - density n / 2 / 2) ^ rankDepth n * (n : ℝ) < 1 := by
    rw [hquarter]
    exact hs.rank_decay
  obtain ⟨W₀, W₁, rank, hr⟩ := Pool.exists_prepared_pools G₁ s P.part P.parts heavy hsym hirr hcover
    hp hs.rate (coreSize_pos hn) hE hsize hreheavy hcap (by positivity) hd' (coreDegree_pos hn)
    hdense hdeg hlist hdecay (topRate_nonneg n) (topRate_le_one hn) (topList_pos hn)
    hs.top_density hs.top_decay hs.top_room
  have hbridges (i) (hi : i ∈ P.parts) (j) (hj : j ∈ P.parts) (hh : heavy i j) :
      (bridgeCap n : ℝ) ≤ (p / 2)^2 * (crossEdges G₁ (core s P.part i) (core s P.part j) : ℝ) :=
    hs.bridges.trans (mul_le_mul_of_nonneg_left (hreheavy i hi j hj hh) (sq_nonneg _))
  obtain ⟨hlocal, hbridge⟩ := hs.bulk_room h.core_count
  have hbulk := PoolClose.Budget.of_div (bulkVisits_pos hn) hlocal hbridge
  obtain ⟨U, hU, hmain⟩ := PoolClose.exists_packed_complement_of_prepared hr hsym hirr h.on hcover
    h.reachable hbridges (spokeCap_pos hn) hs.spokes hbulk
  let W := W₀ ∪ W₁
  have hle : U ≤ G₁ := fun _ _ ha ↦ (DFS.restrict_adj.mp (hU ha)).1
  have hOn : On U W := fun _ _ ha ↦ (DFS.restrict_adj.mp (hU ha)).2
  have hW : (W.card : ℝ) ≤ 4 * power n 0.98 := by
    change ((W₀ ∪ W₁).card : ℝ) ≤ _
    rw [Finset.card_union_of_disjoint hr.disjoint, Nat.cast_add]
    exact hr.size.trans hs.pool_size
  apply (hmain.sdiff_sup hle (hsmall U W hOn)).mono
  calc
    _ ≤ 6 * (n : ℝ) + K * ((4 : ℝ) ^ (101 / 100 : ℝ) * (n : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pool_power_le hn hW) hK)
    _ = _ := by dsimp only [n]; ring

/-- The deterministic crossing and pool reductions, together with the
small-power bound, give a linear packing for graphs of minimum degree
at least `|s|^(999/1000)`. -/
theorem highMinBound_of (hCross : CrossingPrinciple.{u}) (hSmall : SmallPowerBound.{u}) :
    HighMinBound.{u} := by
  obtain ⟨K, hK, hsmall⟩ := hSmall
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (1 : ℕ)).and (eventually_crossBudget.and eventually_poolBudget))
  let C : ℝ := 9 + K * (4 : ℝ) ^ (101 / 100 : ℝ)
  refine ⟨max (N : ℝ) C, (Nat.cast_nonneg N).trans (le_max_left _ _), ?_⟩
  intro V _ G s hG hdeg
  classical
  by_cases hl : N ≤ s.card
  · obtain ⟨hn, hcross, hpool⟩ := hN s.card hl
    obtain ⟨P, G₁, hr⟩ := exists_crossResult hCross hG hdeg hn hcross
    have hpack := pack_cross_remainder hr hn hpool hK (fun J w hw ↦ hsmall J w hw)
    apply (hr.lift _ hpack).mono
    calc
      _ = C * (s.card : ℝ) := by unfold C; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  · have hsN : (s.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show s.card ≤ N by omega)
    apply (Packed.singletons G).mono
    calc
      (edgeCount G : ℝ) ≤ (s.card : ℝ) ^ 2 := by exact_mod_cast edgeCount_le_card_sq hG
      _ ≤ max (N : ℝ) C * (s.card : ℝ) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hsN.trans (le_max_left _ _)) (Nat.cast_nonneg _)

end Erdos184
