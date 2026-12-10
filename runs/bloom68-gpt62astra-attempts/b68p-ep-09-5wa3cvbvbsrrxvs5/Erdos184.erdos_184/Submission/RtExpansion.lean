import Submission.Interfaces

/-! Cut estimates for the residual graph used by the packet router. -/
namespace EG.Rt
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem links_rows (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    PacketCut.links G X Y = ∑ v ∈ X, ((Y.filter (G.Adj v)).card : ℝ) := by
  simp only [PacketCut.links, interedges_def, natCast_card_filter, sum_product]

/-- In each row of the cut matrix we lose at most the forbidden vertices and the used neighbors. -/
theorem cut_budget (G U : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (G \ U).Adj]
    (X Z : Finset V) {d : ℝ}
    (hd : ∀ v, (U.degree v : ℝ) ≤ d) :
    PacketCut.links G X (univ \ X) ≤ PacketCut.links (G \ U) X ((univ \ Z) \ X) +
      (Z.card + d) * X.card := by
  classical
  rw [links_rows, links_rows, mul_comm ((Z.card : ℝ) + d), ← nsmul_eq_mul,
    ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  let A := ((univ \ Z) \ X).filter ((G \ U).Adj v)
  have sub : (univ \ X).filter (G.Adj v) ⊆ A ∪ (Z ∪ U.neighborFinset v) := by
    intro w hw
    obtain ⟨hx, h⟩ := mem_filter.mp hw
    by_cases hz : w ∈ Z
    · exact mem_union_right _ (mem_union_left _ hz)
    by_cases hu : U.Adj v w
    · exact mem_union_right _ (mem_union_right _ ((U.mem_neighborFinset v w).2 hu))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hz⟩,
      (mem_sdiff.mp hx).2⟩, h, hu⟩)
  have bound : ((univ \ X).filter (G.Adj v)).card ≤ A.card + (Z.card + U.degree v) := by
    have := card_le_card sub
    have := card_union_le A (Z ∪ U.neighborFinset v)
    have := card_union_le Z (U.neighborFinset v)
    rw [card_neighborFinset_eq_degree] at this
    omega
  exact (show _ ≤ (A.card : ℝ) + (Z.card + U.degree v) by exact_mod_cast bound).trans
    (by dsimp [A]; linarith only [hd v])

/-- The edge-only version is also used for the final, full-vertex residue. -/
theorem expands_diff {G U : SimpleGraph V} {s d t : ℝ} (hG : Expands G s)
    (hd : ∀ v, (U.degree v : ℝ) ≤ d) (ht : t ≤ s - d) : Expands (G \ U) t := by
  intro X hx hs
  letI : DecidableRel (G \ U).Adj := fun _ _ => Classical.propDecidable _
  have h := cut_budget G U X ∅ hd
  simp only [sdiff_empty, card_empty, Nat.cast_zero, zero_add] at h
  have := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ X.card)
  linarith only [h, hG X hx hs, this]

private theorem links_induce (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    [DecidableRel (G.induce (W : Set V)).Adj] (X Y : Finset W) :
    PacketCut.links (G.induce (W : Set V)) X Y =
      PacketCut.links G (X.map (Function.Embedding.subtype (· ∈ W)))
        (Y.map (Function.Embedding.subtype (· ∈ W))) := by
  simp only [links_rows, sum_map, filter_map, card_map]
  apply sum_congr rfl
  intro v _
  congr! 3

/-- Vertex and edge deletion, with the smaller side measured on the *surviving* type. -/
theorem expands_residual {G U : SimpleGraph V} (Z : Finset V) {s d t : ℝ}
    (hG : Expands G s) (hd : ∀ v, (U.degree v : ℝ) ≤ d) (ht : t ≤ s - (Z.card + d)) :
    Expands ((G \ U).induce (↑(univ \ Z) : Set V)) t := by
  classical
  let W := univ \ Z
  letI : DecidableEq W := Classical.decEq _
  letI : DecidableRel (G \ U).Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel ((G \ U).induce (W : Set V)).Adj := fun _ _ => Classical.propDecidable _
  let e := Function.Embedding.subtype (· ∈ W)
  intro X hx hs
  have he : (univ : Finset W).map e = W := by ext v; simp [e]
  have hs' : 2 * (X.map e).card ≤ Fintype.card V := by
    rw [card_map]
    exact hs.trans (Fintype.card_subtype_le _)
  have g := hG (X.map e) hx.map hs'
  have h := cut_budget G U (X.map e) Z hd
  change t * X.card ≤ PacketCut.links ((G \ U).induce (W : Set V)) X (univ \ X)
  rw [links_induce]
  change t * X.card ≤ PacketCut.links (G \ U) (X.map e) ((univ \ X).map e)
  rw [Finset.map_sdiff, he]
  simp only [card_map] at h g
  have := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ X.card)
  dsimp [W] at *
  linarith only [this, h, g]

/-- A positive smaller-side cut bound makes any two vertices reachable. -/
theorem preconnected_of_expands {G : SimpleGraph V} {s : ℝ} (hg : Expands G s) (hs : 0 < s) :
    G.Preconnected := by
  classical
  let R := fun z => univ.filter (G.Reachable z)
  have large (z : V) : ¬ 2 * (R z).card ≤ Fintype.card V := by
    intro hle
    have ne : (R z).Nonempty := ⟨z, by simp [R, Reachable.rfl]⟩
    have hzero : G.interedges (R z) (univ \ R z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨ha,hb,hab⟩ := (G.mem_interedges_iff).mp he
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans hab.reachable⟩)
    have h := hg (R z) ne hle
    simp [PacketCut.links, hzero] at h
    exact (not_le_of_gt (mul_pos hs (by exact_mod_cast ne.card_pos))) h
  intro x y
  by_contra hn
  have hdis : Disjoint (R x) (R y) := Finset.disjoint_left.mpr fun _ hx hy => hn
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have h := card_le_univ (R x ∪ R y)
  rw [card_union_of_disjoint hdis] at h
  have := large x
  have := large y
  omega

/-- Singleton cuts give the minimum-degree estimate (when distinct ends exist). -/
theorem degree_of_expands {G : SimpleGraph V} {s : ℝ} (hg : Expands G s)
    (hV : 2 ≤ Fintype.card V) (v : V) : s ≤ G.degree v := by
  have h := hg {v} (singleton_nonempty _) (by simpa using hV)
  rw [links_rows] at h
  simp only [card_singleton, Nat.cast_one, mul_one, sum_singleton] at h
  apply h.trans
  exact_mod_cast card_le_card (show (univ \ {v}).filter (G.Adj v) ⊆ G.neighborFinset v from
    fun _ hw => (G.mem_neighborFinset _ _).2 (mem_filter.mp hw).2)

end
end EG.Rt
