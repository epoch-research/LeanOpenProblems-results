import Submission.HighMinCore
import Submission.HighMinScale
import Submission.ReductionInterface

/-!
# Crossing reduction for graphs of near-linear minimum degree

Route the working edges through the cut-dense parts. The reduced working
graph is small enough for a singleton packing. Only the localized routing
edges can lower a core's internal degree or cut density.
-/

namespace Erdos184.HighMin

open SimpleGraph CutDense Pool HighMinScale

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {s : Finset V}

/-- Data preserved after packing the crossing edges and the edges used in the lift. -/
structure CrossResult (G G₁ : SimpleGraph V) (P : Finpartition s) : Prop where
  on : On G₁ s
  core_count : (P.parts.card : ℝ) ≤ coreCap s.card
  core_size : ∀ i ∈ P.parts, coreSize s.card ≤ (i.card : ℝ)
  core_degree : ∀ i ∈ P.parts, ∀ v ∈ i, coreDegree s.card ≤ (degreeIn G₁ i v : ℝ)
  core_density : ∀ i ∈ P.parts, IsCutDense G₁ (density s.card / 2) i
  reachable : ∀ ⦃v w⦄, G₁.Adj v w →
    (quotient G P (heavyThreshold s.card)).Reachable (P.part v) (P.part w)
  heavy_counts : ∀ i ∈ P.parts, ∀ j ∈ P.parts, Heavy G s P.part (heavyThreshold s.card) i j →
    crossEdges G₁ (core s P.part i) (core s P.part j) = crossEdges G (core s P.part i) (core s P.part j)
  lift : ∀ cost : ℝ, Packed G₁ cost → Packed G (cost + 3 * (s.card : ℝ))

/-- Reduce all edges between components of the heavy quotient at a linear
cost, preserving every original heavy bridge and enough density in every core. -/
theorem exists_crossResult (hCross : CrossingPrinciple.{u}) {G : SimpleGraph V} (hG : On G s)
    (hdeg : ∀ v ∈ s, (s.card : ℝ) ^ (999 / 1000 : ℝ) ≤ (degreeIn G s v : ℝ))
    (hn : 1 ≤ s.card) (hs : CrossBudget s.card) :
    ∃ (P : Finpartition s) (G₁ : SimpleGraph V), CrossResult G G₁ P := by
  classical
  let n := s.card
  let E := heavyThreshold n
  let M := crossMass n
  let D := portDegree n
  let T := crossVisits n
  let b := batch n
  let L := crossLength n
  let d := density n
  let Λ := margin n
  have hcn := c_pos hn
  have hd := density_pos hn
  have hdmax : d ≤ c n ^ 3 / 16 :=
    div_le_div_of_nonneg_left (pow_nonneg hcn.le _) (by norm_num) (by norm_num)
  obtain ⟨P, hcount, _, hpart⟩ := CutDense.exists_partition_on G s hcn (c_le_one hn) hd.le hdmax
    (fun v hv ↦ (c_mul_order hn).trans_le (hdeg v hv))
  have hk : (P.parts.card : ℝ) ≤ coreCap n := (le_div_iff₀ hcn).mpr hcount
  have hsize (i) (hi : i ∈ P.parts) : coreSize n ≤ (i.card : ℝ) := (hpart i hi).1
  let F := working G P (E : ℝ)
  let B := s.filter (fun v ↦ D ≤ degreeIn F s v)
  have hFle : F ≤ G := working_le P E
  have hF : On F s := fun _ _ h ↦ hG (hFle h)
  have hB : B ⊆ s := Finset.filter_subset _ _
  have hD₀ : (0 : ℝ) < D := Nat.cast_pos.mpr (portDegree_pos hn)
  have hind (i) (hi : i ∈ P.parts) {v w : V} (hv : v ∈ i) (hw : w ∈ i) : ¬F.Adj v w :=
    working_independent P E hi hv hw
  have hmass : crossEdges F s s ≤ M := by
    have hbound : ((P.parts.card ^ 2 * E : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2)
        (Nat.cast_nonneg E)).trans hs.edge_room
    exact (working_ordered_count (G := G) P E).trans (Nat.cast_le.mp hbound)
  have hFcount : edgeCount F ≤ M := by
    rw [crossEdges_self hF] at hmass
    omega
  have hports : (B.card : ℝ) ≤ portCap n := by
    apply (le_div_iff₀ hD₀).mpr
    have hmul := card_ports_mul_le hF hB (fun v hv ↦ (Finset.mem_filter.mp hv).2)
    exact_mod_cast hmul.trans (Nat.mul_le_mul_left 2 hFcount)
  have hgood (v) (hv : v ∈ s \ B) : degreeIn F s v ≤ D := by
    obtain ⟨hvs, hvB⟩ := Finset.mem_sdiff.mp hv
    exact (lt_of_not_ge (fun h ↦ hvB (Finset.mem_filter.mpr ⟨hvs, h⟩))).le
  have hcluster (i) (hi : i ∈ P.parts) : (i \ B).Nonempty ∧ D ≤ i.card / 4 ∧
      IsCutDense G d i ∧ Λ ≤ d * (i.card : ℝ) ∧ crossEdges F i (s \ i) ≤ M := by
    have hportSmall : (B.card : ℝ) < (i.card : ℝ) := (hports.trans_lt hs.port_room).trans_le (hsize i hi)
    have hcap : (D : ℝ) * 4 ≤ (i.card : ℝ) := by
      rw [mul_comm]
      exact hs.degree_quarter.trans (hsize i hi)
    refine ⟨Finset.sdiff_nonempty.mpr (fun hiB ↦ ?_),
      (Nat.le_div_iff_mul_le (by decide)).mpr (by exact_mod_cast hcap), (hpart i hi).2.2,
      mul_le_mul_of_nonneg_left (hsize i hi) hd.le,
      (crossEdges_mono F (P.subset hi) Finset.sdiff_subset).trans hmass⟩
    exact (not_le_of_gt hportSmall) (Nat.cast_le.mpr (Finset.card_le_card hiB))
  have hstatic : (B.card : ℝ) + 2 * (b : ℝ) + (b : ℝ) * ((L : ℝ) + 1) +
      (M : ℝ) * (L : ℝ) / (T : ℝ) ≤ Λ / 8 := by
    linarith only [hports, hs.static_room]
  obtain ⟨s', R, _, hR, hRcard, _, hlift⟩ := hCross F G s s B P d Λ L D T b M
    hF Finset.Subset.rfl hB hind hcluster hgood hd (crossLength_ge hn) (batch_pos hn)
    (crossVisits_pos hn) hs.degree_loss hstatic
  -- The crossing result keeps only the ports and one centre per core.
  have hcard : (s'.card : ℝ) ≤ portCap n + coreCap n := by
    rw [Finset.sdiff_self, Finset.card_empty, zero_add] at hRcard
    rw [hRcard, Nat.cast_add]
    exact add_le_add hports hk
  have hpackR : Packed R (n : ℝ) := (Packed.singletons R).mono (by
    calc
      (edgeCount R : ℝ) ≤ (s'.card : ℝ) ^ 2 := by exact_mod_cast edgeCount_le_card_sq hR
      _ ≤ _ := (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2).trans hs.reduced_cost)
  obtain ⟨U, hU, _, _, hloc, hUdeg, hFU⟩ := hlift (n : ℝ) hpackR
  let G₁ := G \ (F ⊔ U)
  have hG₁ : G₁ ≤ G := sdiff_le
  have hloss (i) (hi : i ∈ P.parts) (v) (hv : v ∈ i) :
      (degreeIn (G \ G₁) i v : ℝ) ≤ (D : ℝ) + 2 * (T : ℝ) := by
    have h := remainder_core_loss P E hU hUdeg hi hv
    exact_mod_cast h
  refine ⟨P, G₁, ⟨fun _ _ h ↦ hG (hG₁ h), hk, hsize, ?_, ?_,
    fun _ _ h ↦ remainder_reachable P E U h,
    fun _ hi _ hj hh ↦ remainder_heavy_count P hloc hi hj hh, ?_⟩⟩
  · intro i hi v hv
    have hd₁ : 2 * coreDegree n ≤ (degreeIn G i v : ℝ) :=
      (twice_coreDegree hn).trans_le ((hpart i hi).2.1 v hv)
    have hδ := ((hloss i hi v hv).trans hs.degree_loss).trans (margin_div_eight_le_degree hn)
    have hsplit : (degreeIn G₁ i v : ℝ) + (degreeIn (G \ G₁) i v : ℝ) = (degreeIn G i v : ℝ) := by
      exact_mod_cast degreeIn_subgraph_add_sdiff hG₁ i v
    linarith only [hd₁, hδ, hsplit]
  · intro i hi
    apply ((hpart i hi).2.2).restrict_of_loss hd.le hG₁ Finset.Subset.rfl
    intro v hv
    simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero]
    have hΛ : Λ ≤ d * (i.card : ℝ) := mul_le_mul_of_nonneg_left (hsize i hi) hd.le
    have hnonneg : 0 ≤ d * (i.card : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg _)
    exact ((hloss i hi v hv).trans hs.degree_loss).trans (by linarith only [hΛ, hnonneg])
  · intro cost hcost
    have hcrossCost : (P.parts.card : ℝ) * (M : ℝ) / (b : ℝ) ≤ (n : ℝ) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg M))
        (Nat.cast_nonneg b)).trans hs.lift_cost
    apply (hcost.sdiff_sup (sup_le hFle hU) hFU).mono
    change cost + ((n : ℝ) + (n : ℝ) + (P.parts.card : ℝ) * (M : ℝ) / (b : ℝ)) ≤
      cost + 3 * (n : ℝ)
    linarith only [hcrossCost]

end Erdos184.HighMin
