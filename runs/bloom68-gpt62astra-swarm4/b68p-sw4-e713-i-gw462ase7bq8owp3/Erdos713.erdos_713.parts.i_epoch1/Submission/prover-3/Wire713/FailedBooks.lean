import Submission.Wire713.CleanBase
import Submission.Wire713.WedgeBasics

/-! # Failed wedges at blocked edges

At the oriented edge `x,y`, the choices of `z ∈ N(y)` with `z = x` or with
rich pair `x,z` all lie in `partners G M x y`. Every other failed `z` is the
second coordinate of a page `x,a,z,y` whose two diagonals have low codegree.
A page blocker hits every such ordered pair `(a,z)`. For each vertex of the
blocker, either role gives a fiber of size at most `M`.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Wire713.Clean

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The ordered internal pairs of proper pages with both diagonals low. -/
def lowPagePairs (M : ℕ) (x y : V) : Finset (V × V) :=
  univ.filter fun p ↦ Page G x y p.1 p.2 ∧ codeg G y p.1 ≤ M ∧ codeg G x p.2 ≤ M

/-- Common neighbors, but only when the pair is low. -/
private def lowCommon (M : ℕ) (u v : V) : Finset V :=
  if codeg G u v ≤ M then G.neighborFinset u ∩ G.neighborFinset v else ∅

private lemma lowCommon_card_le (M : ℕ) (u v : V) : (lowCommon G M u v).card ≤ M := by
  by_cases h : codeg G u v ≤ M
  · rw [lowCommon, if_pos h]
    exact h
  · simp [lowCommon, h]

private lemma mem_lowCommon_of {M : ℕ} {u v w : V} (h : codeg G u v ≤ M)
    (hu : G.Adj u w) (hv : G.Adj v w) : w ∈ lowCommon G M u v := by
  simp [lowCommon, h, hu, hv]

/-- At a blocked edge there are at most `2*T*M` low/low pages. Counting the
union of the role fibers only needs an upper bound: they need not be disjoint. -/
theorem lowPagePairs_card_le (M : ℕ) {T : ℕ} (hG : Blocked G T) {x y : V} (hxy : G.Adj x y) :
    (lowPagePairs G M x y).card ≤ 2 * T * M := by
  classical
  have cover : ∃ S : Finset V, S.card ≤ T ∧ ∀ a z, Page G x y a z → a ∈ S ∨ z ∈ S := by
    by_contra! hn
    apply hG x y hxy
    intro S hS
    obtain ⟨a, z, hp, ha, hz⟩ := hn S hS
    exact ⟨a, ha, z, hz, hp⟩
  obtain ⟨S, hS, hit⟩ := cover
  let fiber (v : V) : Finset (V × V) :=
    ({v} ×ˢ lowCommon G M y v) ∪ (lowCommon G M x v ×ˢ {v})
  have hcard (v : V) : (fiber v).card ≤ M + M := by
    refine (card_union_le ..).trans ?_
    simpa only [card_product, card_singleton, one_mul, mul_one] using
      Nat.add_le_add (lowCommon_card_le G M y v) (lowCommon_card_le G M x v)
  have hsub : lowPagePairs G M x y ⊆ S.biUnion fiber := by
    rintro ⟨a, z⟩ hp
    obtain ⟨page, hya, hxz⟩ := (mem_filter.mp hp).2
    have hh := hit a z page
    obtain ⟨hxa, haz, hzy, _, _⟩ := page
    rcases hh with ha | hz
    · exact mem_biUnion.mpr ⟨a, ha, mem_union_left _ (mk_mem_product (mem_singleton_self a)
        (mem_lowCommon_of G hya hzy.symm haz))⟩
    · exact mem_biUnion.mpr ⟨z, hz, mem_union_right _ (mk_mem_product
        (mem_lowCommon_of G hxz hxa haz.symm) (mem_singleton_self z))⟩
  calc
    _ ≤ (S.biUnion fiber).card := card_le_card hsub
    _ ≤ ∑ v ∈ S, (fiber v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ S, (M + M) := sum_le_sum fun v _ ↦ hcard v
    _ = S.card * (M + M) := by simp
    _ ≤ T * (M + M) := Nat.mul_le_mul_right _ hS
    _ = _ := by ring

private lemma low_of_notMem_partners {M : ℕ} {u v w : V} (hw : G.Adj v w)
    (hn : w ∉ partners G M u v) : w ≠ u ∧ codeg G u w ≤ M := by
  simpa only [mem_partners, hw, true_and, not_or, not_lt] using hn

/-- One summand of `failedWedges`: the reversed partner set pays for `z = x`
and the rich pairs `x,z`; the remaining choices are paid for by low/low pages. -/
theorem failedWedges_at_edge_le (M : ℕ) {T : ℕ} (hG : Blocked G T) {x y : V} (hxy : G.Adj x y) :
    ((G.neighborFinset y).filter fun z ↦
      ¬ (G.neighborFinset x ∩ G.neighborFinset z ⊆ partners G M y x)).card ≤
        (partners G M x y).card + 2 * T * M := by
  classical
  refine (card_le_card (t := partners G M x y ∪ (lowPagePairs G M x y).image Prod.snd) ?_).trans ?_
  · intro z hz
    obtain ⟨hzy, fail⟩ := mem_filter.mp hz
    have hyz := (G.mem_neighborFinset y z).mp hzy
    by_cases hpartner : z ∈ partners G M x y
    · exact mem_union_left _ hpartner
    have ⟨hzx, hxz⟩ := low_of_notMem_partners G hyz hpartner
    obtain ⟨a, ha, hnot⟩ := Finset.not_subset.mp fail
    obtain ⟨hxa, hza⟩ := mem_inter.mp ha
    have hxa' := (G.mem_neighborFinset x a).mp hxa
    have ⟨hay, hya⟩ := low_of_notMem_partners G hxa' hnot
    have hp : (a, z) ∈ lowPagePairs G M x y := mem_filter.mpr ⟨mem_univ _,
      ⟨⟨hxa', ((G.mem_neighborFinset z a).mp hza).symm, hyz.symm, hay, hzx⟩, hya, hxz⟩⟩
    exact mem_union_right _ (mem_image_of_mem Prod.snd hp)
  · exact (card_union_le ..).trans (Nat.add_le_add_left
      (card_image_le.trans (lowPagePairs_card_le G M hG hxy)) _)

/-- Sum the local bound over the oriented edges. The partner cap `L` can be
independent of the blocker size `T`, and there is no additive cost for isolates. -/
theorem failedWedges_le_of_partner_cap {M T L : ℕ} (hG : Blocked G T)
    (hcap : ∀ x y, G.Adj x y → (partners G M x y).card ≤ L) :
    failedWedges G M ≤ (L + 2 * T * M) * (2 * G.edgeFinset.card) := by
  classical
  unfold failedWedges
  calc
    _ ≤ ∑ y, ∑ _x ∈ G.neighborFinset y, (L + 2 * T * M) := by
      refine sum_le_sum fun y _ ↦ sum_le_sum fun x hx ↦ ?_
      have hxy := ((G.mem_neighborFinset y x).mp hx).symm
      exact (failedWedges_at_edge_le G M hG hxy).trans (Nat.add_le_add_right (hcap x y hxy) _)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_neighborFinset_eq_degree,
        ← sum_mul, G.sum_degrees_eq_twice_card_edges]
      exact Nat.mul_comm ..

/-- Uniform failed-wedge bound with absolute constant `4`. This holds for every
threshold `M` and every finite graph, including the empty graph. -/
theorem failedWedges_le_of_blocked {M T : ℕ} (hG : Blocked G T)
    (hcap : ∀ x y, G.Adj x y → (partners G M x y).card ≤ T + 2) :
    failedWedges G M ≤ 4 * (T + 1) * (M + 1) * (G.edgeFinset.card + 1) := by
  have hlocal : T + 2 + 2 * T * M ≤ 2 * (T + 1) * (M + 1) := by nlinarith
  calc
    _ ≤ (T + 2 + 2 * T * M) * (2 * G.edgeFinset.card) := failedWedges_le_of_partner_cap G hG hcap
    _ ≤ (2 * (T + 1) * (M + 1)) * (2 * G.edgeFinset.card) := Nat.mul_le_mul_right _ hlocal
    _ = (4 * (T + 1) * (M + 1)) * G.edgeFinset.card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

end Wire713.Clean
