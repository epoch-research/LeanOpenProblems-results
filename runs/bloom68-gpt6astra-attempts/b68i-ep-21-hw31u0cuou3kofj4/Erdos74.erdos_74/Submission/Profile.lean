import Submission.Distance
import Submission.Neighborhood
import Submission.Parameters

/-!
# From local edge covers to a global three-coloring

The dyadic deletion sets are accumulated before taking their endpoint
neighborhoods. Capped distance supplies the levels for the abstract multiscale
coloring lemma. Only the edge support of the graph needs to be finite; the
ambient vertex type may be infinite.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

set_option maxHeartbeats 400000

/-- The linear radius factor already makes the threshold exceed its index.
This elementary bound is independent of the certificate-budget estimates. -/
private lemma profileThreshold_self_bound (j : ℕ) : j ≤ profileThreshold j := by
  unfold profileThreshold
  have hsq : 1 ≤ (2 ^ (j + 3) + 1) ^ 2 := by
    have : 0 < (2 ^ (j + 3) + 1) ^ 2 := by positivity
    omega
  calc
    j ≤ 4 * colorRadius (j + 1) + 4 := by
      dsimp only [colorRadius]
      omega
    _ = (4 * colorRadius (j + 1) + 4) * 1 := by simp
    _ ≤ (4 * colorRadius (j + 1) + 4) * (2 ^ (j + 3) + 1) ^ 2 :=
      Nat.mul_le_mul_left _ hsq

/-- A graph with finite edge support is three-colorable if, at every dyadic
stage, deleting at most `2 ^ j` pairs makes it bipartite on all vertex sets of
size at most `profileThreshold j`. No finiteness assumption on `V` is needed. -/
theorem colorOn_of_local_edgecovers (G : SimpleGraph V) (S : Finset V)
    (hfinite : ∀ ⦃v w⦄, G.Adj v w → v ∈ S ∧ w ∈ S)
    (hcover : ∀ j, ∃ A : Finset (Sym2 V), A.card ≤ 2 ^ j ∧
      LocalBip (G.deleteEdges (A : Set (Sym2 V))) (profileThreshold j)) :
    ColorOn G Set.univ 3 := by
  classical
  choose A hAcard hAlocal using hcover
  -- Accumulate the deletion sets, retaining the sharp geometric-sum bound.
  let E : ℕ → Finset (Sym2 V) :=
    Nat.rec (A 0) (fun j e => e ∪ A (j + 1))
  have hE : ∀ j, E j ⊆ E (j + 1) := by
    intro j
    exact Finset.subset_union_left
  have hAE : ∀ j, A j ⊆ E j := by
    intro j
    cases j with
    | zero => exact Finset.Subset.refl _
    | succ j => exact Finset.subset_union_right
  have hEcard : ∀ j, (E j).card + 1 ≤ 2 ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
        change (A 0).card + 1 ≤ 2
        have h := hAcard 0
        norm_num at h
        omega
    | succ j ih =>
        have hUnion : (E (j + 1)).card ≤ (E j).card + (A (j + 1)).card :=
          Finset.card_union_le _ _
        have hA := hAcard (j + 1)
        rw [pow_succ]
        omega
  have hE0 : (E 0).card ≤ 1 := by
    change (A 0).card ≤ 1
    simpa only [pow_zero] using hAcard 0
  -- The centers are all endpoints of the accumulated pairs.
  let D : ℕ → Finset V := fun j => (E j).biUnion Sym2.toFinset
  have hD : ∀ j, D j ⊆ D (j + 1) := by
    intro j v hv
    obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨e, hE j he, hv⟩
  have hDcard : ∀ j, (D j).card ≤ 2 ^ (j + 2) := by
    intro j
    have he : (E j).card ≤ 2 ^ (j + 1) := by
      have := hEcard j
      omega
    calc
      (D j).card ≤ (E j).card * 2 :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => by
          rw [Sym2.card_toFinset]
          split_ifs <;> omega)
      _ ≤ 2 ^ (j + 1) * 2 := Nat.mul_le_mul_right 2 he
      _ = 2 ^ (j + 2) := (pow_succ 2 (j + 1)).symm
  have hDend : ∀ j ⦃v w⦄, s(v, w) ∈ E j → v ∈ D j ∧ w ∈ D j := by
    intro j v w he
    constructor
    · exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩
  have hBip : ∀ j : ℕ, LocalBip (G.deleteEdges (Finset.coeEmb (E j)))
      (profileThreshold j) := by
    intro j
    exact localBip_mono (hAlocal j)
      (G.deleteEdges_anti (fun _ he => hAE j he)) le_rfl
  -- Geometric data for the collars, with a finite level even off the centers'
  -- connected components.
  let U : ℕ → Set V := fun j => Near G (Finset.coeEmb (D j)) (colorRadius j)
  let d : ℕ → V → ℕ := fun j =>
    cappedDistance G (Finset.coeEmb (D j)) (colorRadius j + 1)
  have hU : ∀ j, U j ⊆ U (j + 1) := by
    intro j
    exact near_mono le_rfl (fun _ hv => hD j hv) (by
      dsimp only [colorRadius]
      omega)
  have hlip : ∀ j ⦃v w⦄, G.Adj v w →
      d j v ≤ d j w + 1 ∧ d j w ≤ d j v + 1 := by
    intro j v w hvw
    exact cappedDistance_adj hvw
  have hprev : ∀ j v, v ∈ U j → d (j + 1) v ≤ colorRadius j := by
    intro j v hv
    apply cappedDistance_le_of_mem_near
    exact near_mono le_rfl (fun _ hx => hD j hx) le_rfl hv
  have hcross : ∀ j ⦃v w⦄, G.Adj v w → v ∈ U j → w ∉ U j →
      colorRadius j ≤ d j v := by
    intro j v w hvw _hwinside hw
    have hw' : ¬ d j w ≤ colorRadius j := by
      intro hdw
      apply hw
      exact (cappedDistance_le_iff (Nat.lt_succ_self _)).mp hdw
    have h := (hlip j hvw).2
    omega
  have hend : ∀ j ⦃v w⦄, s(v, w) ∈ E j →
      v ∈ U j ∧ w ∈ U j ∧ d j v = 0 ∧ d j w = 0 := by
    intro j v w he
    obtain ⟨hv, hw⟩ := hDend j he
    exact ⟨mem_near_of_mem hv _, mem_near_of_mem hw _,
      cappedDistance_eq_zero_of_mem hv, cappedDistance_eq_zero_of_mem hw⟩
  -- Deletion does not change the neighborhood: every deleted pair has both
  -- endpoints among the next stage's centers.
  have hlocal : ∀ j,
      ColorOn (G.deleteEdges (Finset.coeEmb (E j))) (U (j + 1)) 2 := by
    intro j
    have hd : (D (j + 1)).card ≤ 2 ^ (j + 3) := by
      simpa only [Nat.add_assoc] using hDcard (j + 1)
    have hbound : (4 * colorRadius (j + 1) + 4) * ((D (j + 1)).card + 1) ^ 2 ≤
        profileThreshold j := by
      have hplus := Nat.add_le_add_right hd 1
      exact Nat.mul_le_mul_left _ (by
        simpa only [pow_two] using Nat.mul_le_mul hplus hplus)
    change ColorOn (G.deleteEdges (Finset.coeEmb (E j)))
      (Near G (Finset.coeEmb (D (j + 1))) (colorRadius (j + 1))) 2
    rw [near_deleteEdges_eq G (Finset.coeEmb (E j)) (Finset.coeEmb (D (j + 1)))
      (colorRadius (j + 1)) (fun {_ _} he => hDend (j + 1) (hE j he))]
    exact colorOn_near_of_localBip _ _ _ (localBip_mono (hBip j) le_rfl hbound)
  -- At stage `S.card`, local bipartiteness covers the entire edge support.
  -- The ambient coloring supplied by `ColorOn` is already defined everywhere.
  have hglobal : ColorOn (G.deleteEdges (Finset.coeEmb (E S.card))) Set.univ 2 := by
    obtain ⟨b, hb⟩ := hBip S.card S (profileThreshold_self_bound S.card)
    refine ⟨b, hb.1, ?_⟩
    intro v w _ _ hvw
    obtain ⟨hv, hw⟩ := hfinite ((G.deleteEdges_le _) hvw)
    exact hb.2 hv hw hvw
  exact multiscale_coloring G E U d hE hU hE0 hlip hprev hcross hend hlocal S.card hglobal

end Erdos74Proof
