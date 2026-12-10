import Submission.CoronaFrontierBasic
import Submission.BalancedTreeAllocation

/-!
# Positive allocations and strict all-subset balance

The allocation indices are in bijection with actual unordered edges. A
positive share leaving a proper nonempty nonroot set makes its balance
inequality strict. A connected core supplies such a boundary edge, including
for disconnected nonroot subsets. The file also enumerates the edges after
adding distinct private leaves.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Erdos571.CoronaWitness
open SimpleGraph Finset CoronaFrontier AlgebraicLower.Union

variable {R U E : Type*}

/-- Balance on every subset, and strictness on every proper nonempty subset. -/
structure StrictlyBalanced [Fintype U] (F : SimpleGraph (R ⊕ U))
    [Fintype F.edgeSet] : Prop where
  balanced : Balanced F
  strict : ∀ S : Finset U, S.Nonempty → S ≠ univ →
    F.edgeFinset.card * S.card < Fintype.card U * (incidentEdges F S).card

/-- Edges of an arbitrary graph with distinct private leaves. -/
def leafEdge (G : SimpleGraph U) (p : R → U) : R ⊕ G.edgeSet → (withLeaves G p).edgeSet
  | .inl r => ⟨s(.inl r, .inr (p r)), rfl⟩
  | .inr e => (withLeavesCoreCopy G p).mapEdgeSet e

theorem leafEdge_injective (G : SimpleGraph U) (p : R → U) :
    Function.Injective (leafEdge G p) := by
  rintro (r | ⟨⟨u,v⟩,he⟩) (s | ⟨⟨x,y⟩,hf⟩) h
  all_goals have hh := congrArg Subtype.val h
  · simp only [leafEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, false_and, or_false] at hh
    exact congrArg Sum.inl hh.1
  · simp [leafEdge, withLeavesCoreCopy, Copy.mapEdgeSet] at hh
  · simp [leafEdge, withLeavesCoreCopy, Copy.mapEdgeSet] at hh
  · apply congrArg Sum.inr
    apply Subtype.ext
    change s(Sum.inr u,Sum.inr v) = s(Sum.inr x,Sum.inr y) at hh
    simpa only [Sym2.eq_iff, Sum.inr.injEq] using hh

theorem leafEdge_surjective (G : SimpleGraph U) (p : R → U) :
    Function.Surjective (leafEdge G p) := by
  rintro ⟨⟨r | u,s | v⟩,h⟩
  · exact h.elim
  · change v = p r at h
    subst v
    exact ⟨.inl r,rfl⟩
  · change u = p s at h
    subst u
    exact ⟨.inl s,Subtype.ext Sym2.eq_swap⟩
  · exact ⟨.inr ⟨s(u,v),h⟩,rfl⟩

/-- Each root edge and each old edge occurs exactly once. -/
def leafEdgeEquiv (G : SimpleGraph U) (p : R → U) :
    R ⊕ G.edgeSet ≃ (withLeaves G p).edgeSet :=
  Equiv.ofBijective (leafEdge G p) ⟨leafEdge_injective G p,leafEdge_surjective G p⟩

@[simp] theorem leafEdgeEquiv_apply (G : SimpleGraph U) (p : R → U) (i : R ⊕ G.edgeSet) :
    leafEdgeEquiv G p i = leafEdge G p i := rfl

theorem withLeaves_edge_count [Fintype R] [Fintype U] (G : SimpleGraph U) (p : R → U) :
    (withLeaves G p).edgeFinset.card = Fintype.card R + G.edgeFinset.card := by
  rw [edgeFinset_card, ← Fintype.card_congr (leafEdgeEquiv G p), Fintype.card_sum,
    ← edgeFinset_card]

/-- A supported allocation with a positive escaping share gives the strict
inequality for one subset. No connectedness hypothesis on that subset occurs. -/
theorem strict_subset_of_allocation [Fintype U] [Fintype E]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (e : E ≃ F.edgeSet) (w : E → U → ℕ)
    (hvertex : ∀ u, ∑ i, w i u = F.edgeFinset.card)
    (hedge : ∀ i, ∑ u, w i u ≤ Fintype.card U)
    (hsupport : ∀ i u, w i u ≠ 0 → Sum.inr u ∈ (e i).val)
    (S : Finset U)
    (hescape : ∃ i : E, (∃ u ∈ S, Sum.inr u ∈ (e i).val) ∧
      ∃ v, v ∉ S ∧ 0 < w i v) :
    F.edgeFinset.card * S.card < Fintype.card U * (incidentEdges F S).card := by
  let I : Finset E := univ.filter (fun i => ∃ u ∈ S, Sum.inr u ∈ (e i).val)
  have hzero (i : E) (hi : i ∉ I) : ∑ u ∈ S, w i u = 0 := by
    apply sum_eq_zero
    intro u hu
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _,u,hu,hsupport i u h⟩)
  have hsum (i : E) : ∑ u ∈ S, w i u ≤ Fintype.card U :=
    (sum_le_univ_sum_of_nonneg (s := S) (fun _ => Nat.zero_le _)).trans (hedge i)
  obtain ⟨i, hi, v, hv, hw⟩ := hescape
  have hiI : i ∈ I := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hlt : ∑ u ∈ S, w i u < Fintype.card U := by
    have hh := (sum_le_univ_sum_of_nonneg (s := insert v S)
      (f := w i) (fun _ => Nat.zero_le _)).trans (hedge i)
    rw [sum_insert hv] at hh
    omega
  calc
    F.edgeFinset.card * S.card = ∑ u ∈ S, ∑ i, w i u := by
      simp only [hvertex, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
    _ = ∑ i, ∑ u ∈ S, w i u := sum_comm
    _ = ∑ i ∈ I, ∑ u ∈ S, w i u := by
      symm
      exact sum_subset (subset_univ I) (fun i _ hi => hzero i hi)
    _ < ∑ _i ∈ I, Fintype.card U :=
      sum_lt_sum (fun j _ => hsum j) ⟨i,hiI,hlt⟩
    _ = Fintype.card U * (incidentEdges F S).card := by
      rw [sum_const, nsmul_eq_mul]
      change I.card * Fintype.card U = _
      rw [show I.card = (incidentEdges F S).card from
        BalancedTree.card_incident_indices F e S]
      exact Nat.mul_comm _ _

/-- For a connected one-sided corona, positivity at every nonroot endpoint
upgrades allocation balance to strict balance on ALL proper nonempty sets. -/
theorem core_strictlyBalanced_of_allocation {A B : Type*} [Fintype A] [Fintype B]
    [Fintype E] (C : Core A B) (e : E ≃ C.target.edgeSet)
    (w : E → (A ⊕ B) → ℕ)
    (hvertex : ∀ u, ∑ i, w i u = C.target.edgeFinset.card)
    (hedge : ∀ i, ∑ u, w i u ≤ Fintype.card (A ⊕ B))
    (hsupport : ∀ i u, w i u ≠ 0 → Sum.inr u ∈ (e i).val)
    (hpositive : ∀ i u, Sum.inr u ∈ (e i).val → 0 < w i u) :
    StrictlyBalanced C.target := by
  refine ⟨BalancedTree.balanced_of_allocation C.target e w hvertex hedge hsupport, ?_⟩
  intro S hS hproper
  have hp : (S : Set (A ⊕ B)) ≠ Set.univ := by
    intro h
    apply hproper
    exact Finset.coe_injective (by simpa using h)
  obtain ⟨x,hx,y,hy,hxy⟩ := exists_boundary_edge C.tree.connected
    (show (S : Set (A ⊕ B)).Nonempty from hS) hp
  let d : C.target.edgeSet := ⟨s(.inr x,.inr y),hxy⟩
  apply strict_subset_of_allocation C.target e w hvertex hedge hsupport S
  refine ⟨e.symm d, ?_,y,hy,?_⟩
  · refine ⟨x,hx,?_⟩
    rw [e.apply_symm_apply]
    exact Sym2.mem_mk_left _ _
  · apply hpositive
    rw [e.apply_symm_apply]
    exact Sym2.mem_mk_right _ _

end Erdos571.CoronaWitness
