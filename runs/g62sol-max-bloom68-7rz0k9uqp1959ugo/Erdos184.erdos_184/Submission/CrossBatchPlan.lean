import Submission.CrossBatchPairing
import Submission.CrossBatchBlocks

/-! # Crossing batches and their routing requests

`Plan` is the combinatorial output before routing. Requests are indexed by the original
pairs, with a cyclic successor in each nonempty batch. The endpoint slots are a permutation
of those of the base paths, so they can be charged to edges already removed from the
residual graph. -/

namespace Erdos184.CrossBatch

open SimpleGraph
open scoped BigOperators

universe u
variable {V : Type u} {F : SimpleGraph V} {S A W : Finset V} {b : ℕ}

/-- A proper coloring of the conflict graph with `|W|` colors. -/
theorem Pairing.exists_coloring (p : Pairing F A W) (hF : On F S) {D : ℕ}
    (hdeg : ∀ v ∈ A, CutDense.degreeIn F S v ≤ D) (hD : D ≤ W.card / 4) :
    ∃ c : Fin p.size → Fin W.card, ∀ ⦃i j⦄, p.conflict.Adj i j → c i ≠ c j := by
  apply exists_color
  intro i
  have h := p.conflict_degree_le hF hdeg i
  have hw : 0 < W.card := Finset.card_pos.mpr ⟨p.x i, p.subset (p.endpoint_inside (i, false))⟩
  omega

/-- A request plan for the crossing edges from `A` to vertices outside `W`. -/
structure Plan (F : SimpleGraph V) (A W : Finset V) (b : ℕ) where
  pairing : Pairing F A W
  blocks : Batching (Fin pairing.size) b
  support_disjoint : ∀ ⦃i j⦄, i ≠ j → blocks.batch i = blocks.batch j →
    (pairing.walk i).support.Disjoint (pairing.walk j).support
  count_le : (blocks.count : ℝ) ≤ (W.card : ℝ) + (pairing.size : ℝ) / (b : ℝ)

/-- Batch a given pairing, keeping the pairing itself unchanged. -/
theorem Pairing.exists_plan (p : Pairing F A W) (hF : On F S) {D : ℕ}
    (hdeg : ∀ v ∈ A, CutDense.degreeIn F S v ≤ D) (hD : D ≤ W.card / 4) (hb : 0 < b) :
    ∃ P : Plan F A W b, P.pairing = p := by
  obtain ⟨c, hc⟩ := p.exists_coloring hF hdeg hD
  obtain ⟨B, hB, hcount⟩ := exists_batching c hb
  have hd ⦃i j⦄ (hne : i ≠ j) (hij : B.batch i = B.batch j) :
      (p.walk i).support.Disjoint (p.walk j).support := by
    apply List.disjoint_left.mpr
    intro v hv hv'
    exact hc (show p.conflict.Adj i j from ⟨hne, v, hv, hv'⟩) (hB hij)
  exact ⟨⟨p, B, hd, by simpa only [Fintype.card_fin] using hcount⟩, rfl⟩

/-- Plan the crossing batches. No assumptions on the host graph or on routing are needed. -/
theorem exists_plan (hF : On F S) (hAW : A ⊆ W)
    (hind : ∀ ⦃a b⦄, a ∈ W → b ∈ W → ¬ F.Adj a b) {D : ℕ}
    (hdeg : ∀ v ∈ A, CutDense.degreeIn F S v ≤ D) (hD : D ≤ W.card / 4) (hb : 0 < b) :
    Nonempty (Plan F A W b) := by
  obtain ⟨p⟩ := exists_pairing hF hAW hind
  obtain ⟨P, _⟩ := p.exists_plan hF hdeg hD hb
  exact ⟨P⟩

/-- Choose a plan without requiring a `Fintype` instance on the ambient vertex type. -/
noncomputable def plan (hF : On F S) (hAW : A ⊆ W)
    (hind : ∀ ⦃a b⦄, a ∈ W → b ∈ W → ¬ F.Adj a b) {D : ℕ}
    (hdeg : ∀ v ∈ A, CutDense.degreeIn F S v ≤ D) (hD : D ≤ W.card / 4) (hb : 0 < b) :
    Plan F A W b := Classical.choice (exists_plan hF hAW hind hdeg hD hb)

namespace Plan

variable (p : Plan F A W b)

/-- One request per base pair, indexed by the indices of the base paths. -/
abbrev Request := Fin p.pairing.size
abbrev Batch := p.blocks.Batch
abbrev batch (i : p.Request) : p.Batch := p.blocks.batch i
abbrev next : Equiv.Perm p.Request := p.blocks.next

/-- The source is the finish of the current base path; the destination is the start
of the next one in the same batch (wrapping around). -/
abbrev src (i : p.Request) : V := p.pairing.y i
abbrev dst (i : p.Request) : V := p.pairing.x (p.next i)

noncomputable abbrev paired : SimpleGraph V := p.pairing.paired
noncomputable abbrev residual : SimpleGraph V := p.pairing.residual

theorem src_mem (i : p.Request) : p.src i ∈ A := p.pairing.endpoint_inside (i, true)
theorem dst_mem (i : p.Request) : p.dst i ∈ A := p.pairing.endpoint_inside (p.next i, false)

/-- The bijection from connector endpoint slots to base-path endpoint slots. -/
def slotEquiv : p.Request × Bool ≃ Fin p.pairing.size × Bool where
  toFun s := if s.2 then (p.next s.1, false) else (s.1, true)
  invFun t := if t.2 then (t.1, false) else (p.next.symm t.1, true)
  left_inv := by rintro ⟨i, t⟩; cases t <;> simp
  right_inv := by rintro ⟨i, t⟩; cases t <;> simp

abbrev endpoint (s : p.Request × Bool) : V := p.pairing.endpoint (p.slotEquiv s)
abbrev endpointEdge (s : p.Request × Bool) : Sym2 V := p.pairing.edge (p.slotEquiv s)

@[simp] theorem endpoint_false (i : p.Request) : p.endpoint (i, false) = p.src i := rfl
@[simp] theorem endpoint_true (i : p.Request) : p.endpoint (i, true) = p.dst i := rfl

@[simp] theorem batch_slotEquiv (s : p.Request × Bool) : p.batch (p.slotEquiv s).1 = p.batch s.1 := by
  obtain ⟨i,t⟩ := s
  cases t <;> simp [slotEquiv]

theorem endpointEdge_injective : Function.Injective p.endpointEdge :=
  p.pairing.edge_injective.comp p.slotEquiv.injective

theorem endpointEdge_mem_paired (s : p.Request × Bool) : p.endpointEdge s ∈ p.paired.edgeSet :=
  p.pairing.mem_edgeSet_paired.mpr ⟨p.slotEquiv s, rfl⟩

/-- All endpoint slots in one batch are distinct as vertices. -/
theorem eq_slots_of_eq_endpoint {s t : p.Request × Bool} (hb : p.batch s.1 = p.batch t.1)
    (he : p.endpoint s = p.endpoint t) : s = t := by
  have hi : (p.slotEquiv s).1 = (p.slotEquiv t).1 := by
    by_contra hne
    have hd := p.support_disjoint hne (by simpa only [p.batch_slotEquiv] using hb)
    exact List.disjoint_left.mp hd (p.pairing.endpoint_mem_support (p.slotEquiv s))
      ((congrArg (fun v ↦ v ∈ (p.pairing.walk (p.slotEquiv t).1).support) he.symm).mp
        (p.pairing.endpoint_mem_support (p.slotEquiv t)))
  apply p.endpointEdge_injective
  change s(p.endpoint s, p.pairing.z (p.slotEquiv s).1) =
    s(p.endpoint t, p.pairing.z (p.slotEquiv t).1)
  rw [he, hi]

theorem src_ne_dst (i : p.Request) : p.src i ≠ p.dst i := by
  intro h
  have he : (i, false) = (i, true) := p.eq_slots_of_eq_endpoint rfl h
  exact Bool.false_ne_true (congrArg Prod.snd he)

/-- All other request endpoints in this batch. Equivalently these are all the batch's
base-path endpoints except the two used by this request. -/
def forbidden [DecidableEq V] (i : p.Request) : Finset V :=
  ((p.blocks.members (p.batch i)).erase i).biUnion (fun j ↦ {p.src j, p.dst j})

theorem mem_forbidden [DecidableEq V] {i : p.Request} {v : V} : v ∈ p.forbidden i ↔
    ∃ s : p.Request × Bool, s.1 ≠ i ∧ p.batch s.1 = p.batch i ∧ p.endpoint s = v := by
  simp only [forbidden, Finset.mem_biUnion, Finset.mem_erase, Batching.mem_members,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, ⟨hne, hb⟩, h | h⟩
    · exact ⟨(j, false), hne, hb, h.symm⟩
    · exact ⟨(j, true), hne, hb, h.symm⟩
  · rintro ⟨⟨j,t⟩, hne, hb, h⟩
    refine ⟨j, ⟨hne, hb⟩, ?_⟩
    cases t
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem endpoint_notMem_forbidden [DecidableEq V] (s : p.Request × Bool) :
    p.endpoint s ∉ p.forbidden s.1 := by
  intro h
  obtain ⟨t, hne, hb, he⟩ := p.mem_forbidden.mp h
  exact hne (congrArg Prod.fst (p.eq_slots_of_eq_endpoint hb he))

/-- In an incompatible pair, each request forbids both endpoints of the other. -/
theorem protect [DecidableEq V] {i j : p.Request} (hne : i ≠ j) (hb : p.batch i = p.batch j) :
    p.src j ∈ p.forbidden i ∧ p.dst j ∈ p.forbidden i :=
  ⟨p.mem_forbidden.mpr ⟨(j, false), hne.symm, hb.symm, rfl⟩,
    p.mem_forbidden.mpr ⟨(j, true), hne.symm, hb.symm, rfl⟩⟩

theorem card_other_requests_le (i : p.Request) : ((p.blocks.members (p.batch i)).erase i).card ≤ b - 1 := by
  rw [Finset.card_erase_of_mem (p.blocks.mem_members.mpr rfl), Batching.card_members]
  exact Nat.sub_le_sub_right (p.blocks.size_le (p.batch i)) _

theorem card_earlier_same_batch_le (i : p.Request) :
    (Finset.univ.filter fun j : p.Request ↦ j < i ∧ p.batch j = p.batch i).card ≤ b - 1 := by
  refine (Finset.card_le_card ?_).trans (p.card_other_requests_le i)
  intro j hj
  obtain ⟨hlt, hb⟩ := (Finset.mem_filter.mp hj).2
  exact Finset.mem_erase.mpr ⟨hlt.ne, p.blocks.mem_members.mpr hb⟩

/-- The routing-library forbidden set bound and avoidance by the two current endpoints. -/
theorem forbidden_bounds [DecidableEq V] (i : p.Request) :
    (p.forbidden i).card ≤ 2 * (b - 1) ∧ p.src i ∉ p.forbidden i ∧ p.dst i ∉ p.forbidden i := by
  refine ⟨?_, p.endpoint_notMem_forbidden (i, false), p.endpoint_notMem_forbidden (i, true)⟩
  unfold forbidden
  rw [Nat.mul_comm]
  exact (Finset.card_biUnion_le_card_mul _ _ 2 fun j _ ↦ Finset.card_insert_le _ _).trans
    (Nat.mul_le_mul_right _ (p.card_other_requests_le i))

theorem two_mul_card_request : 2 * Fintype.card p.Request = edgeCount p.paired := by
  rw [Fintype.card_fin, p.pairing.edgeCount_paired]

theorem card_request_le (hF : On F S) : Fintype.card p.Request ≤ edgeCount (Lift.crossGraph F A) / 2 := by
  have h := p.pairing.two_mul_size_le_crossGraph hF
  rw [Fintype.card_fin]
  omega

theorem card_request_le_cluster (hF : On F S) :
    Fintype.card p.Request ≤ edgeCount (Lift.crossGraph F W) / 2 := by
  have h := p.pairing.two_mul_size_le_cluster hF
  rw [Fintype.card_fin]
  omega

/-- A sharper bound using only the edges that are actually paired. -/
theorem count_le_paired : (p.blocks.count : ℝ) ≤ (W.card : ℝ) + (edgeCount p.paired : ℝ) / (2 * (b : ℝ)) := by
  rw [p.pairing.edgeCount_paired]
  apply p.count_le.trans
  rw [← div_div, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Batch count bounded by cluster size plus half the `A`-crossing count divided by `b`. -/
theorem count_le_crossGraph (hF : On F S) :
    (p.blocks.count : ℝ) ≤ (W.card : ℝ) + (edgeCount (Lift.crossGraph F A) : ℝ) / (2 * (b : ℝ)) := by
  refine p.count_le_paired.trans (add_le_add_right ?_ _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [p.pairing.edgeCount_paired]
  exact_mod_cast p.pairing.two_mul_size_le_crossGraph hF

/-- The bound can also use all cluster-crossing edges, not just those incident to `A`. -/
theorem count_le_cluster (hF : On F S) :
    (p.blocks.count : ℝ) ≤ (W.card : ℝ) + (edgeCount (Lift.crossGraph F W) : ℝ) / (2 * (b : ℝ)) := by
  refine p.count_le_paired.trans (add_le_add_right ?_ _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [p.pairing.edgeCount_paired]
  exact_mod_cast p.pairing.two_mul_size_le_cluster hF

/-- The weaker form of the batch bound with the full crossing count in the numerator. -/
theorem count_le_crossGraph_div (hF : On F S) :
    (p.blocks.count : ℝ) ≤ (W.card : ℝ) + (edgeCount (Lift.crossGraph F A) : ℝ) / (b : ℝ) := by
  refine (p.count_le_crossGraph hF).trans (add_le_add_right ?_ _)
  rw [← div_div]
  exact div_le_div_of_nonneg_right (div_le_self (by positivity) (by norm_num)) (by positivity)

theorem endpointLoad_eq_card [DecidableEq V] (v : V) :
    Routing.endpointLoad Finset.univ p.src p.dst v =
      Fintype.card {s : p.Request × Bool // p.endpoint s = v} := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Routing.endpointLoad, Fintype.sum_bool, endpoint_false, endpoint_true, eq_comm (a := v),
    add_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : p.src i = v <;> by_cases hy : p.dst i = v <;> simp [hx, hy]

/-- Count request endpoints using only degree already removed from the working graph. -/
theorem endpointLoad_le_paired [DecidableEq V] (hF : On F S) (v : V) :
    Routing.endpointLoad Finset.univ p.src p.dst v ≤ CutDense.degreeIn p.paired S v := by
  classical
  let f (s : {s : p.Request × Bool // p.endpoint s = v}) :=
    p.pairing.endpointSlotEmbedding hF v ⟨p.slotEquiv s.val, s.property⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext
    (p.slotEquiv.injective (congrArg Subtype.val ((p.pairing.endpointSlotEmbedding hF v).injective h)))
  rw [p.endpointLoad_eq_card]
  exact (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_coe _)

/-- Any additional endpoint load bounded by residual degree can be budgeted together with
crossing requests, without counting any original edge twice. -/
theorem endpointLoad_add_le [DecidableEq V] (hF : On F S) (v : V) {n : ℕ}
    (hn : n ≤ CutDense.degreeIn p.residual S v) :
    Routing.endpointLoad Finset.univ p.src p.dst v + n ≤ CutDense.degreeIn F S v := by
  rw [← p.pairing.degreeIn_paired_add_residual S v]
  exact add_le_add (p.endpointLoad_le_paired hF v) hn

end Plan
end Erdos184.CrossBatch
