import Submission.E184.Splice

/-! # Paying for all routed batches at a single core -/

namespace Erdos184.EG
open SimpleGraph Erdos184.Router

variable {V β : Type*} [DecidableEq V]

abbrev BatchSlot (n : β → ℕ) := Σ c, Fin (n c + 1)

/-- Cyclic successor inside each batch. -/
def turn (n : β → ℕ) : Equiv.Perm (BatchSlot n) where
  toFun i := ⟨i.1, i.2 + 1⟩
  invFun i := ⟨i.1, i.2 - 1⟩
  left_inv := by rintro ⟨c, i⟩; simp
  right_inv := by rintro ⟨c, i⟩; simp

theorem mem_pathEdges_end {l : List V} {e : Sym2 V} (he : e ∈ pathEdges l) {v : V} (hv : v ∈ e) : v ∈ l := by
  induction l with
  | nil => simp at he
  | cons x l ih =>
    cases l with
    | nil => simp at he
    | cons y t =>
      rcases Finset.mem_insert.mp he with rfl | he
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih he)

variable [Fintype β] {n : β → ℕ}

theorem card_filter_batchSlot [DecidableEq β] (c : β) :
    (Finset.univ.filter fun i : BatchSlot n ↦ i.1 = c).card = n c + 1 := by
  let f : Fin (n c + 1) → BatchSlot n := fun i ↦ ⟨c, i⟩
  have h : (Finset.univ.filter fun i : BatchSlot n ↦ i.1 = c) = Finset.univ.image f := by
    ext ⟨d, i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro rfl; exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩; exact (congrArg Sigma.fst hj).symm
  rw [h, Finset.card_image_of_injective _ (show Function.Injective f from @sigma_mk_injective β (fun c ↦ Fin (n c + 1)) c)]; simp

/-- Reindexing all starts by cyclic successor does not increase the combined
terminal load of a non-loop base family. -/
theorem card_filter_turn_le (a z : BatchSlot n → V) (hne : ∀ i, a i ≠ z i) (v : V) :
    (Finset.univ.filter fun i ↦ z i = v ∨ a (turn n i) = v).card ≤
      (Finset.univ.filter fun i ↦ a i = v ∨ z i = v).card := by
  classical
  have heq : (Finset.univ.filter fun i ↦ a (turn n i) = v).card = (Finset.univ.filter fun i ↦ a i = v).card := by
    apply Finset.card_bij (fun i _ ↦ turn n i)
    · intro i hi; simpa using hi
    · intro _ _ _ _ h; exact (turn n).injective h
    · intro i hi; refine ⟨(turn n).symm i, ?_, (turn n).apply_symm_apply _⟩; simpa using hi
  have hd : Disjoint (Finset.univ.filter fun i ↦ a i = v) (Finset.univ.filter fun i ↦ z i = v) :=
    Finset.disjoint_left.mpr fun _ hi hj ↦ hne _ ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  rw [Finset.filter_or, Finset.filter_or, Finset.card_union_of_disjoint hd]
  exact (Finset.card_union_le _ _).trans (by rw [heq, Nat.add_comm])

/-- The base edge set of a batch array. Endpoints are made explicit to cover
both arbitrary nontrivial simple paths and two-edge paths via an outside vertex. -/
def baseUnion (a z : BatchSlot n → V) (m : BatchSlot n → List V) : ESet V :=
  Finset.univ.biUnion fun i ↦ pathEdges ((a i :: m i) ++ [z i])

/-- Pay exactly one piece per batch. The returned used edges are disjoint from
all bases and lie inside the relay pool. Both size and terminal-load bounds
are returned for use with `gatewayBank`. -/
theorem closeBatches [DecidableEq β] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Z R P : Finset V} {lev : V → ℕ} {k s L : ℕ}
    (C : GatewayCore G Z R P lev k s) (hs : 0 < s) (hsk : s ≤ k)
    (a z : BatchSlot n → V) (m : BatchSlot n → List V)
    (ha : ∀ i, a i ∈ Z \ R) (hz : ∀ i, z i ∈ Z \ R)
    (hn : ∀ i, ((a i :: m i) ++ [z i]).Nodup)
    (hoff : ∀ i, ∀ v ∈ (a i :: m i) ++ [z i], v ∉ R)
    (hvs : ∀ (c : β) (i j : Fin (n c + 1)), i ≠ j →
      List.Disjoint ((a ⟨c,i⟩ :: m ⟨c,i⟩) ++ [z ⟨c,i⟩]) ((a ⟨c,j⟩ :: m ⟨c,j⟩) ++ [z ⟨c,j⟩]))
    (hes : ∀ i j, i ≠ j → Disjoint (pathEdges ((a i :: m i) ++ [z i])) (pathEdges ((a j :: m j) ++ [z j])))
    (hlen : ∀ i, lev (z i) + lev (a (turn n i)) + 3 * (P.card / (2 * k)) ≤ L)
    (hbatch : ∀ c, (n c + 1) * (L + 1) ≤ s)
    (hload : ∀ v ∈ Z \ R, (Finset.univ.filter fun i ↦ a i = v ∨ z i = v).card ≤ s)
    (hf : 2 * (Fintype.card (BatchSlot n) * L) ≤ s * s)
    (hc : Fintype.card (BatchSlot n) * L + P.card * (2 * s) ≤ 8 * k * k) :
    ∃ used : ESet V, used ⊆ relayPool G Z R ∧ Disjoint (baseUnion a z m) used ∧
      Cost (baseUnion a z m ∪ used) (Fintype.card β) ∧ used.card ≤ Fintype.card (BatchSlot n) * L ∧
      ∀ v ∉ R, usedAt used v ≤ (Finset.univ.filter fun i ↦ a i = v ∨ z i = v).card := by
  classical
  have hne (i) : a i ≠ z i := fun h ↦ (List.nodup_append'.mp (hn i)).2.2
    (List.mem_cons_self ..) (by simp [h])
  obtain ⟨q, hq⟩ := C.routeFamily (F₀ := ∅) hs hsk Sigma.fst z (fun i ↦ a (turn n i)) hz (fun i ↦ ha _) hlen
    (fun c ↦ by rw [card_filter_batchSlot]; exact hbatch c)
    (fun v hv ↦ by simpa [usedAt] using (card_filter_turn_le a z hne v).trans (hload _ hv))
    (by simpa using hf) (by simpa using hc)
  let base (i : BatchSlot n) := pathEdges ((a i :: m i) ++ [z i])
  let conn (i : BatchSlot n) := (q i).edges.toFinset
  let used := Finset.univ.biUnion conn
  have link i := hq.link i (Finset.mem_univ _)
  have cross i j : Disjoint (base i) (conn j) := by
    apply Finset.disjoint_left.mpr
    intro e hei hej
    obtain ⟨_, w, hw, hwe⟩ := (link j).edge _ (List.mem_toFinset.mp hej)
    exact hoff i _ (mem_pathEdges_end hei hwe) ((Finset.mem_sdiff.mp hw).1)
  let paid (c : β) : ESet V := Finset.univ.biUnion fun i : Fin (n c + 1) ↦ base ⟨c,i⟩ ∪ conn ⟨c,i⟩
  have hpiece (c : β) : IsPiece (paid c) := by
    apply isPiece_splice (a := fun i ↦ a ⟨c,i⟩) (z := fun i ↦ z ⟨c,i⟩) (m := fun i ↦ m ⟨c,i⟩)
      (q := fun i ↦ q ⟨c,i⟩) (fun i ↦ hn _) (fun i ↦ hoff _) (hvs c) (fun i ↦ link _)
    intro i j hij
    exact hq.relays _ (Finset.mem_univ _) _ (Finset.mem_univ _) (fun h ↦ hij (@sigma_mk_injective β (fun c ↦ Fin (n c + 1)) c i j h)) rfl
  have hpd : (Set.univ : Set β).PairwiseDisjoint paid := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro e he hef
    obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp hef
    have hij : (⟨c,i⟩ : BatchSlot n) ≠ ⟨d,j⟩ := fun h ↦ hcd (congrArg Sigma.fst h)
    rcases Finset.mem_union.mp hei with hi | hi <;> rcases Finset.mem_union.mp hej with hj | hj
    · exact Finset.disjoint_left.mp (hes _ _ hij) hi hj
    · exact Finset.disjoint_left.mp (cross _ _) hi hj
    · exact Finset.disjoint_left.mp (cross _ _) hj hi
    · exact Finset.disjoint_left.mp (hq.edges (Finset.mem_univ _) (Finset.mem_univ _) hij) hi hj
  have heq : Finset.univ.biUnion paid = baseUnion a z m ∪ used := by
    ext e; simp only [paid, baseUnion, used, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ,
      true_and, Sigma.exists, base, exists_or]
  refine ⟨used, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_sdiff.mp (subset_relayPool_of_link (link i) C.relay_sub (Finset.mem_sdiff.mp (hz i)).1
      (Finset.mem_sdiff.mp (ha _)).1 hi)).1
  · apply Finset.disjoint_left.mpr
    intro e he hef
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hef
    exact Finset.disjoint_left.mp (cross _ _) hi hj
  · rw [← heq]
    simpa using Cost.biUnion Finset.univ paid (fun _ ↦ 1) (by simpa using hpd) (fun c _ ↦ Cost.piece (hpiece c))
  · simpa [used, conn] using hq.card_used_le
  · intro v hv
    exact (by simpa [used, conn, usedAt] using hq.usedAt_le hv :
      usedAt used v ≤ (Finset.univ.filter fun i ↦ z i = v ∨ a (turn n i) = v).card).trans (card_filter_turn_le _ _ hne _)

end Erdos184.EG
