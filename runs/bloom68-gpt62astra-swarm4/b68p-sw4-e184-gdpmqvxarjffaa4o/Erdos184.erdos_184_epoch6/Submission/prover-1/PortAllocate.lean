import FormalConjecturesUtil

/-!
# Simultaneous allocation of short connector paths

`PortOracle` supplies a single path in the presence of forbidden vertices and edges.
`allocate_ports` uses it to route a finite collection of requests with bounded endpoint
and slot multiplicities. All allocated edge sets are disjoint; within each slot, the
supports are disjoint away from the marked set.
-/

set_option exponentiation.threshold 1100

namespace EG184

open SimpleGraph

variable {V I J X : Type*}

open scoped Classical in
/-- A single-request routing oracle. The interior avoids both `B` and `Z`, and the edges
avoid `W`. The degree restrictions on `W` concern exactly the vertices outside `Z`. -/
def PortOracle [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) (B : Finset V)
    (lab : V → X) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, u ≠ v → lab u = lab v →
    ∀ (Z : Finset V) (W : SimpleGraph V), u ∉ Z → v ∉ Z →
      Z.card ≤ r ^ 460 → W.edgeFinset.card ≤ r ^ 1040 →
      W.degree u ≤ r ^ 640 → W.degree v ≤ r ^ 640 → (∀ x ∉ Z, W.degree x ≤ r ^ 640) →
      ∃ p : G.Walk u v, p.IsPath ∧ 2 ≤ p.length ∧ p.length ≤ r ^ 7 ∧
        Disjoint p.edges.toFinset W.edgeFinset ∧
        ∀ x ∈ p.support, x = u ∨ x = v ∨ (x ∉ B ∧ x ∉ Z)

private def PortGood {G : SimpleGraph V} (r : ℕ) (B : Finset V) {u v : V}
    (p : G.Walk u v) : Prop :=
  p.IsPath ∧ 2 ≤ p.length ∧ p.length ≤ r ^ 7 ∧
    ∀ x ∈ p.support, x = u ∨ x = v ∨ x ∉ B

private def PortPair [DecidableEq V] {G : SimpleGraph V} (B : Finset V) (s t : J)
    {a b c d : V} (p : G.Walk a b) (q : G.Walk c d) : Prop :=
  Disjoint p.edges.toFinset q.edges.toFinset ∧
    (s = t → Disjoint (p.support.toFinset \ B) (q.support.toFinset \ B))

private theorem portPair_symm [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {s t : J}
    {a b c d : V} {p : G.Walk a b} {q : G.Walk c d} (h : PortPair B s t p q) :
    PortPair B t s q p := ⟨h.1.symm, fun he => (h.2 he.symm).symm⟩

private theorem port_two_mul_pow_le {r a b : ℕ} (hr : 2 ≤ r) (hab : a + 1 ≤ b) :
    2 * r ^ a ≤ r ^ b := calc
  2 * r ^ a ≤ r * r ^ a := Nat.mul_le_mul_right _ hr
  _ = r ^ (a + 1) := (pow_succ' r a).symm
  _ ≤ r ^ b := Nat.pow_le_pow_right (by omega) hab

open scoped Classical in
private theorem port_realize_edges [Fintype V] {G : SimpleGraph V} (E : Finset (Sym2 V))
    (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) : ∃ W : SimpleGraph V, W.edgeFinset = E := by
  refine ⟨fromEdgeSet E, ?_⟩
  ext e
  simp only [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff]
  exact ⟨And.left, fun he => ⟨he, G.edgeSet_subset_compl_diagSet (hE he)⟩⟩

open scoped Classical in
/-- The graph of all previously used edges has few edges in total, and has small degree
at marked vertices: only requests having `v` as an endpoint can contribute at `v`. -/
private theorem port_used_graph [Fintype V] [DecidableEq V] [Fintype I] {G : SimpleGraph V}
    {r : ℕ} (hr : 10 ≤ r) (B : Finset V) {src dst : I → V} (P : Finset I)
    (f : ∀ j, G.Walk (src j) (dst j)) (old : ∀ j ∈ P, PortGood r B (f j))
    (hsize : Fintype.card I ≤ r ^ 1018)
    (hload : ∀ v ∈ B, (Finset.univ.filter (fun j => src j = v ∨ dst j = v)).card ≤ 2 * r ^ 611) :
    ∃ W : SimpleGraph V, (∀ j ∈ P, (f j).edges.toFinset ⊆ W.edgeFinset) ∧
      W.edgeFinset.card ≤ r ^ 1040 ∧ ∀ v ∈ B, W.degree v ≤ r ^ 640 := by
  let F (j : I) := (f j).edges.toFinset
  let E := P.biUnion F
  have hE : (E : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨j, _, hje⟩ := Finset.mem_biUnion.mp (show e ∈ P.biUnion F from he)
    exact (f j).edges_subset_edgeSet (List.mem_toFinset.mp hje)
  obtain ⟨W, hW⟩ := port_realize_edges E hE
  have hF (j : I) (hj : j ∈ P) : (F j).card ≤ r ^ 7 := calc
    (F j).card ≤ (f j).edges.length := List.toFinset_card_le _
    _ = (f j).length := (f j).length_edges
    _ ≤ r ^ 7 := (old j hj).2.2.1
  refine ⟨W, fun j hj => hW ▸ Finset.subset_biUnion_of_mem F hj, ?_, ?_⟩
  · calc
      W.edgeFinset.card = E.card := congrArg Finset.card hW
      _ ≤ P.card * r ^ 7 := Finset.card_biUnion_le_card_mul P F _ hF
      _ ≤ r ^ 1018 * r ^ 7 := Nat.mul_le_mul_right _ (P.card_le_univ.trans hsize)
      _ = r ^ (1018 + 7) := (pow_add r 1018 7).symm
      _ ≤ r ^ 1040 := Nat.pow_le_pow_right (by omega) (by decide)
  · intro v hv
    let Q := P.filter fun j => src j = v ∨ dst j = v
    have hQ : Q.card ≤ 2 * r ^ 611 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ P))).trans (hload v hv)
    have hinc : W.incidenceFinset v ⊆ Q.biUnion F := by
      intro e he
      rw [W.incidenceFinset_eq_filter v, Finset.mem_filter, hW] at he
      obtain ⟨j, hj, hje⟩ := Finset.mem_biUnion.mp he.1
      have hs : v ∈ (f j).support := Walk.mem_support_of_mem_edges (List.mem_toFinset.mp hje) he.2
      have hend : src j = v ∨ dst j = v := by
        rcases (old j hj).2.2.2 v hs with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
        · exact (h hv).elim
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hend⟩, hje⟩
    calc
      W.degree v = (W.incidenceFinset v).card := (W.card_incidenceFinset_eq_degree v).symm
      _ ≤ (Q.biUnion F).card := Finset.card_le_card hinc
      _ ≤ Q.card * r ^ 7 := Finset.card_biUnion_le_card_mul Q F _ fun j hj =>
        hF j (Finset.mem_filter.mp hj).1
      _ ≤ (2 * r ^ 611) * r ^ 7 := Nat.mul_le_mul_right _ hQ
      _ = 2 * r ^ (611 + 7) := by rw [pow_add, Nat.mul_assoc]
      _ ≤ r ^ 640 := port_two_mul_pow_le (by omega) (by decide)

open scoped Classical in
/-- Handshaking bounds the number of overloaded vertices, even away from the marked set. -/
private theorem port_overloaded_card [Fintype V] (W : SimpleGraph V) {r : ℕ} (hr : 10 ≤ r)
    (hw : W.edgeFinset.card ≤ r ^ 1040) :
    (Finset.univ.filter (fun x => r ^ 640 < W.degree x)).card ≤ r ^ 401 := by
  let H := Finset.univ.filter fun x => r ^ 640 < W.degree x
  apply Nat.le_of_mul_le_mul_right (c := r ^ 640) _ (Nat.pow_pos (by omega))
  calc
    H.card * r ^ 640 = ∑ _x ∈ H, r ^ 640 := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ x ∈ H, W.degree x := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2.le
    _ ≤ ∑ x, W.degree x := Finset.sum_le_sum_of_subset (Finset.subset_univ H)
    _ = 2 * W.edgeFinset.card := W.sum_degrees_eq_twice_card_edges
    _ ≤ 2 * r ^ 1040 := Nat.mul_le_mul_left 2 hw
    _ ≤ r ^ (401 + 640) := port_two_mul_pow_le (by omega) (by decide)
    _ = r ^ 401 * r ^ 640 := pow_add r 401 640

private theorem port_slot_card [DecidableEq V] {G : SimpleGraph V} (B : Finset V)
    {src dst : I → V} (f : ∀ j, G.Walk (src j) (dst j)) {r : ℕ} (hr : 10 ≤ r)
    (Q : Finset I) (hq : Q.card ≤ r ^ 245) (hlen : ∀ j ∈ Q, (f j).length ≤ r ^ 7) :
    (Q.biUnion (fun j => (f j).support.toFinset \ B)).card ≤ r ^ 401 := by
  have hper (j : I) (hj : j ∈ Q) : ((f j).support.toFinset \ B).card ≤ r ^ 8 := calc
    _ ≤ (f j).support.toFinset.card := Finset.card_le_card Finset.sdiff_subset
    _ ≤ (f j).support.length := List.toFinset_card_le _
    _ = (f j).length + 1 := (f j).length_support
    _ ≤ r ^ 7 + r ^ 7 := Nat.add_le_add (hlen j hj) (Nat.pow_pos (by omega))
    _ = 2 * r ^ 7 := (two_mul _).symm
    _ ≤ r ^ 8 := port_two_mul_pow_le (by omega) (by decide)
  calc
    _ ≤ Q.card * r ^ 8 := Finset.card_biUnion_le_card_mul Q _ _ hper
    _ ≤ r ^ 245 * r ^ 8 := Nat.mul_le_mul_right _ hq
    _ = r ^ (245 + 8) := (pow_add r 245 8).symm
    _ ≤ r ^ 401 := Nat.pow_le_pow_right (by omega) (by decide)

open scoped Classical in
private theorem port_fresh [Fintype V] [DecidableEq V] [Fintype I] {G : SimpleGraph V}
    {r : ℕ} {B : Finset V} {lab : V → X} (oracle : PortOracle r G B lab) (hr : 10 ≤ r)
    (slot : I → J) (src dst : I → V)
    (hend : ∀ i, src i ∈ B ∧ dst i ∈ B ∧ src i ≠ dst i ∧ lab (src i) = lab (dst i))
    (hsize : Fintype.card I ≤ r ^ 1018)
    (hslot : ∀ i, (Finset.univ.filter (fun j => slot j = slot i)).card ≤ r ^ 245)
    (hload : ∀ v ∈ B, (Finset.univ.filter (fun j => src j = v ∨ dst j = v)).card ≤ 2 * r ^ 611)
    (P : Finset I) (f : ∀ j, G.Walk (src j) (dst j)) (old : ∀ j ∈ P, PortGood r B (f j))
    (i : I) : ∃ p : G.Walk (src i) (dst i), PortGood r B p ∧
        ∀ j ∈ P, PortPair B (slot i) (slot j) p (f j) := by
  obtain ⟨W, hsub, hw, hdeg⟩ := port_used_graph hr B P f old hsize hload
  let H := Finset.univ.filter fun x => r ^ 640 < W.degree x
  let Q := P.filter fun j => slot j = slot i
  let S := Q.biUnion fun j => (f j).support.toFinset \ B
  let Z := H ∪ S
  have hH : H.card ≤ r ^ 401 := port_overloaded_card W hr hw
  have hQ : Q.card ≤ r ^ 245 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ P))).trans (hslot i)
  have hS : S.card ≤ r ^ 401 := port_slot_card B f hr Q hQ fun j hj =>
    (old j (Finset.mem_filter.mp hj).1).2.2.1
  have hZ : Z.card ≤ r ^ 460 := calc
    Z.card ≤ H.card + S.card := Finset.card_union_le _ _
    _ ≤ r ^ 401 + r ^ 401 := Nat.add_le_add hH hS
    _ = 2 * r ^ 401 := (two_mul _).symm
    _ ≤ r ^ 460 := port_two_mul_pow_le (by omega) (by decide)
  have hB (v : V) (hv : v ∈ B) : v ∉ Z := by
    intro hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (not_lt_of_ge (hdeg v hv)) (Finset.mem_filter.mp h).2
    · obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_sdiff.mp hx).2 hv
  have hsafe (x : V) (hx : x ∉ Z) : W.degree x ≤ r ^ 640 := by
    apply le_of_not_gt
    intro h
    exact hx (Finset.mem_union_left S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  obtain ⟨hu, hv, huv, hlab⟩ := hend i
  obtain ⟨p, hp, hlo, hlen, hd, hs⟩ := oracle _ hu _ hv huv hlab Z W (hB _ hu) (hB _ hv)
    hZ hw (hdeg _ hu) (hdeg _ hv) hsafe
  refine ⟨p, ⟨hp, hlo, hlen, ?_⟩, ?_⟩
  · intro x hx
    exact (hs x hx).imp_right fun h => h.imp_right And.left
  · intro j hj
    refine ⟨Disjoint.mono_right (hsub j hj) hd, fun heq => Finset.disjoint_left.mpr ?_⟩
    intro x hxi hxj
    obtain ⟨hxp, hxB⟩ := Finset.mem_sdiff.mp hxi
    have hxZ : x ∈ Z := Finset.mem_union_right H (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩, hxj⟩)
    rcases hs x (List.mem_toFinset.mp hxp) with h | h | h
    · exact hxB (h.symm ▸ hu)
    · exact hxB (h.symm ▸ hv)
    · exact h.2 hxZ

open scoped Classical in
/-- Allocate all requests simultaneously. Distinct requests never share an edge; when
their slots coincide, they do not even share a vertex outside `B`. -/
theorem allocate_ports [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {r : ℕ} {G : SimpleGraph V} {B : Finset V} {lab : V → X}
    (oracle : PortOracle r G B lab) (hr : 10 ≤ r) (slot : I → J) (src dst : I → V)
    (hend : ∀ i, src i ∈ B ∧ dst i ∈ B ∧ src i ≠ dst i ∧ lab (src i) = lab (dst i))
    (hsize : Fintype.card I ≤ r ^ 1018)
    (hslot : ∀ i, (Finset.univ.filter (fun j => slot j = slot i)).card ≤ r ^ 245)
    (hload : ∀ v ∈ B, (Finset.univ.filter (fun i => src i = v ∨ dst i = v)).card ≤ 2 * r ^ 611) :
    ∃ paths : ∀ i, G.Walk (src i) (dst i),
      (∀ i, (paths i).IsPath ∧ 2 ≤ (paths i).length ∧ (paths i).length ≤ r ^ 7 ∧
        ∀ x ∈ (paths i).support, x = src i ∨ x = dst i ∨ x ∉ B) ∧
      Pairwise (fun i j => Disjoint (paths i).edges.toFinset (paths j).edges.toFinset) ∧
      ∀ i j, i ≠ j → slot i = slot j → ∀ x, x ∉ B → x ∈ (paths i).support →
        x ∉ (paths j).support := by
  -- Supply defaults for the as-yet unallocated entries of a dependent family.
  have inhabitedWalk (i : I) : Nonempty (G.Walk (src i) (dst i)) := by
    obtain ⟨hu, hv, huv, hlab⟩ := hend i
    obtain ⟨p, _⟩ := oracle _ hu _ hv huv hlab ∅ ⊥ (by simp) (by simp) (by simp)
      (by simp [edgeFinset]) (by simp) (by simp) (by simp)
    exact ⟨p⟩
  have alloc (P : Finset I) : ∃ f : ∀ j, G.Walk (src j) (dst j),
      (∀ j ∈ P, PortGood r B (f j)) ∧
      (P : Set I).Pairwise (fun j k => PortPair B (slot j) (slot k) (f j) (f k)) := by
    induction P using Finset.induction_on with
    | empty => exact ⟨fun i => Classical.choice (inhabitedWalk i), by simp, by simp⟩
    | insert i P hi ih =>
      obtain ⟨f, hf, hpair⟩ := ih
      obtain ⟨p, hp, hnew⟩ := port_fresh oracle hr slot src dst hend hsize hslot hload P f hf i
      let f' := Function.update f i p
      have hfi : f' i = p := Function.update_self i p f
      have hfj (j : I) (hj : j ∈ P) : f' j = f j :=
        Function.update_of_ne (fun (h : j = i) => hi (h ▸ hj)) p f
      refine ⟨f', ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [hfi]
        · rw [hfj j hj]
          exact hf j hj
      · rw [Finset.coe_insert]
        apply Set.Pairwise.insert
        · intro j hj k hk hjk
          rw [hfj j hj, hfj k hk]
          exact hpair hj hk hjk
        · intro j hj _
          rw [hfi, hfj j hj]
          exact ⟨hnew j hj, portPair_symm (hnew j hj)⟩
  obtain ⟨f, hgood, hpair⟩ := alloc Finset.univ
  have both {i j : I} (hij : i ≠ j) : PortPair B (slot i) (slot j) (f i) (f j) :=
    hpair (Finset.mem_univ i) (Finset.mem_univ j) hij
  refine ⟨f, fun i => hgood i (Finset.mem_univ i), fun _ _ hij => (both hij).1, ?_⟩
  intro i j hij heq x hx hxi hxj
  exact Finset.disjoint_left.mp ((both hij).2 heq)
    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hxi, hx⟩)
    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hxj, hx⟩)

end EG184
