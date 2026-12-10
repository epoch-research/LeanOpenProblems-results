import Submission.RouterLink

/-! # Finite families of edge-disjoint client connections -/

namespace Erdos184.Router
open SimpleGraph

variable {V ι κ : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The relays visited by a connector. -/
def relayVertices (R : Finset V) {x y : V} (p : G.Walk x y) := p.support.toFinset ∩ R

theorem usedAt_path_start_le_one {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    usedAt p.edges.toFinset x ≤ 1 := by
  cases p with
  | nil => simp [usedAt]
  | @cons x w y h q =>
    have hn := ((Walk.cons_isPath_iff h q).mp hp).2
    rw [← Finset.card_singleton s(x,w)]
    apply Finset.card_le_card
    intro e he
    obtain ⟨he, hx⟩ := Finset.mem_filter.mp he
    rcases List.mem_cons.mp (List.mem_toFinset.mp he) with rfl | heq
    · exact Finset.mem_singleton_self _
    · exact False.elim (hn (Walk.mem_support_of_mem_edges heq hx))

/-- A single connector charges at most one incident edge to a client it meets,
and no edge to any client other than its endpoints. -/
theorem Link.usedAt_le {x y v : V} {p : G.Walk x y} {R B : Finset V} {F : Finset (Sym2 V)}
    {L : ℕ} (h : Link R B F L p) (hv : v ∉ R) :
    usedAt p.edges.toFinset v ≤ if x = v ∨ y = v then 1 else 0 := by
  split_ifs with heq
  · rcases heq with rfl | rfl
    · exact usedAt_path_start_le_one h.simple
    · simpa using usedAt_path_start_le_one h.simple.reverse
  · apply Nat.le_zero.mpr
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he, hve⟩ := Finset.mem_filter.mp he
    rcases h.inside v (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) hve) with h | h | h
    · exact heq (Or.inl h.symm)
    · exact heq (Or.inr h.symm)
    · exact hv (Finset.mem_sdiff.mp h).1

/-- Batches only affect vertex-disjointness of relays. Edge-disjointness holds
even across different batches. -/
structure Family {x y : ι → V} (b : ι → κ) (R : Finset V) (F : Finset (Sym2 V))
    (L : ℕ) (I : Finset ι) (p : ∀ i, G.Walk (x i) (y i)) : Prop where
  link : ∀ i ∈ I, Link R ∅ F L (p i)
  edges : (I : Set ι).PairwiseDisjoint (fun i ↦ (p i).edges.toFinset)
  relays : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → b i = b j → Disjoint (relayVertices R (p i)) (relayVertices R (p j))

variable {x y : ι → V} {b : ι → κ} {R : Finset V} {F₀ : Finset (Sym2 V)} {L : ℕ}
  {I : Finset ι} {p : ∀ i, G.Walk (x i) (y i)}

theorem Family.card_used_le (h : Family b R F₀ L I p) :
    (F₀ ∪ I.biUnion (fun i ↦ (p i).edges.toFinset)).card ≤ F₀.card + I.card * L := by
  apply (Finset.card_union_le _ _).trans (Nat.add_le_add_left _ _)
  apply Finset.card_biUnion_le.trans
  simpa using Finset.sum_le_sum (s := I) (g := fun _ ↦ L) (fun i hi ↦
    ((p i).edges.toFinset_card_le.trans_eq (p i).length_edges).trans (h.link i hi).length_le)

theorem Family.usedAt_le (h : Family b R F₀ L I p) {v : V} (hv : v ∉ R) :
    usedAt (F₀ ∪ I.biUnion fun i ↦ (p i).edges.toFinset) v ≤
      usedAt F₀ v + (I.filter fun i ↦ x i = v ∨ y i = v).card := by
  simp only [usedAt, Finset.filter_union, Finset.filter_biUnion]
  apply (Finset.card_union_le _ _).trans (Nat.add_le_add_left _ _)
  apply Finset.card_biUnion_le.trans
  rw [Finset.card_filter (fun i ↦ x i = v ∨ y i = v) I]
  exact Finset.sum_le_sum fun i hi ↦ (h.link i hi).usedAt_le hv

theorem Family.card_blocked_le [DecidableEq κ] (h : Family b R F₀ L I p) (c : κ) :
    ((I.filter fun i ↦ b i = c).biUnion fun i ↦ relayVertices R (p i)).card ≤
      (I.filter fun i ↦ b i = c).card * (L + 1) := by
  apply Finset.card_biUnion_le.trans
  simpa [relayVertices] using Finset.sum_le_sum (s := I.filter fun i ↦ b i = c) (g := fun _ ↦ L + 1) (fun i hi ↦
    ((Finset.card_le_card Finset.inter_subset_left).trans
      ((p i).support.toFinset_card_le.trans_eq (p i).length_support)).trans
      (Nat.add_le_add_right (h.link i (Finset.mem_filter.mp hi).1).length_le 1))

variable [Fintype ι] [DecidableEq κ] [DecidableRel G.Adj]

/-- Route all requests. `F₀` accounts for previously routed families. The edge
budget uses the total number of requests, whereas the vertex budget uses only
the maximum size of one class of `batch`. Neither assumes the gates are distinct. -/
theorem GatewayCore.routeFamily {Z P : Finset V} {lev : V → ℕ} {k s : ℕ}
    (C : GatewayCore G Z R P lev k s) (hs : 0 < s) (hsk : s ≤ k)
    (batch : ι → κ) (x y : ι → V) (hx : ∀ i, x i ∈ Z \ R) (hy : ∀ i, y i ∈ Z \ R)
    (hlen : ∀ i, lev (x i) + lev (y i) + 3 * (P.card / (2 * k)) ≤ L)
    (hbatch : ∀ c, (Finset.univ.filter fun i ↦ batch i = c).card * (L + 1) ≤ s)
    (hload : ∀ v ∈ Z \ R, usedAt F₀ v + (Finset.univ.filter fun i ↦ x i = v ∨ y i = v).card ≤ s)
    (hf : 2 * (F₀.card + Fintype.card ι * L) ≤ s * s)
    (hcut : F₀.card + Fintype.card ι * L + P.card * (2 * s) ≤ 8 * k * k) :
    ∃ p : ∀ i, G.Walk (x i) (y i), Family batch R F₀ L Finset.univ p := by
  classical
  have init (i : ι) : Nonempty (G.Walk (x i) (y i)) := by
    obtain ⟨q, _⟩ := C.link hs hsk (B := ∅) (F := ∅) (by simp) (by simp) (by simp; omega)
      (hx i) (hy i) (by simp [usedAt]) (by simp [usedAt])
    exact ⟨q⟩
  suffices ∀ J : Finset ι, ∃ p : ∀ i, G.Walk (x i) (y i), Family batch R F₀ L J p from this _
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨fun i ↦ (init i).some, by constructor <;> simp⟩
  | @insert i J hi ih =>
    obtain ⟨p, hp⟩ := ih
    let F := F₀ ∪ J.biUnion (fun j ↦ (p j).edges.toFinset)
    let B := (J.filter fun j ↦ batch j = batch i).biUnion fun j ↦ relayVertices R (p j)
    have hF : F.card ≤ F₀.card + Fintype.card ι * L := hp.card_used_le.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_univ _)) _)
    have hB : B.card ≤ s := (hp.card_blocked_le (batch i)).trans <| (Nat.mul_le_mul_right _
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))).trans (hbatch _)
    have hdf (v : V) (hv : v ∈ Z \ R) : usedAt F v ≤ s :=
      (hp.usedAt_le (Finset.mem_sdiff.mp hv).2).trans <| (Nat.add_le_add_left
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) _).trans
        (hload v hv)
    obtain ⟨q, hq⟩ := C.link hs hsk hB ((Nat.mul_le_mul_left 2 hF).trans hf)
      ((Nat.add_le_add_right hF _).trans hcut) (hx i) (hy i) (hdf _ (hx i)) (hdf _ (hy i))
    have hedge (j : ι) (hj : j ∈ J) : Disjoint q.edges.toFinset (p j).edges.toFinset := by
      apply Finset.disjoint_left.mpr
      intro e he hej
      exact (hq.edge _ (List.mem_toFinset.mp he)).1
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hej⟩))
    have hrelay (j : ι) (hj : j ∈ J) (heq : batch i = batch j) :
        Disjoint (relayVertices R q) (relayVertices R (p j)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hzj
      obtain ⟨hzq, hzR⟩ := Finset.mem_inter.mp hz
      rcases hq.inside z (List.mem_toFinset.mp hzq) with h | h | h
      · exact (Finset.mem_sdiff.mp (hx i)).2 (h ▸ hzR)
      · exact (Finset.mem_sdiff.mp (hy i)).2 (h ▸ hzR)
      · exact (Finset.mem_sdiff.mp h).2 <| Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩, hzj⟩
    let p' := Function.update p i q
    have hnew : p' i = q := Function.update_self ..
    have hold {j} (hj : j ∈ J) : p' j = p j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
    refine ⟨p', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hnew]
        refine ⟨hq.simple, hq.length_le.trans (hlen _), ?_, ?_⟩
        · intro v hv
          exact (hq.inside v hv).imp_right fun h ↦ h.imp_right fun hv ↦ by
            simpa using (Finset.mem_sdiff.mp hv).1
        · intro e he
          obtain ⟨hef, v, hv, hve⟩ := hq.edge e he
          exact ⟨fun hf ↦ hef (Finset.mem_union_left _ hf), v, by simpa using (Finset.mem_sdiff.mp hv).1, hve⟩
      · rw [hold hj]
        exact hp.link _ hj
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      constructor
      · intro j hj j' hj' hn
        change Disjoint (p' j).edges.toFinset (p' j').edges.toFinset
        rw [hold hj, hold hj']
        exact hp.edges hj hj' hn
      · intro j hj _
        simpa only [hold hj, hnew] using hedge j hj
    · intro j hj j' hj' hn heq
      by_cases hji : j = i
      · subst j
        have hj' := (Finset.mem_insert.mp hj').resolve_left hn.symm
        simpa only [hnew, hold hj'] using hrelay _ hj' heq
      have hj := (Finset.mem_insert.mp hj).resolve_left hji
      by_cases hji' : j' = i
      · subst j'
        simpa only [hnew, hold hj] using (hrelay _ hj heq.symm).symm
      have hj' := (Finset.mem_insert.mp hj').resolve_left hji'
      simpa only [hold hj, hold hj'] using hp.relays _ hj _ hj' hn heq

end Erdos184.Router
