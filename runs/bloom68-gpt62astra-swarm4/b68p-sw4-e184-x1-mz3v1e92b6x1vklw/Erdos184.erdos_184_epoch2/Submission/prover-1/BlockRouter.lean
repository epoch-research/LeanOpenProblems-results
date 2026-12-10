import Submission.BlockSpec

/-!
# Routing through a reservoir that hits the layers

Work backwards from `y` to `x`. After the first step, keep to reservoir
vertices of low used degree, outside `Q` and outside the used neighborhood
of `x`. Thus each descent has an unused edge, including the final step to
`x`. Strict decrease of depth makes the descent a path.
-/

namespace Erdos184.Blocks

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- High used degree costs at least `L ^ 8400` incidences per vertex. -/
private lemma busy_card_le (used : SimpleGraph V) (R : Finset V) {L : ℕ} (hL : 0 < L)
    (he : used.edgeFinset.card ≤ L ^ 13600) :
    (R.filter fun z ↦ L ^ 8400 ≤ used.degree z).card ≤ 2 * L ^ 5200 := by
  let B := R.filter fun z ↦ L ^ 8400 ≤ used.degree z
  apply Nat.le_of_mul_le_mul_right (c := L ^ 8400) _ (Nat.pow_pos hL)
  calc
    B.card * L ^ 8400 = ∑ _z ∈ B, L ^ 8400 := by simp
    _ ≤ ∑ z ∈ B, used.degree z := sum_le_sum fun _ hz ↦ (mem_filter.mp hz).2
    _ ≤ ∑ z, used.degree z := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * used.edgeFinset.card := used.sum_degrees_eq_twice_card_edges
    _ ≤ 2 * L ^ 13600 := Nat.mul_le_mul_left 2 he
    _ = 2 * L ^ 5200 * L ^ 8400 := by rw [Nat.mul_assoc, ← pow_add]

/-- Invariant on every internal vertex, including the first one after `y`. -/
private structure Usable (used : SimpleGraph V) (L : ℕ) (D R Q : Finset V) (x z : V) : Prop where
  inD : z ∈ D
  inR : z ∈ R
  notQ : z ∉ Q
  rootFresh : ¬ used.Adj x z
  low : used.degree z < L ^ 8400

/-- From a populated target in `D ∩ R`, delete the busy vertices, `Q`, and
both used neighborhoods. The current vertex `v` may be the endpoint `y` or
an internal vertex of low used degree. -/
private lemma pick_usable (used : SimpleGraph V) {L : ℕ} (hL : 10 ≤ L)
    {D R Q : Finset V} {x v : V}
    (he : used.edgeFinset.card ≤ L ^ 13600) (hx : used.degree x ≤ L ^ 8200)
    (hv : used.degree v ≤ L ^ 8400) (hQ : Q.card ≤ L ^ 4000)
    (S : Finset V) (hSD : S ⊆ D) (hSR : S ⊆ R) (hS : L ^ 9700 ≤ S.card) :
    ∃ z ∈ S, Usable used L D R Q x z ∧ ¬ used.Adj v z := by
  have hpos : 0 < L := by omega
  let B := R.filter fun z ↦ L ^ 8400 ≤ used.degree z
  have hB : B.card ≤ 2 * L ^ 5200 := busy_card_le used R hpos he
  let F := B ∪ Q ∪ used.neighborFinset x ∪ used.neighborFinset v
  have hF : F.card ≤ 5 * L ^ 8400 := by
    have shrink {a : ℕ} (ha : a ≤ 8400) : L ^ a ≤ L ^ 8400 := pow_le_pow_right₀ hpos ha
    calc
      F.card ≤ (B ∪ Q ∪ used.neighborFinset x).card + used.degree v := card_union_le _ _
      _ ≤ B.card + Q.card + used.degree x + used.degree v := Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le B Q) _)) _
      _ ≤ 2 * L ^ 8400 + L ^ 8400 + L ^ 8400 + L ^ 8400 := add_le_add
        (add_le_add (add_le_add (hB.trans (Nat.mul_le_mul_left 2 (shrink (by decide))))
          (hQ.trans (shrink (by decide)))) (hx.trans (shrink (by decide)))) hv
      _ = 5 * L ^ 8400 := by rw [← Nat.succ_mul, ← Nat.succ_mul, ← Nat.succ_mul]
  have hsmall : F.card < S.card := calc
    F.card ≤ 5 * L ^ 8400 := hF
    _ < L * L ^ 8400 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hpos _)
    _ = L ^ 8401 := by rw [← pow_succ']
    _ ≤ L ^ 9700 := by apply pow_le_pow_right₀ hpos; decide
    _ ≤ S.card := hS
  obtain ⟨z, hz, hzF⟩ := exists_mem_notMem_of_card_lt_card hsmall
  simp only [F, mem_union, mem_neighborFinset, not_or] at hzF
  have hzR := hSR hz
  refine ⟨z, hz, ⟨hSD hz, hzR, hzF.1.1.2, hzF.1.2, ?_⟩, hzF.2⟩
  exact lt_of_not_ge fun h ↦ hzF.1.1.1 (mem_filter.mpr ⟨hzR, h⟩)

omit [Fintype V] in
private lemma fresh_cons {G used : SimpleGraph V} {u v w : V} {p : G.Walk v w}
    (a : G.Adj u v) (hf : ¬ used.Adj u v) (hp : Disjoint p.edgeSet used.edgeSet) :
    Disjoint (p.cons a).edgeSet used.edgeSet := by
  rw [Walk.edgeSet_cons, Set.disjoint_insert_left]
  exact ⟨hf, hp⟩

/-- The suffix from an admissible vertex to the root. The depth bound on its
support is what lets us prepend the next edge without repeating a vertex. -/
private lemma descend {G used : SimpleGraph V} {L : ℕ} {D R Q : Finset V} {x : V}
    (h : Layers G L D x) (hx : x ∉ R)
    (step : ∀ v, Usable used L D R Q x v → 1 < h.dep v →
      ∃ z, Usable used L D R Q x z ∧ h.dep z < h.dep v ∧ G.Adj v z ∧ ¬ used.Adj v z)
    (r : V) (hr : Usable used L D R Q x r) :
    ∃ p : G.Walk r x, p.IsPath ∧ 0 < p.length ∧ p.length ≤ h.dep r ∧
      (∀ z ∈ p.support, z ≠ x → Usable used L D R Q x z ∧ h.dep z ≤ h.dep r) ∧
      Disjoint p.edgeSet used.edgeSet := by
  induction r using (measure h.dep).wf.induction with | _ r ih
  have hrx : r ≠ x := fun heq ↦ hx (heq ▸ hr.inR)
  have hpos := h.pos r hr.inD hrx
  by_cases h1 : h.dep r = 1
  · let a := h.first r hr.inD h1
    refine ⟨a.toWalk, a.isPath_toWalk, by rw [a.length_toWalk]; decide,
      by rw [a.length_toWalk, h1], ?_, fresh_cons a (fun ha ↦ hr.rootFresh ha.symm) (by simp)⟩
    intro z hz hzx
    obtain rfl : z = r := by simpa [Adj.support_toWalk, hzx] using hz
    exact ⟨hr, le_rfl⟩
  · obtain ⟨s, hs, hsr, a, hf⟩ := step r hr (by omega)
    obtain ⟨q, hq, _, hlen, hsupp, hdisj⟩ := ih s hsr hs
    have hnew : r ∉ q.support := fun hm ↦ (not_le_of_gt hsr) (hsupp r hm hrx).2
    refine ⟨q.cons a, hq.cons hnew, Nat.succ_pos _, Nat.succ_le_of_lt (hlen.trans_lt hsr),
      ?_, fresh_cons a hf hdisj⟩
    intro z hz hzx
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hr, le_rfl⟩
    · obtain ⟨hzU, hd⟩ := hsupp z hz hzx
      exact ⟨hzU, hd.trans hsr.le⟩

omit [Fintype V] in
private lemma mem_layerSet {G : SimpleGraph V} {D : Finset V} {dep : V → ℕ} {v z : V} :
    z ∈ layerSet G D dep v ↔ z ∈ D ∧ dep z < dep v ∧ G.Adj v z := mem_filter

/-- A reservoir hitting every neighborhood and every required descending
layer in `L ^ 9700` vertices gives the router of `BlockSpec`. No size bound
on the ambient vertex set, disjointness from `Q` at the endpoints, or
containment of the used graph in `G` is needed. -/
theorem router_of_layers (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {L : ℕ} (hL : 10 ≤ L) {D R : Finset V}
    (layers : (x : V) → x ∈ D → Layers G L D x)
    (neighbors : ∀ y ∈ D, L ^ 9700 ≤ (D.filter (G.Adj y) ∩ R).card)
    (lower : ∀ x (hx : x ∈ D) y, y ∈ D → 1 < (layers x hx).dep y →
      L ^ 9700 ≤ (layerSet G D (layers x hx).dep y ∩ R).card) : Router G L D R := by
  intro x y hx hy hxR hyR hxy used Q he hux huy hQ
  let h := layers x hx
  have pick (v : V) (hv : used.degree v ≤ L ^ 8400) (T : Finset V) (hT : T ⊆ D)
      (ht : L ^ 9700 ≤ (T ∩ R).card) : ∃ z ∈ T, Usable used L D R Q x z ∧ ¬ used.Adj v z := by
    obtain ⟨z, hz, hU, hf⟩ := pick_usable used hL he hux hv hQ (T ∩ R)
      (inter_subset_left.trans hT) inter_subset_right ht
    exact ⟨z, (mem_inter.mp hz).1, hU, hf⟩
  have step (v : V) (hU : Usable used L D R Q x v) (hd : 1 < h.dep v) :
      ∃ z, Usable used L D R Q x z ∧ h.dep z < h.dep v ∧ G.Adj v z ∧ ¬ used.Adj v z := by
    obtain ⟨z, hz, hzU, hf⟩ := pick v hU.low.le (layerSet G D h.dep v)
      (fun _ hz ↦ (mem_layerSet.mp hz).1) (lower x hx v hU.inD hd)
    obtain ⟨_, hlt, ha⟩ := mem_layerSet.mp hz
    exact ⟨z, hzU, hlt, ha, hf⟩
  have hydeg : used.degree y ≤ L ^ 8400 := huy.trans (by
    apply pow_le_pow_right₀ (by omega : 0 < L); decide)
  obtain ⟨r, hrN, hr, hf⟩ := pick y hydeg (D.filter (G.Adj y)) (filter_subset _ _) (neighbors y hy)
  have a : G.Adj y r := (mem_filter.mp hrN).2
  obtain ⟨q, hq, hpos, hlen, hsupp, hdisj⟩ := descend h hxR step r hr
  have hnew : y ∉ q.support := fun hm ↦ hyR (hsupp y hm hxy.symm).1.inR
  refine ⟨(q.cons a).reverse, (hq.cons hnew).reverse, ?_, ?_, ?_, ?_⟩
  · rw [Walk.length_reverse, Walk.length_cons]
    exact Nat.succ_le_succ hpos
  · rw [Walk.length_reverse, Walk.length_cons]
    exact (Nat.succ_le_succ (hlen.trans (h.bound r hr.inD))).trans
      (pow_lt_pow_right₀ (by omega : 1 < L) (by decide : 90 < 100))
  · intro z hz hzx hzy
    have hzq : z ∈ q.support := by
      simpa only [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons,
        hzy, false_or] using hz
    have hU := (hsupp z hzq hzx).1
    exact ⟨hU.inD, hU.inR, hU.notQ⟩
  · rw [Walk.edgeSet_reverse]
    exact fresh_cons a hf hdisj

/-- The same routing criterion with the certificate existentially quantified
at each root and both populations counted directly inside `R ∩ D`. The
classical instances are fixed, so only `[Fintype V]` is needed. -/
theorem router_of_layer_certificates (G : SimpleGraph V) {L : ℕ} (hL : 10 ≤ L) {D R : Finset V}
    (neighbors : ∀ y ∈ D, L ^ 9700 ≤ (R ∩ D ∩ G.neighborFinset y).card)
    (cert : ∀ x ∈ D, ∃ h : Layers G L D x, ∀ y ∈ D, 1 < h.dep y →
      L ^ 9700 ≤ ((R ∩ D).filter fun z ↦ h.dep z < h.dep y ∧ G.Adj y z).card) :
    Router G L D R := by
  choose layers lower using cert
  apply router_of_layers G hL layers
  · intro y hy
    refine (neighbors y hy).trans (card_le_card fun z hz ↦ ?_)
    simpa only [mem_inter, mem_neighborFinset, mem_filter, and_assoc, and_left_comm, and_comm]
      using hz
  · intro x hx y hy hd
    refine (lower x hx y hy hd).trans (card_le_card fun z hz ↦ ?_)
    simpa only [mem_inter, mem_filter, mem_layerSet, and_assoc, and_left_comm, and_comm] using hz

end Erdos184.Blocks
