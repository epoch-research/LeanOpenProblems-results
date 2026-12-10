import Submission.AbsDefs
import Submission.ConnectorBalls

/-!
# Short connectors in a cut-expanding cluster

`Erdos184Aux.exists_connectorDeck` gives a deterministic polynomial list of tests. For
any set thin on those tests, two descents from the intersection of the final balls join
the requested terminals. Loop erasure only removes vertices and edges of the joined walk.
-/

namespace Erdos184Aux

open Finset SimpleGraph

namespace ConnectorProof

variable {V : Type*} [DecidableEq V]

/-- A large test still has a witness after deleting the thin set and any `q^66` bans. -/
private theorem pick_from_test {q : ℕ} (hq : 32 ≤ q) {A T B : Finset V} {L : Finset (Finset V)}
    (hThin : ThinOn q A L) (hT : T ∈ L) (hsize : q ^ 78 ≤ T.card) (hB : B.card ≤ q ^ 66) :
    ∃ z ∈ T, z ∉ A ∧ z ∉ B := by
  have hpos : 0 < q := by omega
  have ht : q ^ 10 ≤ T.card := (Nat.pow_le_pow_right hpos (by decide : 10 ≤ 78)).trans hsize
  have h := (hThin T hT).resolve_left (not_lt.mpr ht)
  have hsplit := card_sdiff_add_card_inter T A
  rw [inter_comm T A] at hsplit
  have hpow : 2 * q ^ 66 < q ^ 78 := calc
    _ < q * q ^ 66 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hpos)
    _ = q ^ 67 := (pow_succ' q 66).symm
    _ ≤ _ := Nat.pow_le_pow_right hpos (by decide)
  obtain ⟨z, hz, hzb⟩ := exists_mem_notMem_of_card_lt_card (by omega : B.card < (T \ A).card)
  exact ⟨z, (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2, hzb⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Descend to a center, given a good predecessor for each good newly adjoined vertex.
`P` and `E` record the same vertex and edge requirements on both halves of a route. -/
private theorem descend {q : ℕ} {C : Finset V} {r : V} (Good P : V → Prop) (E : Sym2 V → Prop)
    (hr : P r) (hP : ∀ z ∈ C, Good z → P z)
    (hbase : ∀ z, Good z → z ≠ r ∧ E s(z, r))
    (hstep : ∀ i < depth q, ∀ z ∈ fresh G q C (ball G q C r i), Good z →
      ∃ u ∈ nbrs G (ball G q C r i) z, Good u ∧ E s(z, u))
    (i : ℕ) : i ≤ depth q → ∀ z ∈ ball G q C r i, Good z →
      ∃ p : G.Walk z r, p.length ≤ i + 1 ∧ (∀ a ∈ p.support, P a) ∧ (∀ e ∈ p.edges, E e) := by
  induction i with
  | zero =>
    intro _ z hz hg
    obtain ⟨hzc, hnear⟩ := mem_filter.mp hz
    obtain ⟨hne, hedge⟩ := hbase z hg
    have hadj : G.Adj z r := (hnear.resolve_left hne).symm
    refine ⟨hadj.toWalk, by simp, ?_, ?_⟩
    · simp [hP z hzc hg, hr]
    · simp [hedge]
  | succ i ih =>
    intro hi z hz hg
    rcases mem_union.mp hz with hold | hnew
    · obtain ⟨p, hp, hv, he⟩ := ih (by omega) z hold hg
      exact ⟨p, by omega, hv, he⟩
    · obtain ⟨u, hu, hgu, hezu⟩ := hstep i (by omega) z hnew hg
      obtain ⟨hub, hzu⟩ := mem_filter.mp hu
      obtain ⟨p, hp, hv, he⟩ := ih (by omega) u hub hgu
      have hzc := (mem_sdiff.mp (mem_filter.mp hnew).1).1
      refine ⟨p.cons hzu, by rw [Walk.length_cons]; omega, ?_, ?_⟩
      · simpa only [Walk.support_cons, List.forall_mem_cons] using And.intro (hP z hzc hg) hv
      · simpa only [Walk.edges_cons, List.forall_mem_cons] using And.intro hezu he

variable [Fintype V]

/-- The fixed deck works for every thin set, even with additional forbidden vertices and edges
specified after the thin set is known. -/
theorem connector_of_thin {q : ℕ} (hq : 32 ≤ q) {C A : Finset V}
    (hc₀ : q ^ 98 ≤ C.card) (hc₁ : C.card ≤ q ^ 101) (hexp : HasCutExpansion G (q ^ 90) C)
    (hThin : ThinOn q A (deck G q C)) : Connector G q A C := by
  classical
  intro x y hx hy _ F hF J hJ
  -- Ban the terminals and all their already used neighbors, so the final edge is safe.
  let B := insert x (insert y (F ∪ (J.neighborFinset x ∪ J.neighborFinset y)))
  let Good := fun z ↦ z ∉ A ∧ z ∉ B
  let P := fun z ↦ z ∈ C ∧ (z = x ∨ z = y ∨ z ∉ A ∧ z ∉ F)
  let E := fun e ↦ e ∉ J.edgeSet ∧ e ≠ s(x, y)
  have unbanned (z : V) : z ∉ B ↔
      z ≠ x ∧ z ≠ y ∧ z ∉ F ∧ ¬ J.Adj x z ∧ ¬ J.Adj y z := by simp [B, not_or]
  have hB : B.card ≤ q ^ 65 + 2 * q ^ 62 + 2 := by
    have h₁ := card_union_le (J.neighborFinset x) (J.neighborFinset y)
    have h₂ := card_union_le F (J.neighborFinset x ∪ J.neighborFinset y)
    have h₃ := card_insert_le y (F ∪ (J.neighborFinset x ∪ J.neighborFinset y))
    have h₄ := card_insert_le x (insert y (F ∪ (J.neighborFinset x ∪ J.neighborFinset y)))
    change B.card ≤ _ at h₄
    rw [J.card_neighborFinset_eq_degree, J.card_neighborFinset_eq_degree] at h₁
    have := hJ x
    have := hJ y
    omega
  -- At an intermediate vertex `v`, avoid its used incident edges as well.
  have ban_budget (v : V) : (B ∪ J.neighborFinset v).card ≤ q ^ 66 := by
    have h := card_union_le B (J.neighborFinset v)
    rw [J.card_neighborFinset_eq_degree] at h
    have := hJ v
    have hpos : 0 < q := by omega
    have := Nat.pow_pos (n := 65) hpos
    have := Nat.pow_le_pow_right hpos (by decide : 62 ≤ 65)
    have := Nat.mul_le_mul_right (q ^ 65) hq
    rw [pow_succ' q 65]
    omega
  have pick (T : Finset V) (hT : T ∈ deck G q C) (hsize : q ^ 78 ≤ T.card) (v : V) :
      ∃ u ∈ T, Good u ∧ ¬ J.Adj v u := by
    obtain ⟨u, hu, hua, hub⟩ := pick_from_test hq hThin hT hsize (ban_budget v)
    refine ⟨u, hu, ⟨hua, fun h ↦ hub (mem_union_left _ h)⟩, fun h ↦ ?_⟩
    exact hub (mem_union_right _ ((J.mem_neighborFinset v u).mpr h))
  have not_direct {z u : V} (hg : Good z) : s(z, u) ≠ s(x, y) := by
    obtain ⟨hnx, hny, _⟩ := (unbanned z).mp hg.2
    exact fun he ↦ (Sym2.eq_iff.mp he).elim (fun h ↦ hnx h.1) (fun h ↦ hny h.1)
  have route (r : V) (hrC : r ∈ C) (hr : r = x ∨ r = y) (z : V)
      (hz : z ∈ ball G q C r (depth q)) (hg : Good z) :
      ∃ p : G.Walk z r, p.length ≤ depth q + 1 ∧
        (∀ a ∈ p.support, P a) ∧ (∀ e ∈ p.edges, E e) := by
    refine descend G Good P E ⟨hrC, hr.imp_right Or.inl⟩ ?_ ?_ ?_ (depth q) le_rfl z hz hg
    · intro a ha hga
      exact ⟨ha, Or.inr (Or.inr ⟨hga.1, ((unbanned a).mp hga.2).2.2.1⟩)⟩
    · intro a hga
      obtain ⟨hnx, hny, _, hjx, hjy⟩ := (unbanned a).mp hga.2
      rcases hr with rfl | rfl
      · exact ⟨hnx, fun he ↦ hjx (J.mem_edgeSet.mp he).symm, not_direct hga⟩
      · exact ⟨hny, fun he ↦ hjy (J.mem_edgeSet.mp he).symm, not_direct hga⟩
    · intro i hi a ha hga
      obtain ⟨ha', hsize⟩ := mem_filter.mp ha
      obtain ⟨u, hu, hgu, hju⟩ := pick _ (nbrs_mem_deck G hi hrC (mem_sdiff.mp ha').1) hsize a
      exact ⟨u, hu, hgu, fun he ↦ hju (J.mem_edgeSet.mp he), not_direct hga⟩
  obtain ⟨z, hz, hg, _⟩ := pick _ (meeting_mem_deck G hx hy)
    (meeting_large G hq hc₀ hc₁ hexp hx hy) x
  obtain ⟨px, hlx, hvx, hex⟩ := route x hx (Or.inl rfl) z (mem_inter.mp hz).1 hg
  obtain ⟨py, hly, hvy, hey⟩ := route y hy (Or.inr rfl) z (mem_inter.mp hz).2 hg
  let w := px.reverse.append py
  have hver (a : V) (ha : a ∈ w.bypass.support) : P a := by
    have hw := w.support_bypass_subset_support ha
    rcases (Walk.mem_support_append_iff ..).mp hw with h | h
    · exact hvx a (by simpa only [Walk.support_reverse, List.mem_reverse] using h)
    · exact hvy a h
  have hed (e : Sym2 V) (he : e ∈ w.bypass.edges) : E e := by
    have hw := w.edges_bypass_subset_edges he
    simp only [w, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hw
    exact hw.elim (hex e) (hey e)
  refine ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans ?_,
    fun a ha ↦ (hver a ha).1, fun a ha ↦ (hver a ha).2,
    Set.disjoint_left.mpr (fun _ he ↦ (hed _ he).1), fun he ↦ (hed _ he).2 rfl⟩
  simp only [w, Walk.length_append, Walk.length_reverse]
  have := length_budget hq
  omega

end ConnectorProof

/-- Explicit-threshold form: the cluster alone determines a deck of at most `q^1000`
tests that certifies `Connector` for every sample passing all the tests. -/
theorem exists_connectorDeck_of_32_le {q : ℕ} (hq : 32 ≤ q) {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hc₀ : q ^ 98 ≤ C.card) (hc₁ : C.card ≤ q ^ 101) (hexp : HasCutExpansion G (q ^ 90) C) :
    ∃ L : Finset (Finset V), L.card ≤ q ^ 1000 ∧ ∀ A, ThinOn q A L → Connector G q A C :=
  ⟨ConnectorProof.deck G q C, ConnectorProof.deck_card G hq C hc₁,
    fun _ h ↦ ConnectorProof.connector_of_thin G hq hc₀ hc₁ hexp h⟩

universe u

/-- An absolute threshold for robust short paths in a cut-expanding cluster. There is no
bound on the order of the ambient graph, and the deck is fixed before `A` is specified. -/
theorem exists_connectorDeck :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V),
      q ^ 98 ≤ C.card → C.card ≤ q ^ 101 → HasCutExpansion G (q ^ 90) C →
        ∃ L : Finset (Finset V), L.card ≤ q ^ 1000 ∧ ∀ A, ThinOn q A L → Connector G q A C :=
  ⟨32, fun _ hq _ _ _ G _ C ↦ exists_connectorDeck_of_32_le hq G C⟩

end Erdos184Aux
