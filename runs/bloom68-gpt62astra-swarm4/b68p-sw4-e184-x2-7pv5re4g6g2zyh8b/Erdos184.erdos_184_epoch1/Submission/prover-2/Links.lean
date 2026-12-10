import Submission.AbsDefs

/-!
# Routing many requests with a robust connector

The used graph is the union of the paths routed so far. Once its degree at a vertex
reaches `q ^ 60`, the connector must avoid that vertex internally. From then on its
degree can grow only by charging endpoint occurrences.
-/

open SimpleGraph Finset

namespace Erdos184Aux

namespace LinksProof

variable {V : Type*} [DecidableEq V]

/-- Both endpoints count, even for a request from a vertex to itself. -/
private def charge (x y v : V) : ℕ := (if x = v then 1 else 0) + (if y = v then 1 else 0)

private def load {k : ℕ} (x y : Fin k → V) (v : V) : ℕ := ∑ i, charge (x i) (y i) v

private theorem load_eq {k : ℕ} (x y : Fin k → V) (v : V) :
    load x y v = (univ.filter (fun i ↦ x i = v)).card + (univ.filter (fun i ↦ y i = v)).card := by
  simp [load, charge, sum_add_distrib]

private theorem load_succ {k : ℕ} (x y : Fin (k + 1) → V) (v : V) :
    load x y v = charge (x 0) (y 0) v + load (x ∘ Fin.succ) (y ∘ Fin.succ) v :=
  Fin.sum_univ_succ _

variable [Fintype V] {G : SimpleGraph V}

open scoped Classical in
private noncomputable def saturated (q : ℕ) (J : SimpleGraph V) : Finset V :=
  univ.filter (fun v ↦ q ^ 60 ≤ J.degree v)

omit [DecidableEq V] in
open scoped Classical in
/-- The degree sum bounds the number of vertices at which the internal-vertex budget is spent. -/
private theorem saturated_card {q k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q ^ 102) (J : SimpleGraph V)
    (hJ : J.edgeFinset.card ≤ k * q ^ 12) : (saturated q J).card ≤ q ^ 65 := by
  classical
  have hpos : 0 < q := by omega
  have hedges : J.edgeFinset.card ≤ q ^ 114 :=
    hJ.trans ((Nat.mul_le_mul_right _ hk).trans_eq (pow_add q 102 12).symm)
  let F := saturated q J
  have hprod : F.card * q ^ 60 ≤ 2 * q ^ 54 * q ^ 60 := calc
    F.card * q ^ 60 = ∑ _v ∈ F, q ^ 60 := by simp
    _ ≤ ∑ v ∈ F, J.degree v := sum_le_sum fun _ hv ↦ (mem_filter.mp hv).2
    _ ≤ ∑ v, J.degree v := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * J.edgeFinset.card := J.sum_degrees_eq_twice_card_edges
    _ ≤ 2 * q ^ 114 := Nat.mul_le_mul_left _ hedges
    _ = 2 * q ^ 54 * q ^ 60 := by rw [mul_assoc, ← pow_add]
  calc
    F.card ≤ 2 * q ^ 54 := Nat.le_of_mul_le_mul_right hprod (pow_pos hpos _)
    _ ≤ q * q ^ 54 := Nat.mul_le_mul_right _ hq
    _ = q ^ 55 := (pow_succ' q 54).symm
    _ ≤ q ^ 65 := Nat.pow_le_pow_right hpos (by decide)

private theorem degree_budget {q : ℕ} (hq : 2 ≤ q) : q ^ 60 + 2 + q ^ 45 ≤ q ^ 62 := by
  have hpos : 0 < q := by omega
  have hsmall := Nat.pow_le_pow_right hpos (by decide : 45 ≤ 60)
  have hbig := Nat.pow_le_pow_right hpos (by decide : 1 ≤ 60)
  rw [pow_one] at hbig
  have hsq : 4 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  calc
    _ ≤ 4 * q ^ 60 := by omega
    _ ≤ q ^ 2 * q ^ 60 := Nat.mul_le_mul_right _ hsq
    _ = q ^ 62 := (pow_add q 2 60).symm

open scoped Classical in
/-- The only edges added by a route are its walk edges, of which there are at most its length. -/
private theorem walk_card {x y : V} (p : G.Walk x y) :
    p.toSubgraph.spanningCoe.edgeFinset.card ≤ p.length := by
  classical
  have h : p.toSubgraph.spanningCoe.edgeFinset = p.edges.toFinset := by
    apply Finset.coe_injective
    rw [coe_edgeFinset, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph, p.coe_edges_toFinset]
  rw [h, ← p.length_edges]
  exact List.toFinset_card_le _

open scoped Classical in
/-- A path contributes zero off its support, at most one at an endpoint, and two internally. -/
private theorem walk_degree {x y : V} {p : G.Walk x y} (hp : p.IsPath) (v : V) :
    p.toSubgraph.spanningCoe.degree v ≤
      if v ∈ p.support then (if v = x ∨ v = y then 1 else 2) else 0 := by
  classical
  rw [Subgraph.degree_spanningCoe]
  by_cases hs : v ∈ p.support
  · rw [if_pos hs, Subgraph.degree, ← Nat.card_eq_fintype_card]
    change (p.toSubgraph.neighborSet v).ncard ≤ _
    by_cases hn : p.Nil
    · cases hn
      simp
    split
    next he =>
      rcases he with rfl | rfl
      · simp [hp.neighborSet_toSubgraph_startpoint hn]
      · simp [hp.neighborSet_toSubgraph_endpoint hn]
    next he =>
      obtain ⟨n, hv, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hs
      have hn₀ : n ≠ 0 := by
        rintro rfl
        exact he (Or.inl (by simpa using hv.symm))
      have hnl : n ≠ p.length := by
        rintro rfl
        exact he (Or.inr (by simpa using hv.symm))
      rw [← hv, hp.ncard_neighborSet_toSubgraph_internal_eq_two hn₀ (lt_of_le_of_ne hle hnl)]
  · rw [if_neg hs, Subgraph.degree_of_notMem_verts (mt p.mem_verts_toSubgraph.mp hs)]

open scoped Classical in
/-- Adding an edge-disjoint path preserves the degree invariant: saturated vertices can
only be used as endpoints, and all other internal vertices start below the threshold. -/
private theorem extend_degree {q : ℕ} {x y : V} {J : SimpleGraph V} {p : G.Walk x y}
    (hp : p.IsPath) (hdj : Disjoint p.edgeSet J.edgeSet)
    (havoid : ∀ v ∈ p.support, v = x ∨ v = y ∨ v ∉ saturated q J)
    (usedLoad : V → ℕ) (hprev : ∀ v, J.degree v ≤ q ^ 60 + 2 + usedLoad v) (v : V) :
    (J ⊔ p.toSubgraph.spanningCoe).degree v ≤ q ^ 60 + 2 + (charge x y v + usedLoad v) := by
  classical
  have hd : Disjoint J p.toSubgraph.spanningCoe := disjoint_edgeSet.mp (by
    simpa only [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph] using hdj.symm)
  rw [← card_neighborFinset_eq_degree, neighborFinset_sup_of_disjoint _ hd,
    card_disjUnion, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  have hdeg := walk_degree hp v
  have hold := hprev v
  by_cases hs : v ∈ p.support
  · rw [if_pos hs] at hdeg
    by_cases he : v = x ∨ v = y
    · rw [if_pos he] at hdeg
      have hcost : 1 ≤ charge x y v := by rcases he with rfl | rfl <;> simp [charge]
      omega
    · rw [if_neg he] at hdeg
      have hvF := ((havoid v hs).resolve_left (fun h ↦ he (Or.inl h))).resolve_left
        (fun h ↦ he (Or.inr h))
      have hlt : J.degree v < q ^ 60 := by simpa [saturated] using hvF
      omega
  · rw [if_neg hs] at hdeg
    omega

/-- The individual-walk conditions in `Links`. -/
private def Valid (A C : Finset V) {x y : V} (p : G.Walk x y) : Prop :=
  p.IsPath ∧ (∀ v ∈ p.support, v ∈ C) ∧ (∀ v ∈ p.support, v = x ∨ v = y ∨ v ∉ A) ∧
    s(x, y) ∉ p.edgeSet

open scoped Classical in
/-- Extend the one-pair connector to allow coinciding endpoints, using no edges in that case. -/
private theorem route_one {q : ℕ} {A C : Finset V} (hc : Connector G q A C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (J : SimpleGraph V) (hF : (saturated q J).card ≤ q ^ 65)
    (hJ : ∀ v, J.degree v ≤ q ^ 62) :
    ∃ p : G.Walk x y, Valid A C p ∧ p.length ≤ q ^ 12 ∧
      (∀ v ∈ p.support, v = x ∨ v = y ∨ v ∉ saturated q J) ∧ Disjoint p.edgeSet J.edgeSet := by
  by_cases h : x = y
  · subst y
    exact ⟨.nil, ⟨Walk.IsPath.nil, by simp [hx], by simp, by simp⟩, by simp, by simp, by simp⟩
  · obtain ⟨p, hp, hlen, hC, hav, hdj, he⟩ := hc x y hx hy h _ hF J hJ
    exact ⟨p, ⟨hp, hC, fun v hv ↦ (hav v hv).imp_right (Or.imp_right And.left), he⟩,
      hlen, fun v hv ↦ (hav v hv).imp_right (Or.imp_right And.right), hdj⟩

open scoped Classical in
/-- The inductive state. In addition to a linking, keep the used graph with its two budgets. -/
private structure Routing (G : SimpleGraph V) (q : ℕ) (A C : Finset V) {k : ℕ}
    (x y : Fin k → V) where
  used : SimpleGraph V
  walk : ∀ i, G.Walk (x i) (y i)
  valid : ∀ i, Valid A C (walk i)
  disj : Pairwise fun i j ↦ Disjoint (walk i).edgeSet (walk j).edgeSet
  cover : ∀ i, (walk i).edgeSet ⊆ used.edgeSet
  edges : used.edgeFinset.card ≤ k * q ^ 12
  deg : ∀ v, used.degree v ≤ q ^ 60 + 2 + load x y v

/-- Route the tail first, then prepend a single path avoiding all its used edges. -/
private theorem route {q : ℕ} {A C : Finset V} (hq : 2 ≤ q) (hc : Connector G q A C)
    (k : ℕ) : k ≤ q ^ 102 → ∀ (x y : Fin k → V), (∀ i, x i ∈ C ∧ y i ∈ C) →
      (∀ v, load x y v ≤ q ^ 45) → Nonempty (Routing G q A C x y) := by
  classical
  induction k with
  | zero =>
    intro _ x y _ _
    exact ⟨{
      used := ⊥
      walk i := i.elim0
      valid i := i.elim0
      disj := fun {i} ↦ i.elim0
      cover i := i.elim0
      edges := by simp
      deg _ := by simp [degree] }⟩
  | succ k ih =>
    intro hk x y hmem hl
    have hk' : k ≤ q ^ 102 := (Nat.le_succ k).trans hk
    have hl' (v : V) : load (x ∘ Fin.succ) (y ∘ Fin.succ) v ≤ q ^ 45 := by
      have h := hl v
      rw [load_succ] at h
      omega
    obtain ⟨R⟩ := ih hk' (x ∘ Fin.succ) (y ∘ Fin.succ) (fun i ↦ hmem i.succ) hl'
    have hJ (v : V) : R.used.degree v ≤ q ^ 62 :=
      (R.deg v).trans ((Nat.add_le_add_left (hl' v) _).trans (degree_budget hq))
    obtain ⟨p, hp, hlen, hav, hdj⟩ := route_one hc (hmem 0).1 (hmem 0).2 R.used
      (saturated_card hq hk' R.used R.edges) hJ
    refine ⟨{
      used := R.used ⊔ p.toSubgraph.spanningCoe
      walk := Fin.cons (α := fun i ↦ G.Walk (x i) (y i)) p R.walk
      valid := ?_, disj := ?_, cover := ?_, edges := ?_, deg := ?_ }⟩
    · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact ⟨hp, R.valid⟩
    · simp only [pairwise_fin_succ_iff, Fin.cons_zero, Fin.cons_succ]
      exact ⟨fun i ↦ (hdj.mono_right (R.cover i)).symm, fun i ↦ hdj.mono_right (R.cover i), R.disj⟩
    · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, edgeSet_sup,
        Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
      exact ⟨Set.subset_union_right, fun i ↦ (R.cover i).trans Set.subset_union_left⟩
    · have h : (R.used ⊔ p.toSubgraph.spanningCoe).edgeFinset.card ≤ (k + 1) * q ^ 12 := by
        rw [edgeFinset_sup, Nat.succ_mul]
        exact (card_union_le ..).trans (Nat.add_le_add R.edges ((walk_card p).trans hlen))
      convert! h using 3
    · intro v
      rw [load_succ]
      convert! extend_degree hp.1 hdj hav _ R.deg v using 2

end LinksProof

/-- Explicit-threshold form of `connector_implies_links`. -/
theorem connector_implies_links_of_two_le {q : ℕ} (hq : 2 ≤ q) {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (A C : Finset V) (hc : Connector G q A C) :
    Links G q A C := by
  intro k hk x y hmem hl
  obtain ⟨R⟩ := LinksProof.route hq hc k hk x y hmem
    (fun v ↦ (LinksProof.load_eq x y v).le.trans (hl v))
  exact ⟨R.walk, R.valid, R.disj⟩

universe u

/-- A robust short-path connector handles all linking requests for `q` at or above an
absolute threshold independent of both the graph and the sets. -/
theorem connector_implies_links :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (A C : Finset V), Connector G q A C → Links G q A C :=
  ⟨2, fun _ hq _ _ _ G A C ↦ connector_implies_links_of_two_le hq G A C⟩

end Erdos184Aux
