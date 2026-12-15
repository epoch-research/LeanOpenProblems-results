import Submission.Compactness
import Submission.Helly
import Submission.CoreStrata

/-!
# Main Counterexample Function and 4-Colorability Theorem for Erdős Problem 74

This file defines an explicit slowly growing function `erdos74CounterFn : ℕ → ℕ` with
`Tendsto erdos74CounterFn atTop atTop`, and proves that EVERY graph `G` (finite or infinite,
in any universe `u`) whose finite subgraphs `A` can each be made bipartite by deleting at most
`erdos74CounterFn A.verts.ncard` edges is 4-colorable (`G.Colorable 4`).
-/

namespace Erdos74Proof

open Filter SimpleGraph

universe u

/- ### Explicit Growth Sequences -/

/-- Size bound `M(m) = (m + 1)^2` for the vertex support of the first `m` edge layers. -/
def strataM (m : ℕ) : ℕ := (m + 1) ^ 2

/-- Odd-girth scale `D(m) = M(m + 1) * Δ(m + 2) + 2`. -/
def strataD (m : ℕ) : ℕ := strataM (m + 1) * strataDelta (m + 2) + 2

/-- Strictly increasing thresholds `T(m)` separating levels of the counterexample function. -/
def thresholdT : ℕ → ℕ
  | 0 => 0
  | m + 1 => thresholdT m + hellyBound (strataD m) m + 1

private lemma thresholdT_lt_succ (m : ℕ) : thresholdT m < thresholdT (m + 1) := by
  simp only [thresholdT]
  omega

private lemma thresholdT_mono : Monotone thresholdT :=
  monotone_nat_of_le_succ (fun m => le_of_lt (thresholdT_lt_succ m))

private lemma self_le_thresholdT : ∀ m : ℕ, m ≤ thresholdT m
  | 0 => le_rfl
  | m + 1 => by
      have ih := self_le_thresholdT m
      have hlt := thresholdT_lt_succ m
      omega

private lemma exists_lt_thresholdT (n : ℕ) : ∃ m : ℕ, n < thresholdT (m + 1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (self_le_thresholdT (n + 1))⟩

/-- The slowly growing counterexample function `f : ℕ → ℕ` witnessing the disproof of
Erdős Problem 74. -/
noncomputable def erdos74CounterFn (n : ℕ) : ℕ :=
  Nat.find (exists_lt_thresholdT n)

/-- `erdos74CounterFn n → ∞` as `n → ∞`. -/
theorem tendsto_erdos74CounterFn :
    Tendsto erdos74CounterFn atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨thresholdT M, fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have hspec : n < thresholdT (erdos74CounterFn n + 1) :=
    Nat.find_spec (exists_lt_thresholdT n)
  have hle : thresholdT (erdos74CounterFn n + 1) ≤ thresholdT M :=
    thresholdT_mono (by omega)
  omega

/-- If `n ≤ hellyBound (strataD m) m`, then `erdos74CounterFn n ≤ m`. -/
lemma erdos74CounterFn_le {n m : ℕ} (h : n ≤ hellyBound (strataD m) m) :
    erdos74CounterFn n ≤ m := by
  refine Nat.find_min' (exists_lt_thresholdT n) ?_
  simp only [thresholdT]
  omega

private lemma self_le_strataD (m : ℕ) : m ≤ strataD m := by
  have hpow : ∀ k : ℕ, k ≤ 3 ^ k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      rw [pow_succ]
      have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      omega
  have h1 : m + 2 ≤ strataDelta (m + 2) := hpow (m + 2)
  have hM : 1 ≤ strataM (m + 1) := by
    simp only [strataM]
    nlinarith
  have hmul : strataDelta (m + 2) ≤ strataM (m + 1) * strataDelta (m + 2) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [strataD]
  omega

/- ### Vertex Support of a Finite Edge Set -/

private def sym2Verts {V : Type u} [DecidableEq V] (e : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun x y => {x, y}, fun x y => by ext z; simp [or_comm]⟩ e

private lemma card_sym2Verts_le {V : Type u} [DecidableEq V] (e : Sym2 V) :
    (sym2Verts e).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    simpa [sym2Verts] using Finset.card_insert_le x ({y} : Finset V)

private lemma mem_sym2Verts_mk {V : Type u} [DecidableEq V] (x y : V) :
    x ∈ sym2Verts s(x, y) ∧ y ∈ sym2Verts s(x, y) := by
  simp [sym2Verts]

private def edgeVerts {V : Type u} [DecidableEq V] (E : Finset (Sym2 V)) : Finset V :=
  E.biUnion sym2Verts

private lemma card_edgeVerts_le {V : Type u} [DecidableEq V] (E : Finset (Sym2 V)) :
    (edgeVerts E).card ≤ 2 * E.card := by
  calc (edgeVerts E).card
      ≤ ∑ e ∈ E, (sym2Verts e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum (fun e _ => card_sym2Verts_le e)
    _ = 2 * E.card := by simp [mul_comm]

private lemma mem_edgeVerts_of_mem {V : Type u} [DecidableEq V] {E : Finset (Sym2 V)}
    {x y : V} (h : s(x, y) ∈ E) :
    x ∈ edgeVerts E ∧ y ∈ edgeVerts E := by
  have ⟨hx, hy⟩ := mem_sym2Verts_mk x y
  exact ⟨Finset.mem_biUnion.mpr ⟨s(x, y), h, hx⟩, Finset.mem_biUnion.mpr ⟨s(x, y), h, hy⟩⟩

private lemma two_mul_sum_range_le (m : ℕ) :
    2 * (∑ j ∈ Finset.range (m + 1), j) ≤ strataM m := by
  have hsum : 2 * (∑ j ∈ Finset.range (m + 1), j) = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [hsum, strataM]
  nlinarith

/- ### Finite 4-Colorability Theorem -/

/-- Any finite graph whose subgraphs `A` can each be made bipartite by deleting at most
`erdos74CounterFn A.verts.ncard` edges is 4-colorable. -/
theorem finite_colorable_four {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hLocal : ∀ A : G.Subgraph,
      ∃ E : Finset (Sym2 V), E.card ≤ erdos74CounterFn A.verts.ncard ∧
        (A.deleteEdges (E : Set (Sym2 V))).coe.Colorable 2) :
    G.Colorable 4 := by
  classical
  -- Step 1: Helly / Transversal Lemma at every scale `m : ℕ`
  have hLayer : ∀ m : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ m ∧
      HasNoShortOddWalk (G.deleteEdges (E : Set (Sym2 V))) (strataD m) := by
    intro m
    refine helly_odd_walk (strataD m) m G ?_
    intro A hCard
    obtain ⟨E, hEcard, hCol⟩ := hLocal A
    exact ⟨E, hEcard.trans (erdos74CounterFn_le hCard), hCol⟩
  let Eseq : ℕ → Finset (Sym2 V) := fun m => Classical.choose (hLayer m)
  have hEseq_card : ∀ m, (Eseq m).card ≤ m := fun m => (Classical.choose_spec (hLayer m)).1
  have hEseq_odd : ∀ m,
      HasNoShortOddWalk (G.deleteEdges (Eseq m : Set (Sym2 V))) (strataD m) :=
    fun m => (Classical.choose_spec (hLayer m)).2
  -- Step 2: Cumulative edge sets `Ecum m = ⋃_{j ≤ m} Eseq j`
  let Ecum : ℕ → Finset (Sym2 V) := fun m => (Finset.range (m + 1)).biUnion Eseq
  have hEcum_zero : Ecum 0 = ∅ := by
    have h0 : Eseq 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hEseq_card 0))
    simp [Ecum, h0]
  have hEcum_mono : ∀ {a b : ℕ}, a ≤ b → Ecum a ⊆ Ecum b := by
    intro a b hab
    refine Finset.biUnion_subset_biUnion_of_subset_left Eseq ?_
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  have hEseq_sub_Ecum : ∀ m, Eseq m ⊆ Ecum m := fun m =>
    Finset.subset_biUnion_of_mem Eseq (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hEcum_odd : ∀ m,
      HasNoShortOddWalk (G.deleteEdges (Ecum m : Set (Sym2 V))) (strataD m) := by
    intro m
    refine (hEseq_odd m).mono_graph ?_
    exact SimpleGraph.deleteEdges_anti (Finset.coe_subset.mpr (hEseq_sub_Ecum m))
  have hEcum_verts_card : ∀ m, (edgeVerts (Ecum m)).card ≤ strataM m := by
    intro m
    have h1 : (Ecum m).card ≤ ∑ j ∈ Finset.range (m + 1), j := by
      calc (Ecum m).card
          ≤ ∑ j ∈ Finset.range (m + 1), (Eseq j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range (m + 1), j := Finset.sum_le_sum (fun j _ => hEseq_card j)
    calc (edgeVerts (Ecum m)).card
        ≤ 2 * (Ecum m).card := card_edgeVerts_le _
      _ ≤ 2 * (∑ j ∈ Finset.range (m + 1), j) := Nat.mul_le_mul_left 2 h1
      _ ≤ strataM m := two_mul_sum_range_le m
  -- Step 3: Pick `K = Fintype.card V + 1` so `G \ Ecum K` is bipartite
  let K : ℕ := Fintype.card V + 1
  have hK1 : 1 ≤ K := by omega
  have hBip_all : (G.deleteEdges (Ecum K : Set (Sym2 V))).Colorable 2 := by
    refine colorable_two_of_hasNoShortOddWalk ?_
    refine (hEcum_odd K).mono_bound ?_
    calc Fintype.card V ≤ K := by omega
      _ ≤ strataD K := self_le_strataD K
  -- Step 4: Apply the Core Strata 3-Coloring Theorem on `S_all := edgeVerts (Ecum K)`
  let Sall : Finset V := edgeVerts (Ecum K)
  let W := ↥(Sall : Set V)
  let J : ℕ → SimpleGraph W := fun m =>
    (G.deleteEdges (Ecum (m - 1) : Set (Sym2 V))).induce (Sall : Set V)
  let S : ℕ → Set W := fun m => { x : W | x.1 ∈ edgeVerts (Ecum m) }
  have hJmono : ∀ m, 1 ≤ m → m < K → J (m + 1) ≤ J m := by
    intro m hm1 _ u v huv
    change (G.deleteEdges (Ecum m : Set (Sym2 V))).Adj u.1 v.1 at huv
    change (G.deleteEdges (Ecum (m - 1) : Set (Sym2 V))).Adj u.1 v.1
    exact SimpleGraph.deleteEdges_anti
      (Finset.coe_subset.mpr (hEcum_mono (by omega))) huv
  have hSmono : ∀ m, 1 ≤ m → m < K → S m ⊆ S (m + 1) := by
    intro m _ _ x hx
    exact Finset.biUnion_subset_biUnion_of_subset_left sym2Verts (hEcum_mono (by omega)) hx
  have hEdge : ∀ m, 1 ≤ m → m < K → ∀ u v : W,
      (J m).Adj u v → ¬ (J (m + 1)).Adj u v → u ∈ S m ∧ v ∈ S m := by
    intro m _ _ u v huv hnot
    change (G.deleteEdges (Ecum (m - 1) : Set (Sym2 V))).Adj u.1 v.1 at huv
    rw [SimpleGraph.deleteEdges_adj] at huv
    have hmem : s(u.1, v.1) ∈ Ecum m := by
      by_contra hnotm
      apply hnot
      change (G.deleteEdges (Ecum m : Set (Sym2 V))).Adj u.1 v.1
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨huv.1, fun h => hnotm (Finset.mem_coe.mp h)⟩
    exact mem_edgeVerts_of_mem hmem
  have hCard : ∀ m, 1 ≤ m → m < K → (S m).ncard ≤ strataM m := by
    intro m _ _
    have hsub : Subtype.val '' S m ⊆ (edgeVerts (Ecum m) : Set V) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have hnc : (S m).ncard ≤ (edgeVerts (Ecum m)).card := by
      rw [← Set.ncard_image_of_injective (S m) Subtype.val_injective]
      rw [← Set.ncard_coe_finset (edgeVerts (Ecum m))]
      exact Set.ncard_le_ncard hsub
    exact hnc.trans (hEcum_verts_card m)
  have hOdd : ∀ m, 1 ≤ m → m < K → HasNoShortOddWalk (J m) (strataM m * strataDelta (m + 1)) := by
    intro m hm1 _
    have h1 : HasNoShortOddWalk (J m) (strataD (m - 1)) := (hEcum_odd (m - 1)).induce _
    refine h1.mono_bound ?_
    have hEq1 : m - 1 + 1 = m := by omega
    have hEq2 : m - 1 + 2 = m + 1 := by omega
    simp only [strataD, hEq1, hEq2]
    omega
  have hBase : (J K).Colorable 2 := by
    refine colorable_two_of_hasNoShortOddWalk ?_
    have h1 : HasNoShortOddWalk (J K) (strataD (K - 1)) := (hEcum_odd (K - 1)).induce _
    refine h1.mono_bound ?_
    have hWcard : Fintype.card W ≤ strataM K := by
      have hEq : Fintype.card W = Sall.card := Fintype.card_coe Sall
      rw [hEq]
      exact hEcum_verts_card K
    have hEq1 : K - 1 + 1 = K := by omega
    have hEq2 : K - 1 + 2 = K + 1 := by omega
    have hDpos : 1 ≤ strataDelta (K + 1) := Nat.one_le_pow _ 3 (by omega)
    have hmul : strataM K ≤ strataM K * strataDelta (K + 1) :=
      Nat.le_mul_of_pos_right _ hDpos
    simp only [strataD, hEq1, hEq2]
    omega
  have hCol3_J1 : (J 1).Colorable 3 :=
    core_strata_three_colorable K hK1 J S strataM hJmono hSmono hEdge hCard hOdd hBase
  -- Note `J 1 = G.induce Sall` because `Ecum 0 = ∅`
  have hCol3 : (G.induce (Sall : Set V)).Colorable 3 := by
    have hEq : J 1 = G.induce (Sall : Set V) := by
      ext u v
      change (G.deleteEdges (Ecum 0 : Set (Sym2 V))).Adj u.1 v.1 ↔ G.Adj u.1 v.1
      rw [hEcum_zero, Finset.coe_empty, SimpleGraph.deleteEdges_empty]
    rwa [hEq] at hCol3_J1
  -- Step 5: Extend from `G[Sall]` (3-colorable) and `G \ Ecum K` (bipartite) to 4-coloring of `G`
  refine colorable_four_of_deleteEdges_bipartite G (Ecum K : Set (Sym2 V)) hBip_all
    (Sall : Set V) ?_ hCol3
  intro u v huv
  exact mem_edgeVerts_of_mem (Finset.mem_coe.mp huv)

/- ### Infinite 4-Colorability Theorem -/

/-- Any graph `G` (finite or infinite, in any universe `u`) whose finite subgraphs `A` can each
be made bipartite by deleting at most `erdos74CounterFn A.verts.ncard` edges is 4-colorable. -/
theorem colorable_four_of_local_bipartization {V : Type u} (G : SimpleGraph V)
    (hLocal : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
        E.ncard ≤ erdos74CounterFn A.verts.ncard ∧
        (A.deleteEdges E).coe.Colorable 2) :
    G.Colorable 4 := by
  classical
  refine colorable_of_forall_finset_induce G 4 (by omega) ?_
  intro s
  let W := ↥(s : Set V)
  refine finite_colorable_four (G.induce (s : Set V)) ?_
  intro A
  let f : G.induce (s : Set V) →g G := (SimpleGraph.Embedding.induce (s : Set V)).toHom
  let AG : G.Subgraph := A.map f
  have hFinA : A.verts.Finite := Set.toFinite A.verts
  have hFinAG : AG.verts.Finite := hFinA.image Subtype.val
  have hCardEq : AG.verts.ncard = A.verts.ncard := by
    change (Subtype.val '' A.verts).ncard = A.verts.ncard
    exact Set.ncard_image_of_injective A.verts Subtype.val_injective
  obtain ⟨EG, _, hFinEG, hEGcard, hColAG⟩ := hLocal AG hFinAG
  let E : Finset (Sym2 W) := Finset.univ.filter (fun e => Sym2.map Subtype.val e ∈ EG)
  have hEcard : E.card ≤ erdos74CounterFn A.verts.ncard := by
    have hInj : Function.Injective (Sym2.map (Subtype.val : W → V)) :=
      Sym2.map.injective Subtype.val_injective
    have hSub : Sym2.map (Subtype.val : W → V) '' (E : Set (Sym2 W)) ⊆ EG := by
      rintro _ ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    have hle : E.card ≤ EG.ncard := by
      rw [← Set.ncard_coe_finset E, ← Set.ncard_image_of_injective (E : Set (Sym2 W)) hInj]
      exact Set.ncard_le_ncard hSub hFinEG
    rw [hCardEq] at hEGcard
    exact hle.trans hEGcard
  refine ⟨E, hEcard, ?_⟩
  obtain ⟨col⟩ := hColAG
  have hVertMap : ∀ x : ↥(A.deleteEdges (E : Set (Sym2 W))).verts,
      x.1.1 ∈ (AG.deleteEdges EG).verts := by
    intro x
    rw [SimpleGraph.Subgraph.deleteEdges_verts]
    exact ⟨x.1, x.2, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => col ⟨x.1.1, hVertMap x⟩) ?_⟩
  intro x y hxy
  apply col.valid
  change (AG.deleteEdges EG).Adj x.1.1 y.1.1
  rw [SimpleGraph.Subgraph.deleteEdges_adj]
  have hxy' : A.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ (E : Set (Sym2 W)) :=
    (SimpleGraph.Subgraph.deleteEdges_adj _ _ _).mp hxy
  refine ⟨?_, ?_⟩
  · exact ⟨x.1, y.1, hxy'.1, rfl, rfl⟩
  · intro hmemEG
    apply hxy'.2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemEG⟩)

end Erdos74Proof
