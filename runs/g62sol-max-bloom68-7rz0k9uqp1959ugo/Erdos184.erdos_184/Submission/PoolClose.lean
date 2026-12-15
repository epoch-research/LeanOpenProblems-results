import Submission.PoolCloseCycles

/-!
# Abstract high-minimum-degree body closure

With certified disjoint pools and spokes, close each bounded-endpoint body
path into one simple cycle. Only unused nonspoke edges inside the pool
union are left to be packed separately. In particular a cross-pool spoke
is never counted both as a spoke and as an unused pool edge.
-/

namespace Erdos184.PoolClose

open SimpleGraph Pool CutDense

variable {V I J : Type*}

private theorem partition_sum {J' : Type*} {G H : SimpleGraph V}
    {P : J → SimpleGraph V} {Q : J' → SimpleGraph V}
    (h : Disjoint G H) (hp : EdgePartition G P) (hq : EdgePartition H Q) :
    EdgePartition (G ⊔ H) (Sum.elim P Q) := by
  have hdisj := SimpleGraph.disjoint_edgeSet.mpr h
  refine ⟨?_, ?_⟩
  · intro e
    rw [edgeSet_sup, Set.mem_union, hp.cover e, hq.cover e]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi⟩) (fun ⟨i, hi⟩ ↦ ⟨Sum.inr i, hi⟩),
      fun ⟨i, hi⟩ ↦ by cases i; exact Or.inl ⟨_, hi⟩; exact Or.inr ⟨_, hi⟩⟩
  · intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact hp.disjoint (fun hij ↦ hab (congrArg Sum.inl hij))
      | inr j =>
        exact hdisj.mono (edgeSet_subset_edgeSet.mpr (hp.le i)) (edgeSet_subset_edgeSet.mpr (hq.le j))
    | inr i =>
      cases b with
      | inl j =>
        exact hdisj.symm.mono (edgeSet_subset_edgeSet.mpr (hq.le i)) (edgeSet_subset_edgeSet.mpr (hp.le j))
      | inr j => exact hq.disjoint (fun hij ↦ hab (congrArg Sum.inr hij))

private theorem partition_reindex {J' : Type*} {G : SimpleGraph V} {P : J → SimpleGraph V}
    (h : EdgePartition G P) (f : J' ≃ J) : EdgePartition G (fun j ↦ P (f j)) where
  cover e := (h.cover e).trans ⟨fun ⟨j, hj⟩ ↦ ⟨f.symm j, by simpa only [f.apply_symm_apply] using hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨f j, hj⟩⟩
  disjoint := fun _ _ hij ↦ h.disjoint (f.injective.ne hij)

private theorem partition_singletons {H : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : H.edgeSet = (E : Set (Sym2 V))) :
    ∃ D : Fin E.card → SimpleGraph V, EdgePartition H D ∧ ∀ j, edgeCount (D j) = 1 := by
  let f : E ≃ Fin E.card := Fintype.equivFinOfCardEq (Fintype.card_coe E)
  let D (j : Fin E.card) : SimpleGraph V := SimpleGraph.fromEdgeSet {(f.symm j).val}
  have he (j : Fin E.card) : (f.symm j).val ∈ H.edgeSet := hE ▸ (f.symm j).property
  have hD (j : Fin E.card) : (D j).edgeSet = {(f.symm j).val} := by
    change (SimpleGraph.fromEdgeSet _).edgeSet = _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (Set.disjoint_left.mpr (fun _ ha hd ↦
      H.not_isDiag_of_mem_edgeSet (he j) (Set.mem_singleton_iff.mp ha ▸ hd)))
  refine ⟨D, ⟨?_, ?_⟩, fun j ↦ by rw [edgeCount, hD, Set.ncard_singleton]⟩
  · intro e
    constructor
    · intro hm
      let t : E := ⟨e, Finset.mem_coe.mp (hE ▸ hm)⟩
      exact ⟨f t, by rw [hD, f.symm_apply_apply]; rfl⟩
    · rintro ⟨j, hj⟩
      rw [hD, Set.mem_singleton_iff] at hj
      exact hj.symm ▸ he j
  · intro i j hij
    rw [hD, hD]
    apply Set.disjoint_left.mpr
    intro e hi hj
    exact hij (f.symm.injective (Subtype.ext ((Set.mem_singleton_iff.mp hi).symm.trans
      (Set.mem_singleton_iff.mp hj))))

/-- The complement of the unused pool graph has an explicit edge partition,
with separately bounded cycle and single-edge families. The singles come
from the reserved spoke graph `S`. -/
structure ClosureResult (G S : SimpleGraph V) (s W : Finset V) where
  unusedPool : SimpleGraph V
  unusedPool_le : unusedPool ≤ DFS.restrict G W
  unusedPool_disjoint_spokes : Disjoint unusedPool S
  cycleCount : ℕ
  singleCount : ℕ
  cycles : Fin cycleCount → SimpleGraph V
  singles : Fin singleCount → SimpleGraph V
  cycleCount_le : cycleCount ≤ 2 * s.card
  singleCount_le : singleCount ≤ 4 * s.card
  cycle_good : ∀ j, CyclePiece (cycles j)
  single_good : ∀ j, edgeCount (singles j) = 1
  single_le_spokes : ∀ j, singles j ≤ S
  partition : EdgePartition (G \ unusedPool) (Sum.elim cycles singles)

/-- The unused edges are supported on the pool union. -/
theorem ClosureResult.unusedPool_on {G S : SimpleGraph V} {s W : Finset V}
    (r : ClosureResult G S s W) : On r.unusedPool W :=
  fun _ _ h ↦ (r.unusedPool_le h).2

/-- The closure gives at most `6 * |s|` pieces, without packing the unused pool. -/
theorem ClosureResult.packed {G S : SimpleGraph V} {s W : Finset V}
    (r : ClosureResult G S s W) : Packed (G \ r.unusedPool) (6 * (s.card : ℝ)) := by
  have hg (j : Fin r.cycleCount ⊕ Fin r.singleCount) : GoodPiece (Sum.elim r.cycles r.singles j) := by
    cases j with
    | inl i => exact Or.inr (r.cycle_good i)
    | inr i => exact Or.inl (r.single_good i)
  apply (Packed.of_indexed r.partition hg).mono
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast (show r.cycleCount + r.singleCount ≤ 6 * s.card from by
    have hc := r.cycleCount_le
    have hs := r.singleCount_le
    omega)

private theorem disjoint_on {A C : SimpleGraph V} {s t : Finset V} (hA : On A s) (hC : On C t)
    (h : Disjoint s t) : Disjoint A C := by
  apply SimpleGraph.disjoint_edgeSet.mp
  refine Set.disjoint_left.mpr (fun e ha hc ↦ ?_)
  obtain ⟨⟨v, w⟩, rfl⟩ := e.exists_rep
  exact Finset.disjoint_left.mp h (hA (A.mem_edgeSet.mp ha)).1 (hC (C.mem_edgeSet.mp hc)).1

private theorem spoke_disjoint_internal [DecidableEq V] {G C : SimpleGraph V} {s W A : Finset V}
    {cluster : V → I} {dest : V → Bool → V} {cap : ℕ}
    (hsp : IsSpokes G s cluster W dest cap) (hW : A ⊆ W ∨ Disjoint A W) (hC : On C A) :
    Disjoint (spokeGraph (s \ W) dest) C := by
  apply SimpleGraph.disjoint_edgeSet.mp
  refine Set.disjoint_left.mpr (fun e he hc ↦ ?_)
  obtain ⟨⟨v, w⟩, rfl⟩ := e.exists_rep
  obtain ⟨hv, hw⟩ := hC (C.mem_edgeSet.mp hc)
  exact hsp.not_adj_internal hW hv hw he

private theorem complement_identity {G P S U S' : SimpleGraph V}
    (hP : P ≤ G) (hS : S ≤ G) (hU : U ≤ P) (hS' : S' ≤ S) :
    (((G \ (P ⊔ S)) ⊔ S') ⊔ U) ⊔ (S \ S') = G \ (P \ (S ⊔ U)) := by
  apply SimpleGraph.ext
  funext v w
  apply propext
  have hp : P.Adj v w → G.Adj v w := fun h ↦ hP h
  have hs : S.Adj v w → G.Adj v w := fun h ↦ hS h
  have hu : U.Adj v w → P.Adj v w := fun h ↦ hU h
  have hs' : S'.Adj v w → S.Adj v w := fun h ↦ hS' h
  simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
  tauto

/-- Close both bodies into at most `2 * s.card` cycles and use at most
`4 * s.card` spare spokes as singles. The only edges left out of the
partition are unused nonspoke edges with both endpoints in `W₀ ∪ W₁`. -/
theorem exists_closure [DecidableEq V] {G : SimpleGraph V} {s W₀ W₁ : Finset V}
    {cluster : V → I} {Q : SimpleGraph I} {K : Finset I} {rank : V → V → ℕ}
    {dest₀ dest₁ : V → Bool → V} {R M B A T F : ℕ}
    (hG : On G s) (hW : Disjoint W₀ W₁)
    (hcomp : ∀ ⦃v w⦄, G.Adj v w → Q.Reachable (cluster v) (cluster w))
    (hc₀ : LocalCertificate G s cluster W₀ rank R M) (hc₁ : LocalCertificate G s cluster W₁ rank R M)
    (hq₀ : QuotientCertificate G s cluster Q K W₀ B) (hq₁ : QuotientCertificate G s cluster Q K W₁ B)
    (hs₀ : IsSpokes G s cluster W₀ dest₀ A) (hs₁ : IsSpokes G s cluster W₁ dest₁ A)
    (hs : Disjoint (spokeEdges (s \ W₀) dest₀) (spokeEdges (s \ W₁) dest₁))
    (hbudget : Budget s.card K.card R M B A T F) :
    Nonempty (ClosureResult G (spokeGraph (s \ W₀) dest₀ ⊔ spokeGraph (s \ W₁) dest₁) s (W₀ ∪ W₁)) := by
  classical
  let P := DFS.restrict G (W₀ ∪ W₁)
  let S₀ := spokeGraph (s \ W₀) dest₀
  let S₁ := spokeGraph (s \ W₁) dest₁
  let S := S₀ ⊔ S₁
  have hP : P ≤ G := fun _ _ h ↦ h.1
  have hS : S ≤ G := sup_le hs₀.graph_le hs₁.graph_le
  obtain ⟨H₀, H₁, hsplit, hHH, hOn₀, hOn₁⟩ := exists_body_split (S := S) hG hW
  have hH₀ : H₀ ≤ G \ (P ⊔ S) := le_sup_left.trans_eq hsplit
  have hH₁ : H₁ ≤ G \ (P ⊔ S) := le_sup_right.trans_eq hsplit
  have hH₀P : Disjoint H₀ P := disjoint_sdiff_self_left.mono hH₀ le_sup_left
  have hH₁P : Disjoint H₁ P := disjoint_sdiff_self_left.mono hH₁ le_sup_left
  have hH₀S : Disjoint H₀ S := disjoint_sdiff_self_left.mono hH₀ le_sup_right
  have hH₁S : Disjoint H₁ S := disjoint_sdiff_self_left.mono hH₁ le_sup_right
  have hHG₀ : H₀ ≤ G := hH₀.trans sdiff_le
  have hHG₁ : H₁ ≤ G := hH₁.trans sdiff_le
  obtain ⟨c₀⟩ := exists_body_closure hc₀ hq₀ hbudget hOn₀ hHG₀ (hH₀S.mono_right le_sup_left)
    (fun {_ _} h ↦ hcomp (hHG₀ h)) hs₀
  obtain ⟨c₁⟩ := exists_body_closure hc₁ hq₁ hbudget hOn₁ hHG₁ (hH₁S.mono_right le_sup_right)
    (fun {_ _} h ↦ hcomp (hHG₁ h)) hs₁
  let U := c₀.routes ⊔ c₁.routes
  let S' := c₀.spokes ⊔ c₁.spokes
  let spare := S \ S'
  let Remainder := P \ (S ⊔ U)
  let C₀ := H₀ ⊔ c₀.spokes ⊔ c₀.routes
  let C₁ := H₁ ⊔ c₁.spokes ⊔ c₁.routes
  have hU₀P : c₀.routes ≤ P := c₀.routes_le.trans (DFS.restrict_mono Finset.subset_union_left)
  have hU₁P : c₁.routes ≤ P := c₁.routes_le.trans (DFS.restrict_mono Finset.subset_union_right)
  have hS'₀ : c₀.spokes ≤ S := c₀.spokes_le.trans le_sup_left
  have hS'₁ : c₁.spokes ≤ S := c₁.spokes_le.trans le_sup_right
  have hS' : S' ≤ S := sup_le hS'₀ hS'₁
  have hU₀ : On c₀.routes W₀ := fun _ _ h ↦ (c₀.routes_le h).2
  have hU₁ : On c₁.routes W₁ := fun _ _ h ↦ (c₁.routes_le h).2
  have hSU₀ : Disjoint S c₀.routes :=
    (spoke_disjoint_internal hs₀ (Or.inl (fun _ h ↦ h)) hU₀).sup_left
      (spoke_disjoint_internal hs₁ (Or.inr hW) hU₀)
  have hSU₁ : Disjoint S c₁.routes :=
    (spoke_disjoint_internal hs₀ (Or.inr hW.symm) hU₁).sup_left
      (spoke_disjoint_internal hs₁ (Or.inl (fun _ h ↦ h)) hU₁)
  have hC : Disjoint C₀ C₁ := by
    have h₁ : Disjoint H₀ C₁ := (hHH.sup_right (hH₀S.mono_right hS'₁)).sup_right (hH₀P.mono_right hU₁P)
    have h₂ : Disjoint c₀.spokes C₁ :=
      ((hH₁S.symm.mono_left hS'₀).sup_right
        ((hs₀.disjoint_graph hs₁ hs).mono c₀.spokes_le c₁.spokes_le)).sup_right
          (hSU₁.mono_left hS'₀)
    have h₃ : Disjoint c₀.routes C₁ :=
      ((hH₁P.symm.mono_left hU₀P).sup_right (hSU₀.symm.mono_right hS'₁)).sup_right
        (disjoint_on hU₀ hU₁ hW)
    exact (h₁.sup_left h₂).sup_left h₃
  have hSpare : Disjoint (C₀ ⊔ C₁) spare := by
    have hu : Disjoint S' spare := disjoint_sdiff_self_right
    have h₀ : Disjoint C₀ spare :=
      ((hH₀S.mono_right sdiff_le).sup_left (hu.mono_left le_sup_left)).sup_left (hSU₀.symm.mono_right sdiff_le)
    have h₁ : Disjoint C₁ spare :=
      ((hH₁S.mono_right sdiff_le).sup_left (hu.mono_left le_sup_right)).sup_left (hSU₁.symm.mono_right sdiff_le)
    exact h₀.sup_left h₁
  have htotal : (C₀ ⊔ C₁) ⊔ spare = G \ Remainder := calc
    _ = (((H₀ ⊔ H₁) ⊔ S') ⊔ U) ⊔ spare := by dsimp only [C₀, C₁, S', U]; ac_rfl
    _ = _ := by rw [hsplit]; exact complement_identity hP hS (sup_le hU₀P hU₁P) hS'
  let E₀ := spokeEdges (s \ W₀) dest₀
  let E₁ := spokeEdges (s \ W₁) dest₁
  let E := (E₀ ∪ E₁).filter (fun e ↦ e ∉ S'.edgeSet)
  have hE : spare.edgeSet = (E : Set (Sym2 V)) := by
    change (S \ S').edgeSet = _
    ext e
    simp only [S, S₀, S₁, edgeSet_sdiff, edgeSet_sup, Set.mem_sdiff, Set.mem_union, hs₀.edgeSet_graph,
      hs₁.edgeSet_graph, Finset.mem_coe, E, E₀, E₁, Finset.mem_filter, Finset.mem_union]
  have hcards : E.card ≤ 4 * s.card := by
    have h₀ : E₀.card ≤ 2 * s.card := hs₀.card_spokeEdges.trans_le
      (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset))
    have h₁ : E₁.card ≤ 2 * s.card := hs₁.card_spokeEdges.trans_le
      (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset))
    exact (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨D, hD, hDgood⟩ := partition_singletons hE
  let cycles := fun j : Fin (c₀.count + c₁.count) ↦ Sum.elim c₀.pieces c₁.pieces (finSumFinEquiv.symm j)
  have hcycles : EdgePartition (C₀ ⊔ C₁) cycles :=
    partition_reindex (partition_sum hC c₀.partition c₁.partition) finSumFinEquiv.symm
  have hcycleCount : c₀.count + c₁.count ≤ 2 * s.card := by
    have h₀ := c₀.count_le
    have h₁ := c₁.count_le
    omega
  have hcycleGood (j) : CyclePiece (cycles j) := by
    rcases h : finSumFinEquiv.symm j with i | i
    · simpa only [cycles, h, Sum.elim_inl] using c₀.cycles i
    · simpa only [cycles, h, Sum.elim_inr] using c₁.cycles i
  have hpart := partition_sum hSpare hcycles hD
  rw [htotal] at hpart
  exact ⟨⟨Remainder, sdiff_le, disjoint_sdiff_self_left.mono_right le_sup_left,
    c₀.count + c₁.count, E.card, cycles, D, hcycleCount, hcards, hcycleGood, hDgood,
    fun j ↦ (hD.le j).trans sdiff_le, hpart⟩⟩

/-- Packed formulation of `exists_closure`: the caller needs to pack only a
subgraph of the graph induced by the union of the pools. -/
theorem exists_packed_complement [DecidableEq V] {G : SimpleGraph V} {s W₀ W₁ : Finset V}
    {cluster : V → I} {Q : SimpleGraph I} {K : Finset I} {rank : V → V → ℕ}
    {dest₀ dest₁ : V → Bool → V} {R M B A T F : ℕ}
    (hG : On G s) (hW : Disjoint W₀ W₁)
    (hcomp : ∀ ⦃v w⦄, G.Adj v w → Q.Reachable (cluster v) (cluster w))
    (hc₀ : LocalCertificate G s cluster W₀ rank R M) (hc₁ : LocalCertificate G s cluster W₁ rank R M)
    (hq₀ : QuotientCertificate G s cluster Q K W₀ B) (hq₁ : QuotientCertificate G s cluster Q K W₁ B)
    (hs₀ : IsSpokes G s cluster W₀ dest₀ A) (hs₁ : IsSpokes G s cluster W₁ dest₁ A)
    (hs : Disjoint (spokeEdges (s \ W₀) dest₀) (spokeEdges (s \ W₁) dest₁))
    (hbudget : Budget s.card K.card R M B A T F) :
    ∃ U : SimpleGraph V, U ≤ DFS.restrict G (W₀ ∪ W₁) ∧
      Packed (G \ U) (6 * (s.card : ℝ)) := by
  obtain ⟨r⟩ := exists_closure hG hW hcomp hc₀ hc₁ hq₀ hq₁ hs₀ hs₁ hs hbudget
  exact ⟨r.unusedPool, r.unusedPool_le, r.packed⟩

/-- The prepared reservoirs certify the same heavy quotient for both pools
as soon as the common retained bridge bound is at least `B`. -/
theorem quotientCertificates_of_prepared {G : SimpleGraph V} {s W₀ W₁ : Finset V}
    {cluster : V → I} {K : Finset I} {heavy : I → I → Prop} {rank : V → V → ℕ}
    {p : ℝ} {m R M t B : ℕ} (hr : IsPrepared G s cluster K heavy W₀ W₁ rank p m R M t)
    (hsym : ∀ ⦃i j⦄, heavy i j → heavy j i) (hirr : ∀ i, ¬ heavy i i)
    (hcover : ∀ v ∈ s, cluster v ∈ K)
    (hB : ∀ i ∈ K, ∀ j ∈ K, heavy i j →
      (B : ℝ) ≤ (p / 2)^2 * (crossEdges G (core s cluster i) (core s cluster j) : ℝ)) :
    QuotientCertificate G s cluster (heavyQuotient K heavy hsym hirr) K W₀ B ∧
      QuotientCertificate G s cluster (heavyQuotient K heavy hsym hirr) K W₁ B := by
  have hOn : On (heavyQuotient K heavy hsym hirr) K := fun _ _ ha ↦ ha.2
  refine ⟨⟨hOn, hcover, ?_⟩, ⟨hOn, hcover, ?_⟩⟩
  · intro i j ha
    obtain ⟨hh, hi, hj⟩ := ha
    exact_mod_cast (hB i hi j hj hh).trans (hr.bridges i hi j hj hh).1
  · intro i j ha
    obtain ⟨hh, hi, hj⟩ := ha
    exact_mod_cast (hB i hi j hj hh).trans (hr.bridges i hi j hj hh).2

/-- End-to-end interface for the prepared pools from `Submission.Pool`.
The spoke assignments are obtained from their bounded-load existence theorem.
No numerical real-power estimates are required by the closure itself. -/
theorem exists_packed_complement_of_prepared [DecidableEq V] {G : SimpleGraph V} {s W₀ W₁ : Finset V}
    {cluster : V → I} {K : Finset I} {heavy : I → I → Prop} {rank : V → V → ℕ}
    {p : ℝ} {m R M t B A T F : ℕ} (hr : IsPrepared G s cluster K heavy W₀ W₁ rank p m R M t)
    (hsym : ∀ ⦃i j⦄, heavy i j → heavy j i) (hirr : ∀ i, ¬ heavy i i)
    (hG : On G s) (hcover : ∀ v ∈ s, cluster v ∈ K)
    (hcomp : ∀ ⦃v w⦄, G.Adj v w → (heavyQuotient K heavy hsym hirr).Reachable (cluster v) (cluster w))
    (hB : ∀ i ∈ K, ∀ j ∈ K, heavy i j →
      (B : ℝ) ≤ (p / 2)^2 * (crossEdges G (core s cluster i) (core s cluster j) : ℝ))
    (hA : 0 < A) (hspokes : 2 * s.card / A + A + 2 ≤ M)
    (hbudget : Budget s.card K.card R M B A T F) :
    ∃ U : SimpleGraph V, U ≤ DFS.restrict G (W₀ ∪ W₁) ∧
      Packed (G \ U) (6 * (s.card : ℝ)) := by
  obtain ⟨hq₀, hq₁⟩ := quotientCertificates_of_prepared hr hsym hirr hcover hB
  obtain ⟨dest₀, dest₁, hs₀, hs₁, hdisj⟩ := hr.exists_spokes hA hspokes
  exact exists_packed_complement hG hr.disjoint hcomp
    (.of_ranked hr.left_subset hr.left_hits hr.ranks) (.of_ranked hr.right_subset hr.right_hits hr.ranks)
    hq₀ hq₁ hs₀ hs₁ hdisj hbudget

end Erdos184.PoolClose
