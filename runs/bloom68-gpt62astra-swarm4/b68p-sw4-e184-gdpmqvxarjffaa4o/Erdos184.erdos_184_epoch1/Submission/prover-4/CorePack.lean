import Submission.CoreLayers
import Submission.CoreCover

/-!
# Packing edge-disjoint short paths through a common core

`CutDense.exists_core_routes` chooses the core before the demands are given.
We delete the edges of earlier paths and temporarily block core vertices
with large used degree. Outside the core, every used edge is the first or
last edge of a path; thus the endpoint multiplicity bounds the used degree.
-/

namespace EG184
open SimpleGraph
open scoped Classical

variable {V I : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : I → V}

/-- Edges used by the already processed demands. No information is required
of `q` on indices outside `s`. -/
private def packUsed (s : Finset I) (q : ∀ i, G.Walk (x i) (y i)) : Finset (Sym2 V) :=
  s.biUnion fun i => (q i).edges.toFinset

private theorem mem_packUsed {s : Finset I} {q : ∀ i, G.Walk (x i) (y i)} {e : Sym2 V} :
    e ∈ packUsed s q ↔ ∃ i ∈ s, e ∈ (q i).edges := by
  simp [packUsed]

private theorem card_packUsed_le {s : Finset I} {q : ∀ i, G.Walk (x i) (y i)} {L : ℕ}
    (hlen : ∀ i ∈ s, (q i).length ≤ L) : (packUsed s q).card ≤ s.card * L := by
  calc
    _ ≤ ∑ i ∈ s, (q i).edges.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, L := Finset.sum_le_sum fun i hi =>
      (q i).edges.toFinset_card_le.trans ((q i).length_edges.le.trans (hlen i hi))
    _ = _ := by simp

variable [Fintype V]

/-- Each outside neighbor in the used graph is the second vertex of some path
starting here or the penultimate vertex of some path ending here. -/
private theorem packOutside_degree [Fintype I] {s : Finset I} {q : ∀ i, G.Walk (x i) (y i)}
    {R : Finset V} (hp : ∀ i ∈ s, (q i).IsPath)
    (hR : ∀ i ∈ s, ∀ z ∈ (q i).support, z ≠ x i → z ≠ y i → z ∈ R)
    {v : V} (hv : v ∉ R) :
    (fromEdgeSet (packUsed s q : Set (Sym2 V))).degree v ≤
      (Finset.univ.filter (fun i => x i = v)).card + (Finset.univ.filter (fun i => y i = v)).card := by
  let K := fromEdgeSet (packUsed s q : Set (Sym2 V))
  let X := Finset.univ.filter fun i => x i = v
  let Y := Finset.univ.filter fun i => y i = v
  have hsub : K.neighborFinset v ⊆
      X.image (fun i => (q i).snd) ∪ Y.image (fun i => (q i).penultimate) := by
    intro w hw
    have hAdj := (K.mem_neighborFinset v w).mp hw
    obtain ⟨i, hi, he⟩ := mem_packUsed.mp ((fromEdgeSet_adj _).mp hAdj).1
    by_cases hx : v = x i
    · subst v
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ((hp i hi).eq_snd_of_mem_edges he).symm⟩)
    by_cases hy : v = y i
    · subst v
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ((hp i hi).eq_penultimate_of_mem_edges he).symm⟩)
    exact (hv (hR i hi v ((q i).fst_mem_support_of_mem_edges he) hx hy)).elim
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

/-- Deleting `U` loses at most the used degree at each vertex. -/
private theorem packLoss (G : SimpleGraph V) (U : Finset (Sym2 V)) (v : V) :
    (G.neighborFinset v \ (G.deleteEdges (U : Set (Sym2 V))).neighborFinset v).card ≤
      (fromEdgeSet (U : Set (Sym2 V))).degree v := by
  rw [← card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_sdiff, mem_neighborFinset, deleteEdges_adj, fromEdgeSet_adj] at hw ⊢
  exact ⟨by tauto, hw.1.ne⟩

omit [DecidableEq V] [Fintype V] in
/-- A walk in the residual graph still avoids the deleted edges after lifting. -/
private theorem packFresh {D : Set (Sym2 V)} {u v : V} (p : (G.deleteEdges D).Walk u v) :
    Disjoint (p.mapLe (G.deleteEdges_le D)).edgeSet D := by
  rw [Walk.edgeSet_mapLe_eq_edgeSet]
  apply Set.disjoint_left.mpr
  intro e he
  have h := p.edges_subset_edgeSet he
  rw [edgeSet_deleteEdges] at h
  exact h.2

/-- Handshaking: vertices of large used degree consume the global edge budget. -/
private theorem packHeavy {U : Finset (Sym2 V)} {Z : Finset V} {d : ℕ}
    (hZ : ∀ v ∈ Z, d ≤ (fromEdgeSet (U : Set (Sym2 V))).degree v) : Z.card * d ≤ 2 * U.card := by
  let K := fromEdgeSet (U : Set (Sym2 V))
  let _ : Fintype K.edgeSet := K.fintypeEdgeSet
  have hsub : K.edgeFinset ⊆ U := by
    intro e he
    have h : e ∈ (fromEdgeSet (U : Set (Sym2 V))).edgeSet := mem_edgeFinset.mp he
    rw [edgeSet_fromEdgeSet] at h
    exact h.1
  calc
    _ = ∑ _v ∈ Z, d := by simp
    _ ≤ ∑ v ∈ Z, K.degree v := Finset.sum_le_sum hZ
    _ ≤ ∑ v, K.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * K.edgeFinset.card := K.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)

/-- The edge budget forces `z ≤ a^10`, leaving slack against the `a^12` hits. -/
private theorem packBudget {a t n z : ℕ} (ha : 10^8 ≤ a) (hta : t ≤ a) (hhi : n ≤ a^17)
    (hz : z * a^10 ≤ 2 * ((2*n) * (20*t^2+4))) : 2 * a^10 + 2*z + 5 < a^12 := by
  have ha0 : 0 < a := by omega
  have h6 : 6 ≤ a := by omega
  have ha2 := h6.trans (Nat.le_self_pow (n := 2) (by decide) a)
  have ha10 := h6.trans (Nat.le_self_pow (n := 10) (by decide) a)
  have hL : 4 * (20*t^2+4) ≤ a^3 := by
    calc
      _ ≤ 4 * (20*a^2+4) := by have := Nat.pow_le_pow_left hta 2; omega
      _ ≤ 96 * a^2 := by omega
      _ ≤ a * a^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hza : z ≤ a^10 := by
    apply Nat.le_of_mul_le_mul_right (c := a^10) _ (Nat.pow_pos ha0)
    calc
      _ ≤ 2 * ((2*n) * (20*t^2+4)) := hz
      _ = n * (4*(20*t^2+4)) := by ring
      _ ≤ a^17 * a^3 := Nat.mul_le_mul hhi hL
      _ = _ := by ring
  calc
    _ < 6 * a^10 := by omega
    _ ≤ a^2 * a^10 := Nat.mul_le_mul_right _ ha2
    _ = a^12 := by ring

omit [Fintype V] in
/-- Induct on the finset of certified indices. Updating the walk at the new
index preserves all the existing certificates and disjointness relations. -/
private theorem packInduction [Fintype I] (P : ∀ i, G.Walk (x i) (y i) → Prop)
    (start : ∀ i, Nonempty (G.Walk (x i) (y i)))
    (step : ∀ (s : Finset I) (q : ∀ i, G.Walk (x i) (y i)), (∀ i ∈ s, P i (q i)) →
      ∀ j ∉ s, ∃ p : G.Walk (x j) (y j), P j p ∧ Disjoint p.edgeSet (packUsed s q : Set (Sym2 V))) :
    ∃ q : ∀ i, G.Walk (x i) (y i), (∀ i, P i (q i)) ∧
      (Set.univ : Set I).PairwiseDisjoint (fun i => (q i).edgeSet) := by
  have aux (s : Finset I) :
      ∃ q : ∀ i, G.Walk (x i) (y i), (∀ i ∈ s, P i (q i)) ∧
        (s : Set I).PairwiseDisjoint (fun i => (q i).edgeSet) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i => (start i).some, by simp, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨q, hq, hd⟩ := ih
      obtain ⟨p, hp, hf⟩ := step s q hq j hj
      let q' := Function.update q j p
      have hj' : q' j = p := Function.update_self j p q
      have hold (i : I) (hi : i ∈ s) : q' i = q i :=
        Function.update_of_ne (show i ≠ j from fun he => hj (he ▸ hi)) p q
      refine ⟨q', ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rwa [hj']
        · rw [hold i hi]; exact hq i hi
      · rw [Finset.coe_insert]
        refine (Set.pairwiseDisjoint_insert_of_notMem hj).mpr ⟨?_, ?_⟩
        · intro i hi k hk hne
          change Disjoint (q' i).edgeSet (q' k).edgeSet
          rw [hold i hi, hold k hk]; exact hd hi hk hne
        · intro i hi
          rw [hj', hold i hi]
          exact hf.mono_right (fun _ he => mem_packUsed.mpr ⟨i, hi, he⟩)
  obtain ⟨q, hq, hd⟩ := aux Finset.univ
  exact ⟨q, fun i => hq i (Finset.mem_univ _), by simpa only [Finset.coe_univ] using hd⟩

private structure PackGood (R : Finset V) (L : ℕ) {u v : V} (p : G.Walk u v) : Prop where
  simple : p.IsPath
  long : 2 ≤ p.length
  short : p.length ≤ L
  inside : ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∈ R

/-- A residual-graph router can pack all the demands because the set of
saturated core vertices never exhausts its deletion budget. -/
private theorem packAll {a t r : ℕ} {R : Finset V} {x y : Fin r → V}
    (ha : 10^8 ≤ a) (hta : t ≤ a) (hhi : Fintype.card V ≤ a^17) (hr : r ≤ 2*Fintype.card V)
    (hxy : ∀ i, x i ∉ R ∧ y i ∉ R ∧ x i ≠ y i)
    (hends : ∀ v, (Finset.univ.filter (fun i => x i = v)).card +
      (Finset.univ.filter (fun i => y i = v)).card ≤ 4)
    (route : ∀ (U : Finset (Sym2 V)) (Z : Finset V),
      (∀ v ∉ Z, (fromEdgeSet (U : Set (Sym2 V))).degree v ≤ a^10) →
      2 * a^10 + 2 * Z.card + 5 < a^12 → ∀ u ∉ Z, ∀ v ∉ Z, u ≠ v →
      ∃ p : G.Walk u v, PackGood R (20*t^2+4) p ∧ Disjoint p.edgeSet (U : Set (Sym2 V))) :
    ∃ q : ∀ i, G.Walk (x i) (y i), (∀ i, PackGood R (20*t^2+4) (q i)) ∧
      (Set.univ : Set (Fin r)).PairwiseDisjoint (fun i => (q i).edgeSet) := by
  have start (i : Fin r) : Nonempty (G.Walk (x i) (y i)) := by
    obtain ⟨p, _, _⟩ := route ∅ ∅ (by simp)
      (by simpa using packBudget (z := 0) ha hta hhi (by simp)) _ (Finset.notMem_empty _)
      _ (Finset.notMem_empty _) (hxy i).2.2
    exact ⟨p⟩
  apply packInduction (fun _ p => PackGood R (20*t^2+4) p) start
  intro s q hq j _
  let U := packUsed s q
  let K := fromEdgeSet (U : Set (Sym2 V))
  let Z := R.filter fun v => a^10 < K.degree v
  have hs : s.card ≤ r := (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
  have hU : U.card ≤ (2 * Fintype.card V) * (20*t^2+4) :=
    (card_packUsed_le (fun i hi => (hq i hi).short)).trans (Nat.mul_le_mul_right _ (hs.trans hr))
  have hsat : Z.card * a^10 ≤ 2 * U.card := packHeavy (fun v hv => (Finset.mem_filter.mp hv).2.le)
  have hbudget := packBudget ha hta hhi (hsat.trans (Nat.mul_le_mul_left 2 hU))
  have hloss (v : V) (hv : v ∉ Z) : K.degree v ≤ a^10 := by
    by_cases hvR : v ∈ R
    · exact le_of_not_gt (fun h => hv (Finset.mem_filter.mpr ⟨hvR, h⟩))
    · have he := packOutside_degree (fun i hi => (hq i hi).simple) (fun i hi => (hq i hi).inside) hvR
      exact he.trans ((hends v).trans ((show 4 ≤ a by omega).trans (Nat.le_self_pow (by decide) a)))
  have hZR : Z ⊆ R := Finset.filter_subset _ _
  exact route U Z hloss hbudget _ (fun h => (hxy j).1 (hZR h)) _
    (fun h => (hxy j).2.1 (hZR h)) (hxy j).2.2

variable {t : ℕ}

/-- Choose one small core for every admissible demand list. In addition to
the lower length bound, all paths satisfy the routing family's upper bound. -/
theorem CutDense.exists_core_routes_bounded (hG : CutDense G t) (ht : 1 ≤ t)
    (a : ℕ) (ha : 10^8 ≤ a) (hta : t ≤ a) (hlo : a^16 ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ a^17) :
    ∃ R : Finset V, R.card ≤ Fintype.card V / a ∧ ∀ (r : ℕ) (x y : Fin r → V),
      r ≤ 2 * Fintype.card V → (∀ i, x i ∉ R ∧ y i ∉ R ∧ x i ≠ y i) →
      (∀ v, (Finset.univ.filter (fun i => x i = v)).card +
        (Finset.univ.filter (fun i => y i = v)).card ≤ 4) →
      ∃ q : ∀ i, G.Walk (x i) (y i),
        (∀ i, (q i).IsPath ∧ 2 ≤ (q i).length ∧ (q i).length ≤ 20*t^2+4 ∧
          ∀ z ∈ (q i).support, z ≠ x i → z ≠ y i → z ∈ R) ∧
        (Set.univ : Set (Fin r)).PairwiseDisjoint (fun i => (q i).edgeSet) := by
  have ht2 := Nat.pow_le_pow_left hta 2
  have hn : 16 * t^2 ≤ Fintype.card V := calc
    _ ≤ a^14 * a^2 := Nat.mul_le_mul ((show 16 ≤ a by omega).trans (Nat.le_self_pow (by decide) a)) ht2
    _ = a^16 := by ring
    _ ≤ _ := hlo
  obtain ⟨F, hF, hsize, router⟩ := hG.exists_routing_family ht hn
  obtain ⟨R, hR, hit⟩ := exists_coreCover F a ha hlo hhi hF fun s hs =>
    (Nat.div_le_div_left (Nat.mul_le_mul_left 10 ht2) (by positivity)).trans (hsize s hs)
  refine ⟨R, hR, ?_⟩
  intro r x y hr hxy hends
  obtain ⟨q, hq, hd⟩ := packAll (G := G) ha hta hhi hr hxy hends (by
    intro U Z hdeg hb u hu v hv huv
    let H := G.deleteEdges (U : Set (Sym2 V))
    have loss (w : V) (hw : w ∉ Z) : (G.neighborFinset w \ H.neighborFinset w).card ≤ a^10 :=
      (packLoss G U w).trans (hdeg w hw)
    obtain ⟨p, hp, hlen, hinside, hlong⟩ := router R (a^12) hit H (a^10) Z loss hb u hu v hv
    have hHG : H ≤ G := G.deleteEdges_le _
    refine ⟨p.mapLe hHG, ⟨hp.mapLe hHG, ?_, ?_, ?_⟩, packFresh p⟩
    · rw [Walk.length_mapLe]; exact hlong huv
    · rwa [Walk.length_mapLe]
    · intro z hz hzu hzv
      rw [Walk.support_mapLe_eq_support] at hz
      exact (Finset.mem_sdiff.mp (hinside z hz hzu hzv)).1)
  exact ⟨q, fun i => ⟨(hq i).simple, (hq i).long, (hq i).short, (hq i).inside⟩, hd⟩

/-- Every demand list of endpoint multiplicity at most four, with endpoints
outside the chosen core, has pairwise edge-disjoint simple routes with at
least two edges and with all internal vertices in the core. -/
theorem CutDense.exists_core_routes (hG : CutDense G t) (ht : 1 ≤ t)
    (a : ℕ) (ha : 10^8 ≤ a) (hta : t ≤ a) (hlo : a^16 ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ a^17) :
    ∃ R : Finset V, R.card ≤ Fintype.card V / a ∧ ∀ (r : ℕ) (x y : Fin r → V),
      r ≤ 2 * Fintype.card V → (∀ i, x i ∉ R ∧ y i ∉ R ∧ x i ≠ y i) →
      (∀ v, (Finset.univ.filter (fun i => x i = v)).card +
        (Finset.univ.filter (fun i => y i = v)).card ≤ 4) →
      ∃ q : ∀ i, G.Walk (x i) (y i),
        (∀ i, (q i).IsPath ∧ 2 ≤ (q i).length ∧
          ∀ z ∈ (q i).support, z ≠ x i → z ≠ y i → z ∈ R) ∧
        (Set.univ : Set (Fin r)).PairwiseDisjoint (fun i => (q i).edgeSet) := by
  obtain ⟨R, hR, route⟩ := hG.exists_core_routes_bounded ht a ha hta hlo hhi
  refine ⟨R, hR, ?_⟩
  intro r x y hr hxy hends
  obtain ⟨q, hq, hd⟩ := route r x y hr hxy hends
  exact ⟨q, fun i => ⟨(hq i).1, (hq i).2.1, (hq i).2.2.2⟩, hd⟩

end EG184
