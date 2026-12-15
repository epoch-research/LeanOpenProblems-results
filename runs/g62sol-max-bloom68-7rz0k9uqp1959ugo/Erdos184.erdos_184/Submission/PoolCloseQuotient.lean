import Submission.PoolCloseLocal

/-!
# Routing along a heavy quotient

A bridge count is an oriented count across two disjoint cores. Deleting used
edges costs at most their total cardinality, and forbidding `f` vertices
costs at most `f * |s|` bridges, because a vertex belongs to at most one of
the two cores. The local routes are vertex-disjoint across distinct cores.
-/

namespace Erdos184.PoolClose

open SimpleGraph Pool CutDense

variable {V I : Type*}

/-- The quotient restricted to the listed core labels. -/
def heavyQuotient (K : Finset I) (heavy : I → I → Prop)
    (hsym : ∀ ⦃i j⦄, heavy i j → heavy j i) (hirr : ∀ i, ¬ heavy i i) : SimpleGraph I where
  Adj i j := heavy i j ∧ i ∈ K ∧ j ∈ K
  symm := ⟨fun _ _ h ↦ ⟨hsym h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun i h ↦ hirr i h.1⟩

/-- Each heavy quotient edge has at least `B` bridges entirely in the pool.
The list `K` bounds the number of visited cores, without requiring that the
ambient type of core labels be finite. -/
structure QuotientCertificate (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (Q : SimpleGraph I) (K : Finset I) (W : Finset V) (B : ℕ) : Prop where
  on : On Q K
  cover : ∀ v ∈ s, cluster v ∈ K
  bridges : ∀ ⦃i j⦄, Q.Adj i j → B ≤ crossEdges G (core W cluster i) (core W cluster j)

/-- A walk in a supported graph stays in that support when it starts there. -/
theorem walk_support_on {G : SimpleGraph V} {s : Finset V} (hG : On G s)
    {x y : V} (p : G.Walk x y) (hx : x ∈ s) : ∀ v ∈ p.support, v ∈ s := by
  induction p with
  | nil => simpa
  | cons h q ih =>
    intro v hv
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hx
    · exact ih (hG h).2 v hv

/-- A walk with all vertices in `W` uses only edges with both endpoints in `W`. -/
theorem walk_edge_ends {G : SimpleGraph V} {x y a b : V} {p : G.Walk x y} {W : Finset V}
    (h : ∀ v ∈ p.support, v ∈ W) (he : s(a, b) ∈ p.edgeSet) : a ∈ W ∧ b ∈ W :=
  ⟨h _ (p.fst_mem_support_of_mem_edges he), h _ (p.snd_mem_support_of_mem_edges he)⟩

variable [DecidableEq V]

private noncomputable def bridgePairs (G : SimpleGraph V) (A C : Finset V) : Finset (V × V) :=
  open scoped Classical in (A ×ˢ C).filter (fun p ↦ G.Adj p.1 p.2)

omit [DecidableEq V] in
@[simp] private theorem mem_bridgePairs {G : SimpleGraph V} {A C : Finset V} {p : V × V} :
    p ∈ bridgePairs G A C ↔ p.1 ∈ A ∧ p.2 ∈ C ∧ G.Adj p.1 p.2 := by
  classical
  simp only [bridgePairs, Finset.mem_filter, Finset.mem_product, and_assoc]

omit [DecidableEq V] in
private theorem card_bridgePairs (G : SimpleGraph V) (A C : Finset V) :
    (bridgePairs G A C).card = crossEdges G A C := by
  classical
  simp only [bridgePairs, Finset.card_filter, Finset.sum_product, crossEdges, degreeIn]

omit [DecidableEq V] in
private theorem crossEdges_used_le {U : SimpleGraph V} {A C : Finset V} {E : Finset (Sym2 V)}
    (hAC : Disjoint A C) (hE : ∀ e ∈ U.edgeSet, e ∈ E) :
    crossEdges U A C ≤ E.card := by
  rw [← card_bridgePairs]
  apply Finset.card_le_card_of_injOn (f := fun p ↦ s(p.1, p.2))
  · intro p hp
    exact hE _ (mem_bridgePairs.mp hp).2.2
  · intro p hp q hq he
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext h₁ h₂
    · exact (Finset.disjoint_left.mp hAC (mem_bridgePairs.mp hp).1
        (h₁ ▸ (mem_bridgePairs.mp hq).2.1)).elim

omit [DecidableEq V] in
private theorem crossEdges_le_mul (G : SimpleGraph V) (A C : Finset V) :
    crossEdges G A C ≤ A.card * C.card := by
  calc
    crossEdges G A C ≤ ∑ _v ∈ A, C.card :=
      Finset.sum_le_sum (fun v _ ↦ degreeIn_le_card G C v)
    _ = _ := by simp

private theorem crossEdges_vertex_loss (G : SimpleGraph V) {A C s : Finset V}
    (hAC : Disjoint A C) (hAs : A ⊆ s) (hCs : C ⊆ s) (Z : Finset V) :
    crossEdges G A C ≤ crossEdges G (A \ Z) (C \ Z) + s.card * Z.card := by
  have hsplit : crossEdges G A C = crossEdges G (A \ Z) (C \ Z) +
      crossEdges G (A \ Z) (C ∩ Z) + crossEdges G (A ∩ Z) C := by
    conv_lhs => rw [← Finset.sdiff_union_inter A Z]
    rw [crossEdges_union_left G (Finset.disjoint_sdiff_inter _ _)]
    conv_lhs => rw (occs := .pos [1]) [← Finset.sdiff_union_inter C Z]
    rw [crossEdges_union_right G _ (Finset.disjoint_sdiff_inter _ _)]
  have hAz : crossEdges G (A ∩ Z) C ≤ s.card * (A ∩ Z).card := by
    rw [mul_comm]
    exact (crossEdges_le_mul G _ _).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hCs))
  have hCz : crossEdges G (A \ Z) (C ∩ Z) ≤ s.card * (C ∩ Z).card :=
    (crossEdges_le_mul G _ _).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.sdiff_subset.trans hAs)))
  have hcard : (A ∩ Z).card + (C ∩ Z).card ≤ Z.card := by
    rw [← Finset.card_union_of_disjoint (hAC.mono Finset.inter_subset_left Finset.inter_subset_left)]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hmul := Nat.mul_le_mul_left s.card hcard
  rw [Nat.mul_add] at hmul
  omega

omit [DecidableEq V] in
private theorem crossEdges_sdiff_add {G U : SimpleGraph V} (hU : U ≤ G) (A C : Finset V) :
    crossEdges (G \ U) A C + crossEdges U A C = crossEdges G A C := by
  simp only [crossEdges, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ ↦ by
    rw [add_comm]; exact degreeIn_subgraph_add_sdiff hU C v)

/-- A heavy core pair still has a bridge after deleting a bounded number of
edges and vertices. This works with arbitrary disjoint endpoint sets. -/
theorem exists_bridge_avoiding {G U : SimpleGraph V} {A C s Z : Finset V} {E : Finset (Sym2 V)}
    (hU : U ≤ G) (hE : ∀ e ∈ U.edgeSet, e ∈ E) (hAC : Disjoint A C)
    (hAs : A ⊆ s) (hCs : C ⊆ s)
    (hroom : E.card + s.card * Z.card < crossEdges G A C) :
    ∃ a ∈ A \ Z, ∃ b ∈ C \ Z, (G \ U).Adj a b := by
  have hvert := crossEdges_vertex_loss G hAC hAs hCs Z
  have hedge : crossEdges U (A \ Z) (C \ Z) ≤ E.card :=
    crossEdges_used_le (hAC.mono Finset.sdiff_subset Finset.sdiff_subset) hE
  have hsplit := crossEdges_sdiff_add hU (A \ Z) (C \ Z)
  have hpos : 0 < crossEdges (G \ U) (A \ Z) (C \ Z) := by omega
  rw [← card_bridgePairs] at hpos
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
  obtain ⟨ha, hb, h⟩ := mem_bridgePairs.mp hab
  exact ⟨a, ha, b, hb, h⟩

private theorem lift_quotient_path {G U : SimpleGraph V} {s W F : Finset V} {cluster : V → I}
    {Q : SimpleGraph I} {K : Finset I} {rank : V → V → ℕ} {E : Finset (Sym2 V)}
    {R M D B : ℕ} (hc : LocalCertificate G s cluster W rank R M)
    (hq : QuotientCertificate G s cluster Q K W B) (hU : U ≤ G)
    (hE : ∀ e ∈ U.edgeSet, e ∈ E) (hd : ∀ v, degreeIn U s v ≤ D)
    (hlocal : F.card + R + 2 + 2 * D < M) (hbridge : E.card + s.card * (F.card + 2) < B)
    {i j : I} (q : Q.Walk i j) (hqpath : q.IsPath) :
    ∀ {x y : V}, x ∈ W \ F → y ∈ W \ F → cluster x = i → cluster y = j →
    ∃ p : (G \ U).Walk x y, p.IsPath ∧ p.length ≤ (R + 3) * q.support.length ∧
      ∀ v ∈ p.support, v ∈ W \ F ∧ cluster v ∈ q.support := by
  induction q with
  | nil =>
    intro x y hx hy hxi hyi
    obtain ⟨p, hp, hlen, hsup⟩ := exists_local_path hc hd hlocal hx hy (hxi.trans hyi.symm)
    refine ⟨p, hp, by simpa using (hlen.trans (Nat.le_succ _)), fun v hv ↦ ?_⟩
    exact ⟨(hsup v hv).1, by simpa using (hsup v hv).2.trans hyi⟩
  | @cons i j k h q ih =>
    intro x y hx hy hxi hyk
    let Z := insert x (insert y F)
    have hZ : Z.card ≤ F.card + 2 := by
      have h₁ : Z.card ≤ (insert y F).card + 1 := Finset.card_insert_le _ _
      have h₂ := Finset.card_insert_le y F
      omega
    have hW (a : I) : core W cluster a ⊆ s := (core_subset _ _ _).trans hc.subset
    have hroom : E.card + s.card * Z.card < crossEdges G (core W cluster i) (core W cluster j) :=
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hZ) _).trans_lt hbridge).trans_le (hq.bridges h)
    obtain ⟨a, ha, b, hb, hab⟩ := exists_bridge_avoiding hU hE (disjoint_core_of_ne h.ne)
      (hW i) (hW j) hroom
    obtain ⟨haC, haZ⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbC, hbZ⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨haW, hai⟩ := mem_core.mp haC
    obtain ⟨hbW, hbj⟩ := mem_core.mp hbC
    have haF : a ∈ W \ F := Finset.mem_sdiff.mpr
      ⟨haW, fun hm ↦ haZ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))⟩
    have hbF : b ∈ W \ F := Finset.mem_sdiff.mpr
      ⟨hbW, fun hm ↦ hbZ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))⟩
    obtain ⟨p, hp, hpL, hpS⟩ := exists_local_path hc hd hlocal hx haF (hxi.trans hai.symm)
    obtain ⟨r, hr, hrL, hrS⟩ := ih hqpath.of_cons hbF hy hbj hyk
    have hiq : i ∉ q.support := ((Walk.cons_isPath_iff _ _).mp hqpath).2
    refine ⟨p.append (Walk.cons hab r), ?_, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append']
      refine ⟨hp.support_nodup, hr.support_nodup, List.disjoint_left.mpr ?_⟩
      intro v hv hv'
      exact hiq (((hpS v hv).2.trans hai) ▸ (hrS v hv').2)
    · simp only [Walk.length_append, Walk.length_cons, Walk.support_cons, List.length_cons, Nat.mul_succ]
      omega
    · intro v hv
      rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
      · exact ⟨(hpS v hv).1, List.mem_cons.mpr (Or.inl ((hpS v hv).2.trans hai))⟩
      · rw [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨haF, List.mem_cons.mpr (Or.inl hai)⟩
        · exact ⟨(hrS v hv).1, List.mem_cons_of_mem _ (hrS v hv).2⟩

/-- Route a single request whose two core labels are in the same heavy
component. The length bound counts each core of a simple quotient path
once. No edge of `U` and no vertex of `F` is used. -/
theorem exists_quotient_path_avoiding {G U : SimpleGraph V} {s W F : Finset V} {cluster : V → I}
    {Q : SimpleGraph I} {K : Finset I} {rank : V → V → ℕ} {E : Finset (Sym2 V)}
    {R M D B : ℕ} (hc : LocalCertificate G s cluster W rank R M)
    (hq : QuotientCertificate G s cluster Q K W B) (hU : U ≤ G)
    (hE : ∀ e ∈ U.edgeSet, e ∈ E) (hd : ∀ v, degreeIn U s v ≤ D)
    (hlocal : F.card + R + 2 + 2 * D < M) (hbridge : E.card + s.card * (F.card + 2) < B)
    {x y : V} (hx : x ∈ W \ F) (hy : y ∈ W \ F) (hxy : Q.Reachable (cluster x) (cluster y)) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ (R + 3) * K.card ∧
      (∀ v ∈ p.support, v ∈ W \ F) ∧ Disjoint p.edgeSet U.edgeSet := by
  classical
  obtain ⟨q, hqs⟩ := hxy.exists_isPath
  have hk : q.support.length ≤ K.card := by
    rw [← List.toFinset_card_of_nodup hqs.support_nodup]
    exact Finset.card_le_card (fun v hv ↦ walk_support_on hq.on q
      (hq.cover x (hc.subset (Finset.mem_sdiff.mp hx).1)) v (List.mem_toFinset.mp hv))
  obtain ⟨p, hp, hlen, hsup⟩ := lift_quotient_path hc hq hU hE hd hlocal hbridge q hqs hx hy rfl rfl
  refine ⟨p.mapLe sdiff_le, hp.mapLe _, ?_, ?_, Set.disjoint_left.mpr ?_⟩
  · rw [Walk.length_mapLe]
    exact hlen.trans (Nat.mul_le_mul_left _ hk)
  · intro v hv
    rw [Walk.support_mapLe_eq_support] at hv
    exact (hsup v hv).1
  · intro e he heU
    rw [Walk.edgeSet_mapLe_eq_edgeSet] at he
    have hmem := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_sdiff] at hmem
    exact hmem.2 heU

end Erdos184.PoolClose
