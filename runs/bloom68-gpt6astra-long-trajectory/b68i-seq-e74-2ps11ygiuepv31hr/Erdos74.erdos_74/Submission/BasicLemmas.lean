import Submission.Basic

/-!
# Helpers for the edge-bipartization argument

Restriction by `on` always keeps the original vertex type, with isolated vertices
outside the restricting set. All edge sets used below are finite sets of `Sym2 V`.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}
variable {G H : SimpleGraph V} {A B J Z : Set V}
variable {F F' : Finset (Sym2 V)} {k l : ℕ}
variable {x y v : V} {e : Sym2 V}

/- ## Restriction and monotonicity -/

theorem on_le (G : SimpleGraph V) (A : Set V) : on G A ≤ G :=
  fun _ _ h => h.1

theorem on_mono_graph (hGH : G ≤ H) (A : Set V) : on G A ≤ on H A :=
  fun _ _ h => ⟨hGH h.1, h.2⟩

theorem on_mono_set (G : SimpleGraph V) (hAB : A ⊆ B) : on G A ≤ on G B :=
  fun _ _ h => ⟨h.1, hAB h.2.1, hAB h.2.2⟩

theorem on_mono (hGH : G ≤ H) (hAB : A ⊆ B) : on G A ≤ on H B :=
  (on_mono_graph hGH A).trans (on_mono_set H hAB)

@[simp] theorem on_on (G : SimpleGraph V) (A B : Set V) :
    on (on G A) B = on G (A ∩ B) := by
  ext x y
  simp only [on_adj, Set.mem_inter_iff]
  tauto

@[simp] theorem on_univ (G : SimpleGraph V) : on G Set.univ = G := by
  ext x y
  simp

@[simp] theorem on_empty (G : SimpleGraph V) : on G ∅ = ⊥ := by
  ext x y
  simp

@[simp] theorem on_self (G : SimpleGraph V) (A : Set V) : on (on G A) A = on G A := by
  rw [on_on, Set.inter_self]

theorem on_on_of_subset (G : SimpleGraph V) (hBA : B ⊆ A) :
    on (on G A) B = on G B := by
  rw [on_on, Set.inter_eq_right.mpr hBA]

/- ## Boolean bipartitions and edge deletion -/

theorem bip_iff_colorable_two : Bip G ↔ G.Colorable 2 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Coloring.mk (fun v => finTwoEquiv.symm (c v)) ?_⟩
    intro x y hxy heq
    exact hc hxy (finTwoEquiv.symm.injective heq)
  · rintro ⟨c⟩
    refine ⟨fun v => finTwoEquiv (c v), ?_⟩
    intro x y hxy heq
    exact c.valid hxy (finTwoEquiv.injective heq)

theorem bip_iff_isBipartite : Bip G ↔ G.IsBipartite :=
  bip_iff_colorable_two

theorem Bip.mono (hH : Bip H) (hGH : G ≤ H) : Bip G := by
  obtain ⟨c, hc⟩ := hH
  exact ⟨c, fun {_ _} hxy => hc (hGH hxy)⟩

theorem Bip.on (hG : Bip G) (A : Set V) : Bip (on G A) :=
  hG.mono (on_le G A)

@[simp] theorem bip_bot : Bip (⊥ : SimpleGraph V) :=
  ⟨fun _ => false, fun {_ _} h => False.elim h⟩

/-- An edge not in `F` must have different endpoint colors. -/
theorem bipOff_iff : BipOff G F ↔
    ∃ c : V → Bool, ∀ ⦃x y⦄, G.Adj x y → s(x, y) ∉ F → c x ≠ c y := by
  simp only [BipOff, Bip, SimpleGraph.deleteEdges_adj, Finset.mem_coe, and_imp]

@[simp] theorem bipOff_empty : BipOff G ∅ ↔ Bip G := by
  simp [BipOff]

theorem BipOff.mono (hH : BipOff H F) (hGH : G ≤ H) : BipOff G F :=
  Bip.mono hH (SimpleGraph.deleteEdges_mono hGH)

theorem BipOff.on (hG : BipOff G F) (A : Set V) : BipOff (on G A) F :=
  hG.mono (on_le G A)

theorem BipOff.mono_finset (hG : BipOff G F) (hFF' : F ⊆ F') : BipOff G F' :=
  Bip.mono hG (SimpleGraph.deleteEdges_anti hFF')

theorem Bip.bipOff (hG : Bip G) (F : Finset (Sym2 V)) : BipOff G F :=
  hG.mono (SimpleGraph.deleteEdges_le (F : Set (Sym2 V)))

theorem HasCut.mono (hH : HasCut H k) (hGH : G ≤ H) : HasCut G k := by
  obtain ⟨F, hF, hB⟩ := hH
  exact ⟨F, hF, hB.mono hGH⟩

theorem HasCut.on (hG : HasCut G k) (A : Set V) : HasCut (on G A) k :=
  hG.mono (on_le G A)

theorem HasCut.mono_bound (hG : HasCut G k) (hkl : k ≤ l) : HasCut G l := by
  obtain ⟨F, hF, hB⟩ := hG
  exact ⟨F, hF.trans hkl, hB⟩

theorem Bip.hasCut (hG : Bip G) (k : ℕ) : HasCut G k :=
  ⟨∅, by simp, bipOff_empty.mpr hG⟩

@[simp] theorem hasCut_zero_iff : HasCut G 0 ↔ Bip G := by
  constructor
  · rintro ⟨F, hF, hB⟩
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    simpa [hF0] using hB
  · intro hG
    exact hG.hasCut 0

/- ## Endpoints of finite edge sets -/

@[simp] theorem mem_ends : v ∈ ends F ↔ ∃ e ∈ F, v ∈ e := by
  classical
  simp [ends, Sym2.mem_toFinset]

theorem mem_ends_of_mem (he : e ∈ F) (hv : v ∈ e) : v ∈ ends F :=
  mem_ends.mpr ⟨e, he, hv⟩

theorem left_mem_ends_of_mem (hxy : s(x, y) ∈ F) : x ∈ ends F :=
  mem_ends_of_mem hxy (Sym2.mem_mk_left x y)

theorem right_mem_ends_of_mem (hxy : s(x, y) ∈ F) : y ∈ ends F :=
  mem_ends_of_mem hxy (Sym2.mem_mk_right x y)

theorem endpoints_mem_ends (hxy : s(x, y) ∈ F) : x ∈ ends F ∧ y ∈ ends F :=
  ⟨left_mem_ends_of_mem hxy, right_mem_ends_of_mem hxy⟩

theorem ends_mono (hFF' : F ⊆ F') : ends F ⊆ ends F' := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_ends.mp hv
  exact mem_ends_of_mem (hFF' he) hve

@[simp] theorem ends_empty : ends (∅ : Finset (Sym2 V)) = ∅ := by
  classical
  ext v
  simp

theorem ends_subset_iff : (ends F : Set V) ⊆ A ↔
    ∀ e ∈ F, ∀ v ∈ e, v ∈ A := by
  constructor
  · intro h e he v hv
    exact h (mem_ends_of_mem he hv)
  · intro h v hv
    obtain ⟨e, he, hve⟩ := mem_ends.mp hv
    exact h e he v hve

theorem card_ends_le (F : Finset (Sym2 V)) : (ends F).card ≤ 2 * F.card := by
  classical
  unfold ends
  rw [Nat.mul_comm 2]
  apply Finset.card_biUnion_le_card_mul
  intro e _
  rw [Sym2.card_toFinset]
  split_ifs <;> omega

/-- Deleting all vertices incident with the removed edges also gives a bipartite graph. -/
theorem BipOff.bip_on_compl_ends (hG : BipOff G F) :
    Bip (E74.on G (ends F : Set V)ᶜ) := by
  obtain ⟨c, hc⟩ := bipOff_iff.mp hG
  refine ⟨c, ?_⟩
  intro x y hxy
  apply hc hxy.1
  intro he
  exact hxy.2.1 (left_mem_ends_of_mem he)

/- ## Restricting an edge-deletion witness to the relevant vertices -/

/-- Keep just those edges of `F` all of whose endpoints lie in `A`. -/
noncomputable def restrictEdges (F : Finset (Sym2 V)) (A : Set V) : Finset (Sym2 V) := by
  classical
  exact F.filter (fun e => ∀ v ∈ e, v ∈ A)

@[simp] theorem mem_restrictEdges : e ∈ restrictEdges F A ↔
    e ∈ F ∧ ∀ v ∈ e, v ∈ A := by
  classical
  simp [restrictEdges]

@[simp] theorem mk_mem_restrictEdges : s(x, y) ∈ restrictEdges F A ↔
    s(x, y) ∈ F ∧ x ∈ A ∧ y ∈ A := by
  rw [mem_restrictEdges]
  constructor
  · rintro ⟨he, h⟩
    exact ⟨he, h x (Sym2.mem_mk_left x y), h y (Sym2.mem_mk_right x y)⟩
  · rintro ⟨he, hx, hy⟩
    refine ⟨he, ?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

theorem restrictEdges_subset (F : Finset (Sym2 V)) (A : Set V) :
    restrictEdges F A ⊆ F := by
  intro e he
  exact (mem_restrictEdges.mp he).1

theorem restrictEdges_card_le (F : Finset (Sym2 V)) (A : Set V) :
    (restrictEdges F A).card ≤ F.card :=
  Finset.card_le_card (restrictEdges_subset F A)

theorem ends_restrictEdges_subset (F : Finset (Sym2 V)) (A : Set V) :
    (ends (restrictEdges F A) : Set V) ⊆ A := by
  apply ends_subset_iff.mpr
  intro e he
  exact (mem_restrictEdges.mp he).2

theorem ends_restrictEdges_subset_ends (F : Finset (Sym2 V)) (A : Set V) :
    ends (restrictEdges F A) ⊆ ends F :=
  ends_mono (restrictEdges_subset F A)

/-- Discarding edges with endpoints outside `A` does not change deletion from `on G A`. -/
theorem deleteEdges_on_restrictEdges (G : SimpleGraph V) (F : Finset (Sym2 V))
    (A : Set V) :
    (on G A).deleteEdges (restrictEdges F A : Set (Sym2 V)) =
      (on G A).deleteEdges (F : Set (Sym2 V)) := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, on_adj, Finset.mem_coe, mk_mem_restrictEdges]
  tauto

theorem bipOff_on_restrictEdges_iff :
    BipOff (on G A) (restrictEdges F A) ↔ BipOff (on G A) F := by
  unfold BipOff
  rw [deleteEdges_on_restrictEdges]

theorem BipOff.restrictEdges (hG : BipOff (E74.on G A) F) :
    BipOff (E74.on G A) (restrictEdges F A) :=
  bipOff_on_restrictEdges_iff.mpr hG

/-- A restricted graph admits a cut of the same size supported on the restriction. -/
theorem HasCut.exists_restrictEdges (hG : HasCut (E74.on G A) k) :
    ∃ F : Finset (Sym2 V), F.card ≤ k ∧ BipOff (E74.on G A) F ∧ (ends F : Set V) ⊆ A := by
  obtain ⟨F, hF, hB⟩ := hG
  exact ⟨restrictEdges F A, (restrictEdges_card_le F A).trans hF,
    hB.restrictEdges, ends_restrictEdges_subset F A⟩

/- ## Independent sets and three colors -/

theorem Indep.mono_graph (hH : Indep H J) (hGH : G ≤ H) : Indep G J :=
  fun {_ _} hx hy hxy => hH hx hy (hGH hxy)

theorem Indep.mono_set (hJ : Indep G J) (hBJ : B ⊆ J) : Indep G B :=
  fun {_ _} hx hy => hJ (hBJ hx) (hBJ hy)

theorem Indep.on (hJ : Indep G J) (A : Set V) : Indep (on G A) J :=
  hJ.mono_graph (on_le G A)

theorem Indep.of_on (hJ : Indep (E74.on G A) J) (hJA : J ⊆ A) : Indep G J :=
  fun {_ _} hx hy hxy => hJ hx hy ⟨hxy, hJA hx, hJA hy⟩

theorem indep_on_iff (hJA : J ⊆ A) : Indep (on G A) J ↔ Indep G J :=
  ⟨fun h => h.of_on hJA, fun h => h.on A⟩

theorem Indep.union (hJ : Indep G J) (hZ : Indep G Z)
    (hJZ : ∀ ⦃x y⦄, x ∈ J → y ∈ Z → ¬G.Adj x y) : Indep G (J ∪ Z) := by
  intro x y hx hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hJ hx hy hxy
  · exact hJZ hx hy hxy
  · exact hJZ hy hx hxy.symm
  · exact hZ hx hy hxy

/-- An independent odd-cycle transversal gives a three-coloring. The transversal
receives color `2`, and its complement receives the two Boolean colors `0, 1`. -/
theorem colorable_three_of_indep_bip (hJ : Indep G J) (hB : Bip (on G Jᶜ)) :
    G.Colorable 3 := by
  classical
  obtain ⟨c, hc⟩ := hB
  refine ⟨Coloring.mk
    (fun v => if v ∈ J then Fin.last 2 else (finTwoEquiv.symm (c v)).castSucc) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ J
  · by_cases hy : y ∈ J
    · exact False.elim (hJ hx hy hxy)
    · simp only [if_pos hx, if_neg hy]
      exact (Fin.castSucc_ne_last _).symm
  · by_cases hy : y ∈ J
    · simp only [if_neg hx, if_pos hy]
      exact Fin.castSucc_ne_last _
    · simp only [if_neg hx, if_neg hy]
      intro heq
      exact hc ⟨hxy, hx, hy⟩ (finTwoEquiv.symm.injective (Fin.castSucc_injective 2 heq))

theorem Supported.colorable_three {S : Set V} {r : ℕ} (h : Supported G S r) :
    G.Colorable 3 := by
  obtain ⟨J, _, hJ, hB⟩ := h
  exact colorable_three_of_indep_bip hJ hB

/- ## Gluing parts with no edges between them -/

/-- Boolean colorings glue across sets with no cross edges. Disjointness is not needed. -/
theorem bip_on_union_of_no_edges (hA : Bip (on G A)) (hB : Bip (on G B))
    (hAB : ∀ ⦃x y⦄, x ∈ A → y ∈ B → ¬G.Adj x y) : Bip (on G (A ∪ B)) := by
  classical
  obtain ⟨c, hc⟩ := hA
  obtain ⟨d, hd⟩ := hB
  refine ⟨fun v => if v ∈ A then c v else d v, ?_⟩
  intro x y hxy
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · simpa only [if_pos hx, if_pos hy] using hc ⟨hxy.1, hx, hy⟩
    · exact False.elim (hAB hx (hxy.2.2.resolve_left hy) hxy.1)
  · by_cases hy : y ∈ A
    · exact False.elim (hAB hy (hxy.2.1.resolve_left hx) hxy.1.symm)
    · simpa only [if_neg hx, if_neg hy] using
        hd ⟨hxy.1, hxy.2.1.resolve_left hx, hxy.2.2.resolve_left hy⟩

/-- Glue an independent transversal in `A` to an independent separator `Z`.
The portion outside `A ∪ Z` is bipartite and has no edges to `A`. -/
theorem glue_independent_bipartite
    (hJA : J ⊆ A) (hJ : Indep (on G A) J) (hZ : Indep G Z)
    (hJZ : ∀ ⦃x y⦄, x ∈ J → y ∈ Z → ¬G.Adj x y)
    (hAout : ∀ ⦃x y⦄, x ∈ A → y ∈ (A ∪ Z)ᶜ → ¬G.Adj x y)
    (hin : Bip (on (on G A) Jᶜ)) (hout : Bip (on G (A ∪ Z)ᶜ)) :
    Indep G (J ∪ Z) ∧ Bip (on G (J ∪ Z)ᶜ) := by
  refine ⟨(hJ.of_on hJA).union hZ hJZ, ?_⟩
  have hinside : Bip (on G (A ∩ Jᶜ)) := by
    simpa only [on_on] using hin
  have hb : Bip (on G ((A ∩ Jᶜ) ∪ (A ∪ Z)ᶜ)) :=
    bip_on_union_of_no_edges hinside hout (fun {_ _} hx hy => hAout hx.1 hy)
  apply hb.mono (on_mono_set G ?_)
  intro v hv
  by_cases h : v ∈ A
  · exact Or.inl ⟨h, fun hj => hv (Or.inl hj)⟩
  · exact Or.inr (fun hav => hav.elim h (fun hz => hv (Or.inr hz)))

/- ## Finite edge-deletion bounds -/

/-- Removing every edge gives a (trivially) bipartite graph. -/
theorem bipOff_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    BipOff G G.edgeFinset := by
  simp [BipOff]

theorem hasCut_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    HasCut G G.edgeFinset.card :=
  ⟨G.edgeFinset, le_rfl, bipOff_edgeFinset G⟩

theorem exists_hasCut_of_finite_edges (G : SimpleGraph V) [Finite G.edgeSet] :
    ∃ k, HasCut G k := by
  let _ := Fintype.ofFinite G.edgeSet
  exact ⟨G.edgeFinset.card, hasCut_card_edgeFinset G⟩

theorem hasCut_choose_two (G : SimpleGraph V) [Fintype V] :
    HasCut G ((Fintype.card V).choose 2) := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  exact (hasCut_card_edgeFinset G).mono_bound
    (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))

/-- A bound not requiring a chosen enumeration of the finite vertex type. -/
theorem hasCut_of_finite (G : SimpleGraph V) [Finite V] :
    HasCut G ((Nat.card V).choose 2) := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using hasCut_choose_two G

theorem exists_hasCut (G : SimpleGraph V) [Finite V] : ∃ k, HasCut G k :=
  ⟨(Nat.card V).choose 2, hasCut_of_finite G⟩

end E74
