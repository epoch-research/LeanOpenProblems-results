import FormalConjecturesUtil

/-! Disjoint edge partition and reassembly over an overlapping bag cover. -/

open SimpleGraph
open scoped Classical
namespace Erdos184.Bags
universe u v w

noncomputable def Fits {V : Type u} [Fintype V] (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ S ∈ D, (S.coe.Connected ∧ S.coe.IsRegularOfDegree 2) ∨ S.coe.edgeFinset.card = 1) ∧
    IsDecomposition G D ∧ D.card ≤ b

noncomputable def partMapIso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {K : SimpleGraph W} (f : K →g G)
    (hf : Function.Injective f) (S : K.Subgraph) : S.coe ≃g (S.map f).coe where
  toEquiv := Equiv.ofInjective (fun a : S.verts ↦ f a.1) (hf.comp Subtype.val_injective) |>.trans
    (Equiv.setCongr (by ext v; exact ⟨fun ⟨a,h⟩ ↦ ⟨a, a.2, h⟩,
      fun ⟨a,ha,h⟩ ↦ ⟨⟨a,ha⟩,h⟩⟩))
  map_rel_iff' := by
    intro x y
    change Relation.Map S.Adj f f (f x.1) (f y.1) ↔ S.Adj x.1 y.1
    refine ⟨fun ⟨a,b,h,ha,hb⟩ ↦ ?_, fun h ↦ ⟨x,y,h,rfl,rfl⟩⟩
    rwa [hf ha, hf hb] at h

theorem cycle_or_edge_iff {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {K : SimpleGraph W} (e : G ≃g K) :
    ((G.Connected ∧ G.IsRegularOfDegree 2) ∨ G.edgeFinset.card = 1) ↔
    ((K.Connected ∧ K.IsRegularOfDegree 2) ∨ K.edgeFinset.card = 1) := by
  classical
  rw [e.connected_iff, e.card_edgeFinset_eq]
  apply or_congr_left
  apply and_congr_right
  intro _
  constructor
  · rintro h y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (e.degree_eq x).trans (h x)
  · rintro h x
    exact (e.degree_eq x).symm.trans (h (e x))

theorem Fits.mono {V : Type u} [Fintype V] {G : SimpleGraph V} {a b : ℕ}
    (ha : Fits G a) (h : a ≤ b) : Fits G b := by
  obtain ⟨D, hD, hG, hc⟩ := ha
  exact ⟨D, hD, hG, hc.trans h⟩

/-- Assemble solutions on graphs whose injective images partition all edges of `G`. -/
theorem assemble {V : Type u} [Fintype V] {G : SimpleGraph V}
    {ι : Type v} [Fintype ι] {W : ι → Type w} [∀ i, Fintype (W i)]
    (K : (i : ι) → SimpleGraph (W i)) (f : ∀ i, K i →g G) (hf : ∀ i, Function.Injective (f i))
    (disj : Pairwise fun i j ↦ Disjoint (Sym2.map (f i) '' (K i).edgeSet)
                                        (Sym2.map (f j) '' (K j).edgeSet))
    (covers : ∀ e ∈ G.edgeSet, ∃ i, e ∈ Sym2.map (f i) '' (K i).edgeSet)
    {b : ι → ℕ} (hb : ∀ i, Fits (K i) (b i)) : Fits G (∑ i, b i) := by
  classical
  choose D hgood hpart hcard using hb
  let A (i : ι) := (D i).image (fun H ↦ H.map (f i))
  let E := Finset.univ.biUnion A
  have memE {H : G.Subgraph} : H ∈ E ↔ ∃ i, ∃ S ∈ D i, S.map (f i) = H := by
    simp [E, A]
  refine ⟨E, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨i,S,hs,rfl⟩ := memE.mp hH
    have H := (cycle_or_edge_iff (partMapIso (f i) (hf i) S)).1 (by
      convert! hgood i S hs using 4)
    convert! H using 4
  · intro H hH J hJ hne
    obtain ⟨i,S,hs,rfl⟩ := memE.mp hH
    obtain ⟨j,T,ht,rfl⟩ := memE.mp hJ
    change Disjoint (S.map (f i)).edgeSet (T.map (f j)).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    by_cases hij : i = j
    · subst j
      apply Set.disjoint_left.mpr
      rintro e ⟨a,ha,h1⟩ ⟨b,hb,h2⟩
      have h3 := Sym2.map.injective (hf i) (h1.trans h2.symm)
      exact Set.disjoint_left.mp ((hpart i).1 hs ht (fun h ↦ hne (by rw [h]))) ha (h3 ▸ hb)
    · exact (disj hij).mono (Set.image_mono S.edgeSet_subset) (Set.image_mono T.edgeSet_subset)
  · apply Set.Subset.antisymm
    · intro e he
      obtain ⟨H,_,h⟩ := Set.mem_iUnion₂.mp he
      exact H.edgeSet_subset h
    · intro e he
      obtain ⟨i,a,ha,rfl⟩ := covers e he
      rw [← (hpart i).2] at ha
      obtain ⟨S, hs, ha⟩ := Set.mem_iUnion₂.mp ha
      exact Set.mem_iUnion₂.mpr ⟨_, memE.mpr ⟨i,S,hs,rfl⟩,
        by rw [Subgraph.edgeSet_map]; exact Set.mem_image_of_mem _ ha⟩
  · exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ ↦
      Finset.card_image_le.trans (hcard i))

theorem bag_partition {V : Type u} (G : SimpleGraph V) {ι : Type v} (B : ι → Finset V)
    (cover : ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i) :
    ∃ C : ι → G.Subgraph, (∀ i, (C i).verts = (B i : Set V)) ∧
      (Pairwise fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet) ∧
      (∀ e ∈ G.edgeSet, ∃ i, e ∈ (C i).edgeSet) := by
  classical
  have hex : ∀ e : G.edgeSet, ∃ i, ∀ x ∈ e.val, x ∈ B i := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨i, hi⟩ := cover x y (G.mem_edgeSet.1 he)
      exact ⟨i, Sym2.forall_mem_pair.2 hi⟩
  choose owner own using hex
  let E (i : ι) : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeSet, owner ⟨e,he⟩ = i}
  let C (i : ι) : G.Subgraph := {
    verts := (B i : Set V)
    Adj x y := s(x,y) ∈ E i
    adj_sub := fun ⟨h,_⟩ ↦ h
    edge_vert := fun {x y} ⟨he,ho⟩ ↦ ho ▸ own _ _ (Sym2.mem_mk_left x y)
    symm := ⟨fun x y h ↦ by rwa [Sym2.eq_swap]⟩ }
  have hE (i) : (C i).edgeSet = E i := by ext e; cases e using Sym2.ind <;> rfl
  refine ⟨C, fun _ ↦ rfl, ?_, ?_⟩
  · intro i j hij
    rw [hE, hE, Set.disjoint_left]
    rintro e ⟨he, hi⟩ ⟨_, hj⟩
    exact hij (hi.symm.trans hj)
  · intro e he
    exact ⟨owner ⟨e,he⟩, (hE _).symm ▸ ⟨he,rfl⟩⟩

theorem assemble_subgraphs {V : Type u} [Fintype V] {G : SimpleGraph V}
    {ι : Type v} [Fintype ι] (C : ι → G.Subgraph)
    (disj : Pairwise fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet)
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (C i).edgeSet)
    {b : ι → ℕ} (h : ∀ i, Fits (C i).coe (b i)) : Fits G (∑ i, b i) := by
  classical
  apply assemble (fun i ↦ (C i).coe) (fun i ↦ (C i).hom) (fun i ↦ (C i).hom_injective)
  · simpa only [Subgraph.coe_hom, Subgraph.image_coe_edgeSet_coe] using disj
  · simpa only [Subgraph.coe_hom, Subgraph.image_coe_edgeSet_coe] using cover
  · exact h

theorem solve_bags {V : Type u} [Fintype V] (G : SimpleGraph V) {ι : Type v} [Fintype ι]
    (B : ι → Finset V) (cover : ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i)
    (b : ι → ℕ) (solve : ∀ (i : ι) (S : G.Subgraph), S.verts = (B i : Set V) → Fits S.coe (b i)) :
    Fits G (∑ i, b i) := by
  obtain ⟨C, hv, hd, hc⟩ := bag_partition G B cover
  exact assemble_subgraphs C hd hc (fun i ↦ solve i (C i) (hv i))

theorem solve_list_bags {V : Type u} [Fintype V] (G : SimpleGraph V)
    (B : List (Finset V)) (cover : ∀ x y, G.Adj x y → ∃ U ∈ B, x ∈ U ∧ y ∈ U)
    (cost : Finset V → ℕ)
    (solve : ∀ U ∈ B, ∀ S : G.Subgraph, S.verts = (U : Set V) → Fits S.coe (cost U)) :
    Fits G (B.map cost).sum := by
  classical
  let B' (i : Fin B.length) := B.get i
  have hh := solve_bags G B' (fun x y hxy ↦ by
    obtain ⟨U,hU,hu⟩ := cover x y hxy
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hU
    exact ⟨i, by simpa only [B', hi] using hu⟩) (cost ∘ B')
    (fun i S h ↦ solve (B' i) (List.get_mem ..) S h)
  have hsum : (∑ i : Fin B.length, (cost ∘ B') i) = (B.map cost).sum := by
    change (∑ i : Fin B.length, cost (B[i])) = _
    rw [← List.sum_ofFn]; exact congrArg List.sum (List.ofFn_getElem_eq_map B cost)
  rwa [hsum] at hh
end Erdos184.Bags
