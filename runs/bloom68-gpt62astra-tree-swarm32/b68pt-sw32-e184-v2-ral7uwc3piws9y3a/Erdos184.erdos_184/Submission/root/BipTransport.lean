import FormalConjecturesUtil

/-! ## Transport of the size estimate for edge decompositions. -/
open SimpleGraph
namespace Erdos184.Bip

open scoped Classical in
def Good {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (G.Connected ∧ G.IsRegularOfDegree 2) ∨ G.edgeFinset.card = 1

open scoped Classical in
def Has {V : Type*} (G : SimpleGraph V) [Fintype V] (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k

protected theorem Good.map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (h : Good G) : Good G' := by
  classical
  rcases h with ⟨hc, hr⟩ | h
  · refine Or.inl ⟨e.connected_iff.mp hc, ?_⟩
    rintro y; obtain ⟨x,rfl⟩ := e.surjective y
    rw [e.degree_eq x]; exact hr x
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans h)

theorem has_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {k} (hh : Has G k) : Has G' k := by
  classical
  obtain ⟨D,hD,⟨hdis,hcov⟩,hcard⟩ := hh
  let f (H : G.Subgraph) := H.map e.toHom
  refine ⟨D.image f, ?_, ⟨?_,?_⟩, Finset.card_image_le.trans hcard⟩
  · intro H h; obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp h
    exact Good.map (e.toCopy.isoSubgraphMap J) (hD J hJ)
  · intro H hH J hJ hne
    obtain ⟨H₀,hH₀,rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨J₀,hJ₀,rfl⟩ := Finset.mem_image.mp hJ
    have hd := Set.disjoint_left.mp (hdis hH₀ hJ₀ (fun h => hne (congrArg f h)))
    change Disjoint (Subgraph.map _ _).edgeSet (Subgraph.map _ _).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map, Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hi : Function.Injective (Sym2.map e.toHom) := Sym2.map.injective e.injective
    exact hd hx (hi he ▸ hy)
  · ext z; constructor
    · rintro h; obtain ⟨H,h⟩ := Set.mem_iUnion.mp h; obtain ⟨_,hz⟩ := Set.mem_iUnion.mp h
      exact H.edgeSet_subset hz
    · intro hz
      let y := Sym2.map e.symm.toHom z
      have hy : y ∈ G.edgeSet := (Iso.map_mem_edgeSet_iff e.symm).mpr hz
      rw [← hcov] at hy; rcases Set.mem_iUnion.mp hy with ⟨H,hy⟩
      rcases Set.mem_iUnion.mp hy with ⟨hH,hy⟩
      refine Set.mem_iUnion.mpr ⟨f H, Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨H,hH,rfl⟩,?_⟩⟩
      change z ∈ (Subgraph.map _ _).edgeSet
      rw [Subgraph.edgeSet_map]
      exact ⟨y,hy,by change Sym2.map _ (Sym2.map _ z) = z; induction z using Sym2.ind with | _ u v => simp⟩

universe u

theorem of_bip_sum {V : Type u} [Fintype V] {G : SimpleGraph V} (s : Set V) {t : Set V} (hG : G.IsBipartiteWith s t)
    (hsum : ∀ {A B : Type u} [Fintype A] [Fintype B] (J : SimpleGraph (A⊕B)),
      J ≤ completeBipartiteGraph A B → Has J (2 * (Fintype.card A + Fintype.card B))) :
    Has G (2 * Fintype.card V) := by
  classical
  let e := Equiv.Set.sumCompl s
  let H := G.comap e
  have hb : H ≤ completeBipartiteGraph s (sᶜ : Set V) := by
    rintro (a|b) (c|d) h <;> simp [completeBipartiteGraph]
    · exact (Set.disjoint_left.mp hG.disjoint c.prop (hG.mem_of_mem_adj a.prop h)).elim
    · rcases hG.mem_of_adj (show G.Adj b.val d.val from h) with hh | hh
      · exact (b.prop hh.1).elim
      · exact (d.prop hh.2).elim
  have hh := has_of_iso (Iso.comap e G) (hsum H hb)
  have he : Fintype.card s + Fintype.card (sᶜ : Set V) = Fintype.card V := by
    simpa only [Fintype.card_sum] using Fintype.card_congr e
  simpa only [he] using hh
end Erdos184.Bip
