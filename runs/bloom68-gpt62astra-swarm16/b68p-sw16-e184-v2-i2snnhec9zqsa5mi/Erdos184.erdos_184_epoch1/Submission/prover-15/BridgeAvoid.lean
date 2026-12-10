import Submission.Bridges
import Submission.RouteAPI

/-! # Each strong link contains a usable bridge after losses -/

namespace Erdos184.Bridge
open SimpleGraph
open scoped Classical
variable {V I : Type*} [Fintype V]

/-- At most twice as many oriented pairs as undirected forbidden edges are
lost to an edge deletion. -/
lemma exists_not_adj_of_lt (F : SimpleGraph V) (Q : Finset (V × V))
    (hQ : 2 * F.edgeFinset.card < Q.card) : ∃ p ∈ Q, ¬ F.Adj p.1 p.2 := by
  classical
  by_contra! hall
  have hsub : Q ⊆ Finset.univ.image (fun d : F.Dart ↦ d.toProd) := by
    intro p hp
    exact Finset.mem_image.mpr ⟨⟨p, hall p hp⟩, Finset.mem_univ _, rfl⟩
  have hh := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa only [Finset.card_univ, F.dart_card_eq_twice_card_edges, not_le.mpr hQ] using hh

/-- For the sample `A` supplied by reservoir sampling, choose an actual edge
of `routeGraph` realizing each strong link. Both ends are live vertices of
the required pieces, outside both the targets and all forbidden vertices. -/
lemma route_bridge (G : SimpleGraph V) (U : Finset V) (part : V → I) (T : ℕ)
    (A : Finset V) (t : ℕ) (F : SimpleGraph V) (B : Finset V) (u v : V) {i j : I}
    (hlink : (strong G U part T).Adj i j)
    (hQ : (links G U part i j).card ≤
      2 * ((links G U part i j).filter (fun p ↦ p.1 ∉ A ∧ p.2 ∉ A)).card + 4 * Fintype.card V * t)
    (hbig : 4 * Fintype.card V * t + 4 * B.card * Fintype.card V + 4 * F.edgeFinset.card < T) :
    ∃ x y, x ∈ U ∧ y ∈ U ∧ x ∉ A ∧ y ∉ A ∧ x ∉ B ∧ y ∉ B ∧
      part x = i ∧ part y = j ∧ (routeGraph G A F B u v).Adj x y := by
  classical
  let Q := (links G U part i j).filter (fun p ↦ p.1 ∉ A ∧ p.2 ∉ A)
  let Q' := Q.filter (fun p ↦ p.1 ∉ B ∧ p.2 ∉ B)
  have hc := card_avoiding Q B
  change Q.card ≤ Q'.card + _ at hc
  change (links G U part i j).card ≤ 2 * Q.card + _ at hQ
  have ht := hlink.2
  obtain ⟨⟨x,y⟩, hp, hF⟩ := exists_not_adj_of_lt F Q' (by nlinarith)
  obtain ⟨hp,hxB,hyB⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,hxA,hyA⟩ := Finset.mem_filter.mp hp
  obtain ⟨hxU,hyU,hxy,hx,hy⟩ := mem_links.mp hp
  exact ⟨x,y,hxU,hyU,hxA,hyA,hxB,hyB,hx,hy,hxy,hF,Or.inl hxA,hxB,hyB,Or.inl hxA,Or.inl hyA⟩

end Erdos184.Bridge
