import Submission.ThetaFamilyCycle
import Submission.ThetaFamilyTwo

/-!
# Edge counts and the two-copy cycle

Every rooted power is a union of `p` edge images, giving a useful general
edge-count bound.  In the path case this proves that the two-thread cycle
copy is actually a graph isomorphism: `θ_{k,2} ≃ C_{2k}`.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571RootedPower

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Any rooted power has at most `p` times as many edges as its pattern. -/
theorem edge_card_le_copy_count (T : SimpleGraph W) (U : Finset W) (p : ℕ) :
    (graph T U p).edgeFinset.card ≤ p * T.edgeFinset.card := by
  classical
  let imageEdges (i : Fin p) : Finset (Sym2 (Vertex U p)) :=
    T.edgeFinset.image (Sym2.map (vertexCopy U p i))
  have hsub : (graph T U p).edgeFinset ⊆ univ.biUnion imageEdges := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y he
    have hxy : (graph T U p).Adj x y :=
      (graph T U p).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
    obtain ⟨i, a, b, hab, ha, hb⟩ := hxy
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨s(a,b), ?_, ?_⟩⟩
    · exact SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mpr hab)
    · change s(vertexCopy U p i a, vertexCopy U p i b) = s(x,y)
      rw [ha, hb]
  calc
    _ ≤ (univ.biUnion imageEdges).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin p)).card * T.edgeFinset.card :=
      Finset.card_biUnion_le_card_mul univ imageEdges _ (fun _ _ => Finset.card_image_le)
    _ = _ := by simp

/-- Map one pattern edge in one copy to the corresponding power edge. -/
noncomputable def copiedEdge (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (x : Fin p × T.edgeSet) : (graph T U p).edgeSet := by
  classical
  rcases x with ⟨i, ⟨e, he⟩⟩
  refine ⟨Sym2.map (vertexCopy U p i) e, ?_⟩
  refine Sym2.inductionOn e ?_ he
  intro a b hab
  have hab' : T.Adj a b := T.mem_edgeSet.mp hab
  apply (graph T U p).mem_edgeSet.mpr
  exact ⟨i, a, b, hab', rfl, rfl⟩

@[simp] theorem fold_map_copied_edge (U : Finset W) (p : ℕ) (i : Fin p) (e : Sym2 W) :
    Sym2.map (fold U p) (Sym2.map (vertexCopy U p i) e) = e := by
  refine Sym2.inductionOn e ?_
  intro a b
  simp only [Sym2.map_mk, fold_vertexCopy]

/-- If roots are independent, every pattern edge meets a nonroot. -/
theorem edge_meets_nonroot (T : SimpleGraph W) (U : Finset W)
    (hroot : ∀ a b, a ∉ U → b ∉ U → ¬ T.Adj a b)
    (e : Sym2 W) (he : e ∈ T.edgeSet) : ∃ w ∈ U, w ∈ e := by
  refine Sym2.inductionOn e ?_ he
  intro a b hab
  have hab' : T.Adj a b := T.mem_edgeSet.mp hab
  by_cases ha : a ∈ U
  · exact ⟨a, ha, by simp⟩
  · have hb : b ∈ U := by
      by_contra hb
      exact hroot a b ha hb hab'
    exact ⟨b, hb, by simp⟩

/-- Root independence prevents any edge from being shared by two distinct
copies; combined with the edge-union definition this gives the exact count. -/
theorem edge_card_eq_copy_count (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hroot : ∀ a b, a ∉ U → b ∉ U → ¬ T.Adj a b) :
    (graph T U p).edgeFinset.card = p * T.edgeFinset.card := by
  classical
  have hinj : Function.Injective (copiedEdge T U p) := by
    rintro ⟨i, ⟨e, he⟩⟩ ⟨j, ⟨e', he'⟩⟩ h
    have hval : Sym2.map (vertexCopy U p i) e = Sym2.map (vertexCopy U p j) e' :=
      congrArg Subtype.val h
    have heq : e = e' := by
      have hh := congrArg (Sym2.map (fold U p)) hval
      simpa only [fold_map_copied_edge] using hh
    subst e'
    obtain ⟨w, hwU, hwe⟩ := edge_meets_nonroot T U hroot e he
    have hmem : vertexCopy U p i w ∈ Sym2.map (vertexCopy U p j) e := by
      rw [← hval]
      exact Sym2.mem_map.mpr ⟨w, hwe, rfl⟩
    obtain ⟨w', hw', hew⟩ := Sym2.mem_map.mp hmem
    have hh := (vertexCopy_eq_iff U p j i w' w).mp hew
    have hw'U : w' ∈ U := by simpa only [hh.1] using hwU
    have hji : j = i := hh.2.resolve_left (fun hn => hn hw'U)
    subst j
    rfl
  have hsurj : Function.Surjective (copiedEdge T U p) := by
    rintro ⟨e, he⟩
    have hex : ∃ (i : Fin p) (a b : W), T.Adj a b ∧
        Sym2.map (vertexCopy U p i) s(a,b) = e := by
      refine Sym2.inductionOn e ?_ he
      intro x y hxy
      have hxy' : (graph T U p).Adj x y := (graph T U p).mem_edgeSet.mp hxy
      obtain ⟨i, a, b, hab, ha, hb⟩ := hxy'
      refine ⟨i, a, b, hab, ?_⟩
      change s(vertexCopy U p i a, vertexCopy U p i b) = s(x,y)
      rw [ha, hb]
    obtain ⟨i, a, b, hab, heq⟩ := hex
    refine ⟨(i, ⟨s(a,b), T.mem_edgeSet.mpr hab⟩), ?_⟩
    apply Subtype.ext
    exact heq
  have hc := Fintype.card_congr (Equiv.ofBijective (copiedEdge T U p) ⟨hinj, hsurj⟩)
  simp only [Fintype.card_prod, Fintype.card_fin, ← SimpleGraph.edgeFinset_card] at hc
  exact hc.symm

end E571RootedPower

namespace E571ThetaFamily

/-- Each theta graph has at most `p*k` edges. -/
theorem theta_edge_card_le (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    (theta k hk p).edgeFinset.card ≤ p*k := by
  have h := E571RootedPower.edge_card_le_copy_count (path k hk) (interior k) p
  rw [path_edge_count k hk] at h
  exact h

/-- Since the two path endpoints are independent, no edge is counted
twice: the theta graph has exactly `p*k` edges for every `p`, including zero. -/
theorem theta_edge_card (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    (theta k hk p).edgeFinset.card = p*k := by
  have hr : ∀ a b, a ∉ interior k → b ∉ interior k → ¬ (path k hk).Adj a b := by
    intro a b ha hb
    exact path_roots_nonadj k hk ⟨a,ha⟩ ⟨b,hb⟩
  change (E571RootedPower.graph (path k hk) (interior k) p).edgeFinset.card = p*k
  calc
    _ = p*(path k hk).edgeFinset.card :=
      E571RootedPower.edge_card_eq_copy_count (path k hk) (interior k) p hr
    _ = p*k := congrArg (fun z : ℕ => p*z) (path_edge_count k hk)

/-- The ordinary simple cycle of order at least three has exactly one edge
per vertex. -/
theorem cycle_edge_card (m : ℕ) (hm : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).edgeFinset.card = m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r+3 := ⟨m-3, by omega⟩
  have hsum := (SimpleGraph.cycleGraph (r+3)).sum_degrees_eq_twice_card_edges
  have hdeg (v : Fin (r+3)) : (SimpleGraph.cycleGraph (r+3)).degree v = 2 :=
    SimpleGraph.cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simp only [Nat.cast_id] at hsum
  omega

/-- The two-thread graph has exactly the cycle's `2k` edges. -/
theorem theta_two_edge_card (k : ℕ) (hk : 2 ≤ k) :
    (theta k hk 2).edgeFinset.card = 2*k := by
  classical
  have hle : (theta k hk 2).edgeFinset.card ≤ 2*k := theta_edge_card_le k hk 2
  have hge : (SimpleGraph.cycleGraph (2*k)).edgeFinset.card ≤
      (theta k hk 2).edgeFinset.card := by
    simpa only [SimpleGraph.edgeFinset_card] using
      Fintype.card_le_of_embedding ((cycleCopy k hk 2 (by decide)).mapEdgeSet)
  rw [cycle_edge_card (2*k) (by omega)] at hge
  omega

/-- Two internally disjoint length-`k` paths form exactly the ordinary
cycle `C_{2k}`; this is a bijective adjacency-reflecting isomorphism. -/
noncomputable def cycleIsoThetaTwo (k : ℕ) (hk : 2 ≤ k) :
    SimpleGraph.cycleGraph (2*k) ≃g theta k hk 2 := by
  classical
  let f := cycleCopy k hk 2 (by decide)
  have hcard : Fintype.card (Fin (2*k)) = Fintype.card (ThetaVertex k 2) := by
    rw [Fintype.card_fin, theta_vertex_count k hk 2]
    omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩
  have hedgecard : Fintype.card ((SimpleGraph.cycleGraph (2*k)).edgeSet) =
      Fintype.card ((theta k hk 2).edgeSet) := by
    rw [← SimpleGraph.edgeFinset_card, ← SimpleGraph.edgeFinset_card,
      cycle_edge_card (2*k) (by omega), theta_two_edge_card k hk]
  have hsurj : Function.Surjective f.mapEdgeSet :=
    ((Fintype.bijective_iff_injective_and_card f.mapEdgeSet).mpr
      ⟨f.mapEdgeSet.injective, hedgecard⟩).2
  refine { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := ?_ }
  intro u v
  change (theta k hk 2).Adj (f u) (f v) ↔ (SimpleGraph.cycleGraph (2*k)).Adj u v
  constructor
  · intro huv
    let e : (theta k hk 2).edgeSet := ⟨s(f u, f v), (theta k hk 2).mem_edgeSet.mpr huv⟩
    obtain ⟨a, ha⟩ := hsurj e
    have hval := congrArg Subtype.val ha
    change Sym2.map (f : Fin (2*k) → ThetaVertex k 2) a.val = s(f u, f v) at hval
    have heq : a.val = s(u,v) := by
      apply Sym2.map.injective f.injective
      simpa using hval
    have hedge : s(u,v) ∈ (SimpleGraph.cycleGraph (2*k)).edgeSet := by
      simpa only [heq] using a.property
    exact (SimpleGraph.cycleGraph (2*k)).mem_edgeSet.mp hedge
  · exact f.toHom.map_adj

end E571ThetaFamily
