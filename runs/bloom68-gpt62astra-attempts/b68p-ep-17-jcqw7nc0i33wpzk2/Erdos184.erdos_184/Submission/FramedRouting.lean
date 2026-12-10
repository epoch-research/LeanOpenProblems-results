import Submission.FramedRoutingRequests

/-! # Closing all frames by a single routing in the region

`EG184.framed_routing` closes a framing of end load at most `4*D+6`, keeping
reserved links untouched. `EG184.framed_routing_of_le` accepts a certificate
at any smaller end limit. The additional edges are a **finset**: the four
edges within each connector are distinct and different requests never reuse
an edge. We do not assume that the given multiset `E` itself is a finset.
-/

namespace EG184.FramedRouting
open Routing

private def word (t : Interior) : List ℕ := [t.w₁, t.z, t.w₂]

private theorem word_vertices (t : Interior) : (word t).toFinset = t.vertices := by
  simp [word, Interior.vertices]

private theorem word_nodup {r : Request} {t : Interior} (h : (r.path t).Nodup) : (word t).Nodup := by
  simp [Request.path] at h; simp [word]; tauto

/-- Every connector edge has *both* ends in the region interior and at least
one in the reserve, including the first and last edges at the prescribed ports. -/
private theorem edge_location {F links : Finset Edge} {W R bad : Finset ℕ} {q : ℕ} {r : Request}
    {t : Interior} (path : PathOK F links W R q bad r t) (hR : R ⊆ W) (hx : r.x ∈ W) (hy : r.y ∈ W)
    {e : Edge} (he : e ∈ r.edges t) : e ∈ inside F W ∧ ∃ v ∈ R, v ∈ e := by
  classical
  have hu : t.w₁ ∈ R := path.inside (by simp [Interior.vertices])
  have hz : t.z ∈ R := path.inside (by simp [Interior.vertices])
  have hv : t.w₂ ∈ R := path.inside (by simp [Interior.vertices])
  have loc : (∀ w ∈ e, w ∈ W) ∧ (t.w₁ ∈ e ∨ t.w₂ ∈ e) := by
    simp [Request.edges, Request.path, pathEdges] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [ed, hx, hy, hR hu, hR hz, hR hv]
  exact ⟨Finset.mem_filter.mpr ⟨path.actual he, loc.1⟩,
    loc.2.elim (fun h => ⟨_,hu,h⟩) (fun h => ⟨_,hv,h⟩)⟩

/-- Convert an actual joint solution back to the original list of frames. The
forbidden sets and within-label interior disjointness furnish `Frame.Fresh`;
only the unconditional *edge* disjointness is used across labels. -/
theorem assemble_solution {g : Region} {E : Multiset Edge} {P : Framing E} {L q B : ℕ}
    (hok : P.OK g L) {links : Finset Edge} {a : Fin (Fintype.card (Occ P)) → Interior}
    (sol : Solution g.F links g.W g.R q B (request g P) (forbidden P) a) :
    ∃ routes : Finset Edge, routes ⊆ inside g.F g.W ∧ (∀ e ∈ routes, ∃ v ∈ g.R, v ∈ e) ∧
      Disjoint routes links ∧ Cost (E + routes.val) P.price := by
  classical
  let interior (t : Occ P) := a (number P t)
  let block (t : Occ P) := (gapRequest g P t).edges (interior t)
  have path (t : Occ P) : PathOK g.F links g.W g.R q (frame P t.1).verts.toFinset
      (gapRequest g P t) (interior t) := by
    simpa only [request_number, gapRequest, forbidden_label, interior] using sol.path (number P t)
  have hd : ((Finset.univ : Finset (Occ P)) : Set (Occ P)).PairwiseDisjoint block := by
    intro s _ t _ hst
    simpa only [request_number, block, interior] using sol.edges_disjoint ((number P).injective.ne hst)
  let routes := Finset.univ.disjiUnion block hd
  have location {e : Edge} (he : e ∈ routes) : e ∈ inside g.F g.W ∧ ∃ v ∈ g.R, v ∈ e := by
    obtain ⟨t, _, ht⟩ := Finset.mem_disjiUnion.mp he
    obtain ⟨hc,hx,hy,_⟩ := ports hok t
    have hU := (g.cls.class_sub hc).trans Finset.sdiff_subset
    exact edge_location (path t) g.res.sub (hU hx) (hU hy) ht
  refine ⟨routes, fun _ he => (location he).1, fun _ he => (location he).2,
    (Finset.disjoint_disjiUnion_left ..).mpr (fun t _ => (path t).unused), ?_⟩
  let I (i : Label P) (k : (frame P i).Gap) := word (interior ⟨i,k⟩)
  have fresh (i : Label P) : (frame P i).Fresh (I i) := by
    apply Frame.Fresh.ofFinsets
    · intro k; exact word_nodup (path ⟨i,k⟩).simple
    · intro k; simpa only [I, word_vertices] using (path ⟨i,k⟩).avoids
    · intro k l hkl
      have ne : number P ⟨i,k⟩ ≠ number P ⟨i,l⟩ := (number P).injective.ne (sigma_mk_injective.ne hkl)
      have hdI := sol.interiors_disjoint ne (by simp only [request_number, gapRequest])
      simpa only [I, word_vertices, interior] using hdI
  have size (i : Label P) : 3 ≤ (frame P i).verts.length ∨ ∃ k, I i k ≠ [] :=
    (hok.local_ok _ (P.fs.get_mem i)).size_ok.imp_right fun ⟨k,hk⟩ => ⟨⟨k,hk⟩, by simp [I, word]⟩
  have edges (i : Label P) : (frame P i).routedEdges (I i) = ∑ k, (block ⟨i,k⟩).val := by
    unfold Frame.routedEdges; apply Finset.sum_congr rfl; intro k _
    have hc : (frame P i).connector (I i) k = (gapRequest g P ⟨i,k⟩).path (interior ⟨i,k⟩) := rfl
    rw [hc]; simp only [block, Request.edges, List.toFinset_val, (Request.pathEdges_nodup (path ⟨i,k⟩).simple).dedup]
  have val_routes : routes.val = ∑ i, (frame P i).routedEdges (I i) := calc
    routes.val = ∑ t : Occ P, (block t).val := rfl
    _ = _ := by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => (edges i).symm
  have cost := Frame.assemble_family Finset.univ (frame P) I (fun i _ => fresh i) (fun i _ => size i)
  have fixed : (∑ i, (frame P i).fixedEdges) = (P.fs.map Frame.fixedEdges).sum :=
    Fin.sum_univ_fun_getElem P.fs _
  rw [fixed, ← val_routes, Finset.card_univ, Fintype.card_fin] at cost
  simpa only [← add_assoc, P.account, Framing.price] using P.pay.add cost

end EG184.FramedRouting

namespace EG184

/-- Route a framing certified at any end limit at most `4*D+6`. Only the link
degree into `W` is needed. The price includes the paid part of the framing. -/
theorem framed_routing_of_le (g : Region) {E : Multiset Edge} (P : Framing E) {L : ℕ}
    (hok : P.OK g L) (hL : L ≤ 4*g.D+6) (links : Finset Edge)
    (hlinks : ∀ v ∈ g.W, (N links g.W v).card ≤ g.D) :
    ∃ routes : Finset Edge, routes ⊆ inside g.F g.W ∧ (∀ e ∈ routes, ∃ v ∈ g.R, v ∈ e) ∧
      Disjoint routes links ∧ Cost (E + routes.val) P.price := by
  obtain ⟨a,sol⟩ := FramedRouting.solution g hok hL hlinks
  exact FramedRouting.assemble_solution hok sol

/-- Close all frames using joint reserve routes, with end budget `4*D+6`. -/
theorem framed_routing (g : Region) {E : Multiset Edge} (P : Framing E)
    (hok : P.OK g (4*g.D+6)) (links : Finset Edge) (hlinks : ∀ v ∈ g.W, (N links g.W v).card ≤ g.D) :
    ∃ routes : Finset Edge, routes ⊆ inside g.F g.W ∧ (∀ e ∈ routes, ∃ v ∈ g.R, v ∈ e) ∧
      Disjoint routes links ∧ Cost (E + routes.val) P.price :=
  framed_routing_of_le g P hok le_rfl links hlinks

end EG184
