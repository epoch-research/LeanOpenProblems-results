import Submission.ClusterLift
import Submission.RouteBatch

/-!
# Routing the last spokes of a cluster contraction

The cut-density hypothesis concerns the **full** cluster `K r`. The prescribed deletion `H`
is present in every call to the batch router; no cut-density of `K r \ H` is assumed.
`routeDemands` retains the actual batch's edge set, not an arbitrary subset of the reservoir.
`lift` uses `ClusterLift.prepare` (the lifting step underlying `ClusterLift.liftFinset`) so
that the same edge set supplies the lifted partition, its degree bound and its support.
-/

namespace EG.SpokeRouter
open ClusterLift

variable {V : Type*} [DecidableEq V]
variable (M : Model V) (G : SimpleGraph V) [DecidableRel G.Adj] (K : V → Finset V) (H : Finset V)

/-- Route the entire list of actual demands. The middle of each route has at most `L - 1`
vertices, and its whole vertex list, including the two ports, misses `H`. The multiset
identity identifies the finite used set `U` exactly, with no discarded multiplicities. -/
theorem routeDemands (d minClusterSize : ℝ) {m L Λ R Zcap : ℕ}
    (hH : H ⊆ M.W) (hC : ∀ r ∈ M.T, M.C r = K r \ H)
    (hd : 0 < d) (hd1 : d ≤ 1) (hdense : ∀ r ∈ M.T, CutDense G (K r) d)
    (hs : ∀ r ∈ M.T, 2 ≤ (K r).card) (hmin : ∀ r ∈ M.T, minClusterSize ≤ (K r).card)
    (hports : ∀ v, (M.F.filter (fun y => v = M.port y)).card ≤ R) (hF : M.F.card ≤ m)
    (hL : 2 * ⌈8 / d⌉₊ + 2 ≤ L) (hΛ : 0 < Λ) (hZ : H.card + m*L/Λ ≤ Zcap)
    (hroom : ((Zcap + 2*(2*Λ + R) : ℕ) : ℝ) < d^2 * minClusterSize / 4)
    (D : List (Req V)) (hD : M.Demands D) :
    ∃ (mid : Req V → List V) (U : Finset (Sym2 V)), M.Paths D mid ∧
      (∀ i ∈ D, (mid i).length + 1 ≤ L ∧ Disjoint (M.word mid i).toFinset H) ∧
      M.used D mid = U.val ∧ (∀ v, RouteBatch.edgeDegree U v ≤ 2*Λ + R) ∧
      U.card ≤ D.length*L ∧ (U : Set (Sym2 V)) ⊆ G.edgeSet := by
  let x (i : Req V) := M.port i.y
  let y (i : Req V) := M.port i.z
  have hm : D.length ≤ m := by have := hD.total_le; omega
  have inK (r : V) (hr : r ∈ M.T) : M.C r ⊆ K r := hC r hr ▸ Finset.sdiff_subset
  have room (r : V) (hr : r ∈ M.T) :
      ((Zcap + 2*(2*Λ + R) : ℕ) : ℝ) < d^2 * (K r).card / 4 :=
    hroom.trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmin r hr) (sq_nonneg d)) (by norm_num))
  -- ClusterLift needs no between-request vertex separation: the relation is empty.
  obtain ⟨P, sol⟩ := RouteBatch.route D x y (fun _ => G) (fun _ => H)
    (fun i t => ∀ v ∈ t, v ∈ K i.r) (fun _ _ => False)
    (p := H.card) (b := 0) (d0 := 2*Λ + R) (z0 := Zcap) (L := L)
    hm hΛ (fun v => (hD.port_count_le v).trans (hports v)) (fun _ _ => le_rfl)
    (by simp) le_rfl (by simpa using hZ) (fun i hi =>
      RouteBatch.cutDense_oracle (x := x) (y := y) (G := fun _ => G) (i := i) (K i.r) d
        (hdense _ (hD.rep_mem hi)) hd hd1 (hs _ (hD.rep_mem hi))
        (inK _ (hD.rep_mem hi) (hD.ports_mem hi).1) (inK _ (hD.rep_mem hi) (hD.ports_mem hi).2)
        (hD.attached i hi).2.2 hL (room _ (hD.rep_mem hi)))
  obtain ⟨mid, hmid⟩ := sol.exists_mid hD.nodup
  have path (i : Req V) (hi : i ∈ D) : RouteBatch.PathOK G (x i) (y i) L (mid i) ∧
      (∀ v ∈ mid i, v ∈ K i.r) ∧ Disjoint (mid i).toFinset H :=
    sol.paths (i,mid i) (by rw [hmid]; exact List.mem_map_of_mem hi)
  have hp : M.Paths D mid := by
    intro i hi
    obtain ⟨p, inside, clear⟩ := path i hi
    refine ⟨p.simple, ?_⟩
    intro v hv
    simp only [Model.word, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | h | rfl
    · exact (hD.ports_mem hi).1
    · rw [hC _ (hD.rep_mem hi)]
      exact Finset.mem_sdiff.mpr ⟨inside v h, Finset.disjoint_left.mp clear (List.mem_toFinset.mpr h)⟩
    · exact (hD.ports_mem hi).2
  let U := RouteBatch.usedEdges x y P
  refine ⟨mid, U, hp, ?_, ?_, sol.degree, sol.usedEdges_card, sol.usedEdges_subset (fun _ _ => Set.Subset.rfl)⟩
  · intro i hi
    refine ⟨(path i hi).1.short, Finset.disjoint_left.mpr ?_⟩
    intro v hv hforbidden
    exact Finset.disjoint_left.mp (M.outside _ (hD.rep_mem hi)) (hH hforbidden)
      ((hp i hi).2 v (List.mem_toFinset.mp hv))
  · calc
      M.used D mid = ↑(P.flatMap fun a => links (RouteBatch.word x y a)) := by
        rw [hmid, List.flatMap_map]; rfl
      _ = U.val := sol.used_val

/-- Lift a quotient partition. It suffices that the reservoir contains the edges inside
**allowed** clusters: no edge incident to `H` has to be reserved. Every edge in `U` lies
wholly in one allowed cluster and is an edge of `G`, independently of any extras in `I`. -/
theorem liftAllowed (I : Finset (Sym2 V)) (d minClusterSize : ℝ) {m L Λ R Zcap k : ℕ}
    (hH : H ⊆ M.W) (hC : ∀ r ∈ M.T, M.C r = K r \ H)
    (hI : ∀ r ∈ M.T, ∀ a ∈ M.C r, ∀ b ∈ M.C r, G.Adj a b → s(a,b) ∈ I)
    (hd : 0 < d) (hd1 : d ≤ 1) (hdense : ∀ r ∈ M.T, CutDense G (K r) d)
    (hs : ∀ r ∈ M.T, 2 ≤ (K r).card) (hmin : ∀ r ∈ M.T, minClusterSize ≤ (K r).card)
    (hports : ∀ v, (M.F.filter (fun y => v = M.port y)).card ≤ R) (hF : M.F.card ≤ m)
    (hL : 2 * ⌈8 / d⌉₊ + 2 ≤ L) (hΛ : 0 < Λ) (hZ : H.card + m*L/Λ ≤ Zcap)
    (hroom : ((Zcap + 2*(2*Λ + R) : ℕ) : ℝ) < d^2 * minClusterSize / 4)
    (hpart : Part M.quotientEdges.val k) :
    ∃ U ⊆ I, (∀ v, RouteBatch.edgeDegree U v ≤ 2*Λ + R) ∧ U.card ≤ m*L ∧
      (∀ e ∈ U, e ∈ G.edgeSet ∧ ∃ r ∈ M.T, ∀ v ∈ e, v ∈ M.C r) ∧
      Disjoint M.actualEdges U ∧ Part (M.actualEdges ∪ U).val k := by
  obtain ⟨D, hD, finish⟩ := ClusterLift.prepare M (M.quotientEdges_val ▸ hpart)
  obtain ⟨mid, U, hp, _, hu, hdeg, hcard, hgraph⟩ :=
    routeDemands M G K H d minClusterSize hH hC hd hd1 hdense hs hmin hports hF hL hΛ hZ hroom D hD
  have support (e : Sym2 V) (he : e ∈ U) : e ∈ G.edgeSet ∧ ∃ r ∈ M.T, ∀ v ∈ e, v ∈ M.C r := by
    obtain ⟨i, hi, _, hinside⟩ := hp.inside_used (e := e) (by rw [hu]; exact he)
    exact ⟨hgraph he, i.r, hD.rep_mem hi, hinside⟩
  have hsub : U ⊆ I := by
    intro e he
    induction e using Sym2.ind with | h a b =>
      obtain ⟨hg, r, hr, hin⟩ := support _ he
      exact hI r hr a (hin a (Sym2.mem_mk_left ..)) b (hin b (Sym2.mem_mk_right ..)) (G.mem_edgeSet.mp hg)
  have hdis : Disjoint M.actualEdges U := by
    apply Finset.disjoint_val.mp
    rw [M.actualEdges_val, ← hu]
    exact hp.disjoint_actual hD
  have hm : D.length ≤ m := by have := hD.total_le; omega
  refine ⟨U, hsub, hdeg, hcard.trans (Nat.mul_le_mul_right L hm), support, hdis, ?_⟩
  rw [← Finset.disjUnion_eq_union _ _ hdis, Finset.disjUnion_val, M.actualEdges_val, ← hu]
  exact finish mid hp

/-- Last-spoke routing with a reservoir containing every `G`-edge internal to a full
cluster. The number of pieces is unchanged. Only used edges, not the entire reservoir,
are asserted to be disjoint from the ordinary edges and uncontracted spokes. -/
theorem lift (I : Finset (Sym2 V)) (d minClusterSize : ℝ) {m L Λ R Zcap k : ℕ}
    (hH : H ⊆ M.W) (hC : ∀ r ∈ M.T, M.C r = K r \ H)
    (hI : ∀ r ∈ M.T, ∀ a ∈ K r, ∀ b ∈ K r, G.Adj a b → s(a,b) ∈ I)
    (hd : 0 < d) (hd1 : d ≤ 1) (hdense : ∀ r ∈ M.T, CutDense G (K r) d)
    (hs : ∀ r ∈ M.T, 2 ≤ (K r).card) (hmin : ∀ r ∈ M.T, minClusterSize ≤ (K r).card)
    (hports : ∀ v, (M.F.filter (fun y => v = M.port y)).card ≤ R) (hF : M.F.card ≤ m)
    (hL : 2 * ⌈8 / d⌉₊ + 2 ≤ L) (hΛ : 0 < Λ) (hZ : H.card + m*L/Λ ≤ Zcap)
    (hroom : ((Zcap + 2*(2*Λ + R) : ℕ) : ℝ) < d^2 * minClusterSize / 4)
    (hpart : Part M.quotientEdges.val k) :
    ∃ U ⊆ I, (∀ v, RouteBatch.edgeDegree U v ≤ 2*Λ + R) ∧ U.card ≤ m*L ∧
      (∀ e ∈ U, e ∈ G.edgeSet ∧ ∃ r ∈ M.T, ∀ v ∈ e, v ∈ M.C r) ∧
      Disjoint M.actualEdges U ∧ Part (M.actualEdges ∪ U).val k := by
  have sub (r : V) (hr : r ∈ M.T) : M.C r ⊆ K r := hC r hr ▸ Finset.sdiff_subset
  exact liftAllowed M G K H I d minClusterSize hH hC
    (fun r hr a ha b hb => hI r hr a (sub r hr ha) b (sub r hr hb))
    hd hd1 hdense hs hmin hports hF hL hΛ hZ hroom hpart

end EG.SpokeRouter
