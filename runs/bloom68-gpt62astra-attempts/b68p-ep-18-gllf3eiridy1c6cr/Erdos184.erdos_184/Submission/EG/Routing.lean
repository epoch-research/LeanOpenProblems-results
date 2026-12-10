import Submission.EG.RoutingPacking

/-!
# Deterministic greedy routing given robust lanes

`EG.Routing.routes_given_lanes` takes **given** pairwise edge-disjoint lanes
on the common vertex labels. The lanes need not cover the host edge set. With
`2 * lg n` lanes, width `128 * D * b * lg n` per lane suffices. No coloring
or other existence hypothesis is hidden in the proof. `routes_of_lane_partition`
accepts the union-equality form of the lane-allocation API.

More precisely, `packing_given_lanes` only needs `I.card < 2^T` for `T` lanes
and returns simple paths of length at most `8 * b * lg n` edges. In particular
end load is counted with multiplicity, and equal endpoints are allowed.
-/

namespace EG.Routing
open Finset
variable {ι : Type*}

/-- Halve the remaining index set in each fresh lane. All returned list paths
live in the original host; the length estimate does not grow with the rounds. -/
theorem packing_given_lanes {V : Vs} {x y : ι → ℕ} {b w D n : ℕ}
    (hb : 0 < b) (hn : V.card ≤ n) (hw : 128*D*b*lg n ≤ w)
    {T : ℕ} {E : Ed} (L : Fin T → Ed) (I : Finset ι)
    (hsub : ∀ a, L a ⊆ E) (hdis : (Set.univ : Set (Fin T)).PairwiseDisjoint L)
    (hr : ∀ a, Robust V (L a) b w) (hxy : ∀ i ∈ I, x i ∈ V ∧ y i ∈ V)
    (hload : ∀ v ∈ V, Load I x y v ≤ D) (hcount : I.card < 2^T) :
    ∃ p, Packing V E I x y (8*b*lg n) p := by
  classical
  induction T generalizing E I with
  | zero =>
    have hI : I = ∅ := card_eq_zero.mp (by simpa using hcount)
    subst I
    exact ⟨_, Packing.empty _ _ _ _ _ (fun _ => [])⟩
  | succ T ih =>
    obtain ⟨J,hJ,p,hp,hhalf⟩ := one_lane (hr 0) hb hn hw hxy hload
    -- The tail lanes live entirely in the host minus the first lane.
    have dis (i j : Fin (T+1)) (h : i ≠ j) : Disjoint (L i) (L j) :=
      hdis (Set.mem_univ i) (Set.mem_univ j) h
    have htail (a : Fin T) : L a.succ ⊆ E \ L 0 := fun e he =>
      mem_sdiff.mpr ⟨hsub _ he,disjoint_left.mp (dis _ _ a.succ_ne_zero) he⟩
    have hpair : (Set.univ : Set (Fin T)).PairwiseDisjoint (fun a => L a.succ) :=
      fun i _ j _ hij => dis _ _ ((Fin.succ_injective T).ne hij)
    have hrest : (I \ J).card < 2^T := by rw [pow_succ] at hcount; omega
    obtain ⟨q,hq⟩ := ih (L := fun a => L a.succ) (I := I \ J) htail hpair
      (fun a => hr a.succ) (fun i hi => hxy i (mem_sdiff.mp hi).1)
      (fun v hv => (load_mono sdiff_subset x y v).trans (hload v hv)) hrest
    obtain ⟨l,hl⟩ := hp.merge hq (hsub 0) sdiff_subset (by
      intro i hi j hj
      exact disjoint_left.mpr fun e he he' =>
        (mem_sdiff.mp ((hq.path j hj).1.2.2.2.2 he')).2 ((hp.path i hi).1.2.2.2.2 he))
    exact ⟨l,union_sdiff_of_subset hJ ▸ hl⟩

/-- **Routing given lanes.** For `|V|,D ≤ n`, at least `2*lg n` edge-disjoint
`Robust V (L a) b w` subgraphs of width `w ≥ 128*D*b*lg n` suffice to route
all indexed pairs with end load at most `D`. -/
theorem routes_given_lanes {V : Vs} {E : Ed} {b w D n T : ℕ}
    (L : Fin T → Ed) (hsub : ∀ a, L a ⊆ E)
    (hdis : (Set.univ : Set (Fin T)).PairwiseDisjoint L) (hr : ∀ a, Robust V (L a) b w)
    (hb : 0 < b) (hn : V.card ≤ n) (hD : D ≤ n) (hT : 2*lg n ≤ T) (hw : 128*D*b*lg n ≤ w)
    (I : Finset ι) (x y : ι → ℕ) (hxy : ∀ i ∈ I, x i ∈ V ∧ y i ∈ V)
    (hload : ∀ v ∈ V, Load I x y v ≤ D) : Routes V E I x y := by
  have hcard := card_le_of_touch (J := I) Subset.rfl (fun i hi => Or.inl (hxy i hi).1) hload
  have hcount : I.card < 2^T := calc
    I.card ≤ D*V.card := hcard
    _ ≤ n*n := Nat.mul_le_mul hD hn
    _ < 2^(2*lg n) := by
      rw [two_mul,pow_add]; exact Nat.mul_self_lt_mul_self (Nat.lt_log2_self (n := n))
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hT
  obtain ⟨_,hp⟩ := packing_given_lanes hb hn hw L I hsub hdis hr hxy hload hcount
  exact hp.routes

/-- Convenience form for lanes returned as an edge partition of `E`. -/
theorem routes_of_lane_partition {V : Vs} {E : Ed} {b w D n T : ℕ}
    (L : Fin T → Ed) (hunion : univ.biUnion L = E)
    (hdis : (Set.univ : Set (Fin T)).PairwiseDisjoint L) (hr : ∀ a, Robust V (L a) b w)
    (hb : 0 < b) (hn : V.card ≤ n) (hD : D ≤ n) (hT : 2*lg n ≤ T) (hw : 128*D*b*lg n ≤ w)
    (I : Finset ι) (x y : ι → ℕ) (hxy : ∀ i ∈ I, x i ∈ V ∧ y i ∈ V)
    (hload : ∀ v ∈ V, Load I x y v ≤ D) : Routes V E I x y :=
  routes_given_lanes L (fun a => hunion ▸ subset_biUnion_of_mem L (mem_univ a)) hdis hr
    hb hn hD hT hw I x y hxy hload

end EG.Routing
