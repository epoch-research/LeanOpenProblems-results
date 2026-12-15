import Submission.Partial74
import Submission.Erdos74Sigma

/-!
# Countably many budgeted odd cycles

This is a 3-chromatic partial result for Erdős 74, not a proof of the
infinite-chromatic conjecture.  All finite distance bounds are with respect to
`Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite` from `Submission.Spec`.
-/

open Filter SimpleGraph

namespace Research74InfiniteThree

universe u

/-- Colorings with a common finite palette glue across the countable sum. -/
theorem sigmaGraph_colorable {V : ℕ → Type u} (H : ∀ i, SimpleGraph (V i))
    (k : ℕ) (hc : ∀ i, (H i).Colorable k) :
    (Research74Sigma.sigmaGraph H).Colorable k := by
  classical
  let c : ∀ i, (H i).Coloring (Fin k) := fun i => (hc i).some
  refine ⟨SimpleGraph.Coloring.mk (fun x => c x.1 x.2) ?_⟩
  intro x y hxy
  obtain ⟨i, a, b, hab, rfl, rfl⟩ :=
    (Research74Sigma.sigmaGraph_adj_iff H x y).mp hxy
  exact (c i).valid hab

/-- A countable union of 3-chromatic graphs is exactly 3-chromatic. -/
theorem sigmaGraph_chromatic_three {V : ℕ → Type u} (H : ∀ i, SimpleGraph (V i))
    (hχ : ∀ i, (H i).chromaticNumber = 3) :
    (Research74Sigma.sigmaGraph H).chromaticNumber = 3 := by
  apply le_antisymm
  · apply (sigmaGraph_colorable H 3 ?_).chromaticNumber_le
    intro i
    apply chromaticNumber_le_iff_colorable.mp
    rw [hχ i]
    norm_num
  · rw [← hχ 0]
    exact chromaticNumber_mono_of_hom (Research74Sigma.sigmaHom H 0)

/-- If all fibers are preconnected, reachability in the sum is exactly
    equality of component indices. -/
theorem sigmaGraph_reachable_iff_fst_eq {V : ℕ → Type u}
    (H : ∀ i, SimpleGraph (V i)) (hconn : ∀ i, (H i).Preconnected)
    (x y : Σ i, V i) :
    (Research74Sigma.sigmaGraph H).Reachable x y ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab p ih =>
      exact (Research74Sigma.sigmaGraph_fst_eq_of_adj H hab).trans ih
  · intro heq
    obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    have hij : i = j := heq
    subst j
    exact (hconn i a b).map (Research74Sigma.sigmaHom H i)

/-- Thus the connected components of the sum are exactly its index fibers. -/
theorem sigmaGraph_component_eq_iff {V : ℕ → Type u}
    (H : ∀ i, SimpleGraph (V i)) (hconn : ∀ i, (H i).Preconnected)
    (x y : Σ i, V i) :
    (Research74Sigma.sigmaGraph H).connectedComponentMk x =
        (Research74Sigma.sigmaGraph H).connectedComponentMk y ↔ x.1 = y.1 := by
  constructor
  · intro h
    exact (sigmaGraph_reachable_iff_fst_eq H hconn x y).mp
      (SimpleGraph.ConnectedComponent.exact h)
  · intro h
    exact SimpleGraph.ConnectedComponent.sound
      ((sigmaGraph_reachable_iff_fst_eq H hconn x y).mpr h)

/-- Select one odd cycle per geometric share of a divergent budget. -/
theorem exists_budgeted_odd_cycles (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    ∃ k : ℕ → ℕ,
      (∀ i, Odd (k i + 3)) ∧
      (∀ i n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (cycleGraph (k i + 3)) n ≤ Research74Sigma.tailMinorant f n / 2 ^ (i + 1)) ∧
      Tendsto (fun i => k i + 3) atTop atTop ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (Research74Sigma.sigmaGraph (fun i => cycleGraph (k i + 3))) n ≤ f n) := by
  classical
  let g := Research74Sigma.tailMinorant f
  have hgmono : Monotone g := Research74Sigma.tailMinorant_mono f
  have hgtend : Tendsto g atTop atTop := Research74Sigma.tailMinorant_tendsto f hf
  have hlocal : ∀ i, ∃ k : ℕ, Odd (k + 3) ∧
      (cycleGraph (k + 3)).chromaticNumber = 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (cycleGraph (k + 3)) n ≤ g n / 2 ^ (i + 1) := by
    intro i
    exact Partial74.odd_cycle_for_eventually_positive _
      ((tendsto_atTop.mp (Research74Sigma.share_tendsto g hgtend i)) 1)
  choose k hodd hχ hbound using hlocal
  have hlengths : Tendsto (fun i => k i + 3) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro B
    refine ⟨g B, ?_⟩
    intro i hi
    have hone : 1 ≤ g (k i + 3) / 2 ^ (i + 1) := by
      simpa [Partial74.odd_cycle_max_eq_one (k i) (hodd i)] using hbound i (k i + 3)
    have hpow : 2 ^ (i + 1) ≤ g (k i + 3) := by
      simpa only [one_mul] using
        (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ (i + 1))).mp hone
    have hindex : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
    by_contra h
    have hle : k i + 3 ≤ B := by omega
    have hmono := hgmono hle
    omega
  refine ⟨k, hodd, hbound, hlengths, ?_⟩
  let H : ∀ i, SimpleGraph (Fin (k i + 3)) := fun i => cycleGraph (k i + 3)
  have hcomp : ∀ i (B : (H i).Subgraph), B.verts.Finite →
      ∃ E : Set (Sym2 (Fin (k i + 3))), E.Finite ∧ E ⊆ B.edgeSet ∧
        (B.deleteEdges E).coe.IsBipartite ∧
          E.ncard ≤ g B.verts.ncard / 2 ^ (i + 1) := by
    intro i B hfin
    exact (Partial74.max_bound_iff (H i) B.verts.ncard
      (g B.verts.ncard / 2 ^ (i + 1))).mp (hbound i B.verts.ncard) B rfl hfin
  intro n
  exact (Research74Sigma.sigmaGraph_maxDist_le_of_geometric_shares H g hgmono hcomp n).trans
    (Research74Sigma.tailMinorant_le f n)

/-- All vertices in the first `m` components. -/
def prefixVerts {V : ℕ → Type u} (m : ℕ) : Set (Σ i, V i) :=
  {x | x.1 < m}

/-- The induced subgraph on the first `m` components. -/
noncomputable def prefixSubgraph {V : ℕ → Type u} (H : ∀ i, SimpleGraph (V i))
    (m : ℕ) : (Research74Sigma.sigmaGraph H).Subgraph :=
  (⊤ : (Research74Sigma.sigmaGraph H).Subgraph).induce (prefixVerts m)

/-- A finite prefix of finite fibers has finitely many vertices. -/
theorem prefixVerts_finite {V : ℕ → Type u} [∀ i, Finite (V i)] (m : ℕ) :
    (prefixVerts (V := V) m).Finite := by
  classical
  let toSigma : (Σ i : Fin m, V i.1) → (Σ i, V i) := fun x => ⟨x.1.1, x.2⟩
  have heq : prefixVerts (V := V) m = Set.range toSigma := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨⟨x.1, hx⟩, x.2⟩, rfl⟩
    · rintro ⟨⟨i, v⟩, rfl⟩
      exact i.2
  rw [heq]
  exact Set.finite_range toSigma

/-- The vertex count of a prefix is the sum of the fiber sizes. -/
theorem prefixVerts_ncard {V : ℕ → Type u} [∀ i, Finite (V i)] (m : ℕ) :
    (prefixVerts (V := V) m).ncard = ∑ i ∈ Finset.range m, Nat.card (V i) := by
  let e : (Σ i : Fin m, V i.1) ≃ prefixVerts (V := V) m :=
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      invFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      left_inv := by rintro ⟨⟨i, hi⟩, v⟩; rfl
      right_inv := by rintro ⟨⟨i, v⟩, hi⟩; rfl }
  calc
    (prefixVerts (V := V) m).ncard = Nat.card (prefixVerts (V := V) m) :=
      (Nat.card_coe_set_eq _).symm
    _ = Nat.card (Σ i : Fin m, V i.1) := (Nat.card_congr e).symm
    _ = ∑ i : Fin m, Nat.card (V i.1) := Nat.card_sigma
    _ = ∑ i ∈ Finset.range m, Nat.card (V i) :=
      Fin.sum_univ_eq_sum_range (fun i => Nat.card (V i)) m


/-- A symmetric index assigned to every unordered pair of sigma vertices.
    For pairs in one fiber this is precisely that fiber's index. -/
def edgeIndex {V : ℕ → Type u} : Sym2 (Σ i, V i) → ℕ :=
  Sym2.lift ⟨fun x y => min x.1 y.1, fun x y => min_comm x.1 y.1⟩

@[simp] theorem edgeIndex_pair {V : ℕ → Type u} (i : ℕ) (a b : V i) :
    edgeIndex s((⟨i, a⟩ : Σ j, V j), ⟨i, b⟩) = i := by
  simp [edgeIndex]

/-- A bipartizing deletion set must contain an edge from each non-bipartite
    component of a finite prefix.  Distinct components give distinct edges. -/
theorem prefix_distance_at_least {V : ℕ → Type u} [∀ i, Finite (V i)]
    (H : ∀ i, SimpleGraph (V i)) (hnot : ∀ i, ¬ (H i).IsBipartite)
    (m : ℕ) :
    m ≤ Erdos74.SimpleGraph.minEdgeDistToBipartite (prefixSubgraph H m) := by
  classical
  let A := prefixSubgraph H m
  have hAfin : A.verts.Finite := by
    simpa [A, prefixSubgraph] using (prefixVerts_finite (V := V) m)
  obtain ⟨E, hEfin, hEsub, hbip, hEeq⟩ := Partial74.finite_min_attained A hAfin
  have hexists : ∀ i : Fin m, ∃ e : Sym2 (Σ i, V i),
      e ∈ E ∧ edgeIndex e = i.1 := by
    intro i
    by_contra h
    have hmiss : ∀ a b : V i.1, s((⟨i.1, a⟩ : Σ j, V j), ⟨i.1, b⟩) ∉ E := by
      intro a b he
      apply h
      exact ⟨_, he, edgeIndex_pair i.1 a b⟩
    have hin : ∀ a : V i.1, (⟨i.1, a⟩ : Σ j, V j) ∈ A.verts := by
      intro a
      exact i.2
    let φ : H i.1 →g (A.deleteEdges E).coe :=
      { toFun := fun a => ⟨⟨i.1, a⟩, hin a⟩
        map_rel' := by
          intro a b hab
          change A.Adj ⟨i.1, a⟩ ⟨i.1, b⟩ ∧
            s((⟨i.1, a⟩ : Σ j, V j), ⟨i.1, b⟩) ∉ E
          refine ⟨?_, hmiss a b⟩
          change i.1 < m ∧ i.1 < m ∧
            (Research74Sigma.sigmaGraph H).Adj ⟨i.1, a⟩ ⟨i.1, b⟩
          exact ⟨i.2, i.2, (Research74Sigma.sigmaGraph_adj_mk H i.1 a b).mpr hab⟩ }
    exact hnot i.1 (hbip.of_hom φ)
  choose e he heidx using hexists
  let φ : Fin m → E := fun i => ⟨e i, he i⟩
  have hinj : Function.Injective φ := by
    intro i j hij
    apply Fin.ext
    have h := congrArg (fun x : E => edgeIndex x.1) hij
    simpa [φ, heidx i, heidx j] using h
  let : Finite E := hEfin
  have hcard := Nat.card_le_card_of_injective φ hinj
  have hcard' : m ≤ E.ncard := by
    simpa only [Nat.card_fin, Nat.card_coe_set_eq] using hcard
  rw [← hEeq]
  exact hcard'

/-- If each component costs at most one deletion, the first `m` components
    together cost at most `m`. -/
theorem prefix_distance_at_most {V : ℕ → Type u} [∀ i, Finite (V i)]
    (H : ∀ i, SimpleGraph (V i))
    (hone : ∀ i (B : (H i).Subgraph), Erdos74.SimpleGraph.minEdgeDistToBipartite B ≤ 1)
    (m : ℕ) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite (prefixSubgraph H m) ≤ m := by
  classical
  let A := prefixSubgraph H m
  have hAfin : A.verts.Finite := by
    simpa [A, prefixSubgraph] using (prefixVerts_finite (V := V) m)
  let P : ∀ i, (H i).Subgraph := fun i => A.comap (Research74Sigma.sigmaHom H i)
  have hlocal : ∀ i, ∃ E : Set (Sym2 (V i)), E.Finite ∧ E ⊆ (P i).edgeSet ∧
      ((P i).deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ 1 := by
    intro i
    obtain ⟨E, hfin, hsub, hbip, heq⟩ := Partial74.finite_min_attained (P i)
      (Research74Sigma.fiber_verts_finite H A hAfin i)
    exact ⟨E, hfin, hsub, hbip, heq.trans_le (hone i (P i))⟩
  choose Es hfinite hsub hbip hcard using hlocal
  have hzero : ∀ i ∉ Finset.range m, Es i = ∅ := by
    intro i hi
    have hPv : (P i).verts = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      have hlt : i < m := ha
      exact hi (Finset.mem_range.mpr hlt)
    have hbot : P i = ⊥ := (Subgraph.eq_bot_iff_verts_eq_empty _).mpr hPv
    apply Set.eq_empty_of_subset_empty
    have hs := hsub i
    rw [hbot] at hs
    simpa using hs
  have hlift := (Research74Sigma.liftedDeletions_finite_card_le Es (Finset.range m)
    (fun i _ => hfinite i) hzero).2
  have hmem : (Research74Sigma.liftedDeletions Es).ncard ∈
      Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
    ⟨Research74Sigma.liftedDeletions Es,
      Research74Sigma.liftedDeletions_subset H A Es hsub,
      Research74Sigma.bipartite_of_fiber_bipartizations H A Es hbip, rfl⟩
  calc
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
        (Research74Sigma.liftedDeletions Es).ncard := Nat.sInf_le hmem
    _ ≤ ∑ i ∈ Finset.range m, (Es i).ncard := hlift
    _ ≤ ∑ _i ∈ Finset.range m, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hcard i
    _ = m := by simp

/-- The first `m` odd cycle components have deletion distance exactly `m`. -/
theorem odd_cycle_prefix_distance (k : ℕ → ℕ) (hodd : ∀ i, Odd (k i + 3)) (m : ℕ) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite
      (prefixSubgraph (fun i => cycleGraph (k i + 3)) m) = m := by
  let H : ∀ i, SimpleGraph (Fin (k i + 3)) := fun i => cycleGraph (k i + 3)
  apply le_antisymm
  · exact prefix_distance_at_most H (fun i B => Partial74.cycle_subgraph_min_le_one (k i) B) m
  · apply prefix_distance_at_least H _ m
    intro i hbip
    have hχ := chromaticNumber_cycleGraph_of_odd (k i + 3) (by omega) (hodd i)
    have hle := hbip.chromaticNumber_le
    change (cycleGraph (k i + 3)).chromaticNumber ≤ (2 : ℕ∞) at hle
    rw [hχ] at hle
    norm_num at hle

/-- Infinitely many finite non-bipartite components force the specification's
    finite-subgraph edge distances to be unbounded. -/
theorem sigmaGraph_distances_unbounded {V : ℕ → Type u} [∀ i, Finite (V i)]
    (H : ∀ i, SimpleGraph (V i)) (hnot : ∀ i, ¬ (H i).IsBipartite) :
    ∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      (Research74Sigma.sigmaGraph H) n := by
  intro m
  let A := prefixSubgraph H m
  have hAfin : A.verts.Finite := by
    simpa [A, prefixSubgraph] using (prefixVerts_finite (V := V) m)
  exact ⟨A.verts.ncard, (prefix_distance_at_least H hnot m).trans
    (Partial74.min_le_max A hAfin)⟩

/-- In fact, no finite set of edges bipartizes the entire sigma graph. -/
theorem sigmaGraph_no_finite_bipartization {V : ℕ → Type u} [∀ i, Finite (V i)]
    (H : ∀ i, SimpleGraph (V i)) (hnot : ∀ i, ¬ (H i).IsBipartite)
    (E : Set (Sym2 (Σ i, V i))) (hEfin : E.Finite) :
    ¬ ((Research74Sigma.sigmaGraph H).deleteEdges E).IsBipartite := by
  intro hbip
  have hlower := prefix_distance_at_least H hnot (E.ncard + 1)
  have hupper := Partial74.subgraph_min_le_of_bipartite_cut
    (Research74Sigma.sigmaGraph H) E hEfin hbip (prefixSubgraph H (E.ncard + 1))
  omega

/-- A witness theorem that exposes the actual family of odd cycles.  The
    `m`-component prefix is a concrete finite subgraph witnessing distance at
    least `m`. -/
theorem budgeted_odd_cycle_union (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    ∃ k : ℕ → ℕ,
      (∀ i, Odd (k i + 3)) ∧
      (∀ i n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (cycleGraph (k i + 3)) n ≤ Research74Sigma.tailMinorant f n / 2 ^ (i + 1)) ∧
      Tendsto (fun i => k i + 3) atTop atTop ∧
      let H : ∀ i, SimpleGraph (Fin (k i + 3)) := fun i => cycleGraph (k i + 3)
      (∀ i, (H i).Connected) ∧
      (∀ x y : Σ i, Fin (k i + 3),
        (Research74Sigma.sigmaGraph H).connectedComponentMk x =
          (Research74Sigma.sigmaGraph H).connectedComponentMk y ↔ x.1 = y.1) ∧
      (Research74Sigma.sigmaGraph H).chromaticNumber = 3 ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (Research74Sigma.sigmaGraph H) n ≤ f n) ∧
      (∀ m, Erdos74.SimpleGraph.minEdgeDistToBipartite (prefixSubgraph H m) = m) ∧
      (∀ m, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (Research74Sigma.sigmaGraph H) (∑ i ∈ Finset.range m, (k i + 3))) ∧
      (∀ E : Set (Sym2 (Σ i, Fin (k i + 3))), E.Finite →
        ¬ ((Research74Sigma.sigmaGraph H).deleteEdges E).IsBipartite) := by
  classical
  obtain ⟨k, hodd, hshare, hlengths, hbudget⟩ := exists_budgeted_odd_cycles f hf
  let H : ∀ i, SimpleGraph (Fin (k i + 3)) := fun i => cycleGraph (k i + 3)
  have hconnected : ∀ i, (H i).Connected := by
    intro i
    simpa [H, Nat.add_assoc] using (cycleGraph_connected (n := k i + 2))
  have hcomponents : ∀ x y : Σ i, Fin (k i + 3),
      (Research74Sigma.sigmaGraph H).connectedComponentMk x =
        (Research74Sigma.sigmaGraph H).connectedComponentMk y ↔ x.1 = y.1 :=
    sigmaGraph_component_eq_iff H (fun i => (hconnected i).preconnected)
  have hχ : ∀ i, (H i).chromaticNumber = 3 := by
    intro i
    exact chromaticNumber_cycleGraph_of_odd _ (by omega) (hodd i)
  have hnot : ∀ i, ¬ (H i).IsBipartite := by
    intro i hc
    have hle := hc.chromaticNumber_le
    rw [hχ i] at hle
    norm_num at hle
  refine ⟨k, hodd, hshare, hlengths, hconnected, hcomponents,
    sigmaGraph_chromatic_three H hχ, hbudget, odd_cycle_prefix_distance k hodd, ?_,
    sigmaGraph_no_finite_bipartization H hnot⟩
  intro m
  have hfin : (prefixSubgraph H m).verts.Finite := by
    simpa [prefixSubgraph] using (prefixVerts_finite (V := fun i => Fin (k i + 3)) m)
  have hcard : (prefixSubgraph H m).verts.ncard = ∑ i ∈ Finset.range m, (k i + 3) := by
    simpa [prefixSubgraph] using (prefixVerts_ncard (V := fun i => Fin (k i + 3)) m)
  have h := Partial74.min_le_max (prefixSubgraph H m) hfin
  rw [odd_cycle_prefix_distance k hodd m, hcard] at h
  exact h

/-- Every divergent budget admits a countably infinite disjoint union of odd
    cycles, of chromatic number exactly three, whose finite-subgraph deletion
    distances are bounded by the budget and nevertheless unbounded. -/
theorem countable_three_chromatic_unbounded_distances (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) :
    ∃ (V : Type) (G : SimpleGraph V), Countable V ∧ Infinite V ∧
      G.chromaticNumber = 3 ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  classical
  obtain ⟨k, _, _, _, _, _, hχ, hbudget, _, hprefix, _⟩ := budgeted_odd_cycle_union f hf
  let H : ∀ i, SimpleGraph (Fin (k i + 3)) := fun i => cycleGraph (k i + 3)
  have hinf : Infinite (Σ i, Fin (k i + 3)) := by
    apply Infinite.of_injective (fun i : ℕ => ⟨i, (⟨0, by omega⟩ : Fin (k i + 3))⟩)
    intro i j h
    exact congrArg Sigma.fst h
  refine ⟨Σ i, Fin (k i + 3), Research74Sigma.sigmaGraph H, inferInstance,
    hinf, hχ, hbudget, ?_⟩
  intro m
  exact ⟨∑ i ∈ Finset.range m, (k i + 3), hprefix m⟩

/-- The same theorem with the vertex type fixed to `ℕ`.  The graph is
    isomorphic to the above disjoint union of odd cycles. -/
theorem three_chromatic_unbounded_distances_on_nat (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 3 ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  classical
  obtain ⟨V, G, hcount, hinf, hχ, hbudget, hunbounded⟩ :=
    countable_three_chromatic_unbounded_distances f hf
  let : Countable V := hcount
  let : Infinite V := hinf
  let e : ℕ ≃ V := Classical.choice (inferInstance : Nonempty (ℕ ≃ V))
  let J : SimpleGraph ℕ := G.comap e
  let iso : J ≃g G := SimpleGraph.Iso.comap e G
  refine ⟨J, (chromaticNumber_congr iso).trans hχ, ?_, ?_⟩
  · intro n
    exact Partial74.embedding_preserves_max iso.toEmbedding n (f n) (hbudget n)
  · intro m
    obtain ⟨n, hmn⟩ := hunbounded m
    refine ⟨n, hmn.trans ?_⟩
    exact Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)

/-- The budget also yields an explicit finite bipartizing edge set for every
    finite subgraph, including non-induced subgraphs. -/
theorem three_chromatic_with_finite_bipartizations_on_nat (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 3 ∧
      (∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 ℕ), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  obtain ⟨G, hχ, hbudget, hunbounded⟩ := three_chromatic_unbounded_distances_on_nat f hf
  refine ⟨G, hχ, ?_, hunbounded⟩
  intro A hfin
  exact (Partial74.max_bound_iff G A.verts.ncard (f A.verts.ncard)).mp
    (hbudget A.verts.ncard) A rfl hfin

#print axioms Research74InfiniteThree.sigmaGraph_component_eq_iff
#print axioms Research74InfiniteThree.exists_budgeted_odd_cycles
#print axioms Research74InfiniteThree.prefix_distance_at_least
#print axioms Research74InfiniteThree.odd_cycle_prefix_distance
#print axioms Research74InfiniteThree.sigmaGraph_no_finite_bipartization
#print axioms Research74InfiniteThree.budgeted_odd_cycle_union
#print axioms Research74InfiniteThree.countable_three_chromatic_unbounded_distances
#print axioms Research74InfiniteThree.three_chromatic_unbounded_distances_on_nat
#print axioms Research74InfiniteThree.three_chromatic_with_finite_bipartizations_on_nat

end Research74InfiniteThree
