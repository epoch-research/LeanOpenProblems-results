import Submission.RootedPowerPadding
import Submission.LowerDensityPower

/-!
# Connection with the general finite-field lower construction

The power introduced here is definitionally the standard power already used
in `LowerDensityPower`.  The dense construction there forbids *all*
sufficiently large labelled rooted powers, even with arbitrary overlaps.  We
upgrade that conclusion to freeness of the exact graph-distinct overlap
family, and hence also to freeness of this one disjoint power.

All displayed asymptotic information is a **lower** bound.  In particular,
the inequality from the family to the single graph cannot be reversed to
obtain a single-graph upper bound.
-/

open Finset
open scoped Classical
open E571TreeCount

namespace E571RootedPower

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The new graph and the existing lower-construction graph have literally
the same vertex type, canonical copies and edge union. -/
theorem graph_eq_standardPowerGraph (T : SimpleGraph W) (U : Finset W) (p : ℕ) :
    graph T U p = E571LowerDensity.standardPowerGraph T U p := rfl

/-- The rooted lower certificate already gives all-`n` dense bipartite hosts
avoiding the whole finite family of genuinely distinct graph-copy unions.
This uses `U` for nonroots and `Uᶜ` for roots. -/
theorem balanced_dense_graphDistinctFamily_all_n
    (T : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hdpos : 1 ≤ d)
    (hdegree : (b * (E571LowerTrdeg.rootIndices U).card + 1) * b ≤ d + 1)
    (hsize : U.card < 2*b) (hno : ∀ w, ∃ w', T.Adj w w') :
    ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N, ∃ H : SimpleGraph (Fin n),
      H.IsBipartite ∧ (∀ K ∈ graphDistinctFamily T Uᶜ p, K.2.Free H) ∧
      n^(2*b - U.card) ≤
        (2^b * (2^(b+1))^(2*b - U.card)) * H.edgeFinset.card^b := by
  classical
  obtain ⟨P, N, hN⟩ := E571LowerDensity.balanced_dense_no_rootedPower_all_n T U b d
    hbalanced hb hbpos hdpos hdegree hsize hno
  refine ⟨P+1, N, by omega, ?_⟩
  intro n hn
  obtain ⟨H, hbip, hfree, hedges⟩ := hN n hn
  have hfreeL : ∀ K ∈ overlapUnionFamily T Uᶜ (P+1), K.2.Free H := by
    apply (family_free_iff_no_power T H Uᶜ (P+1) (by omega)).mpr
    simpa using hfree
  have hfreeG : ∀ K ∈ graphDistinctFamily T Uᶜ (P+1), K.2.Free H := by
    intro K hK
    exact hfreeL K (graphDistinctFamily_subset T Uᶜ (P+1) hK)
  exact ⟨H, hbip, hfreeG, hedges⟩

/-- Under the general lower-construction hypotheses, a fixed bipartite
power and the full graph-distinct family are simultaneously forbidden by
dense bipartite hosts at every sufficiently large order. -/
theorem balanced_dense_family_and_power_all_n
    (T : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hdpos : 1 ≤ d)
    (hdegree : (b * (E571LowerTrdeg.rootIndices U).card + 1) * b ≤ d + 1)
    (hsize : U.card < 2*b) (hU : U.Nonempty) (hno : ∀ w, ∃ w', T.Adj w w')
    (hbipT : T.IsBipartite) :
    ∃ p N : ℕ, 0 < p ∧ (graph T U p).IsBipartite ∧
      ∀ n ≥ N, ∃ H : SimpleGraph (Fin n), H.IsBipartite ∧
        (∀ K ∈ graphDistinctFamily T Uᶜ p, K.2.Free H) ∧ (graph T U p).Free H ∧
        n^(2*b - U.card) ≤
          (2^b * (2^(b+1))^(2*b - U.card)) * H.edgeFinset.card^b := by
  obtain ⟨p, N, hp, hN⟩ := balanced_dense_graphDistinctFamily_all_n T U b d
    hbalanced hb hbpos hdpos hdegree hsize hno
  refine ⟨p, N, hp, graph_bipartite T U p hbipT, ?_⟩
  intro n hn
  obtain ⟨H, hbip, hfamily, hedges⟩ := hN n hn
  exact ⟨H, hbip, hfamily,
    graph_free_of_graphDistinctFamily_free T H U p hp (Or.inr hU) hfamily, hedges⟩

/-- Both the finite-family and single-power extremal numbers have the same
explicit integral lower bound from the construction.  The middle inequality
is the one-way monotonicity supplied by actual family membership. -/
theorem balanced_family_and_power_extremal_lower
    (T : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hdpos : 1 ≤ d)
    (hdegree : (b * (E571LowerTrdeg.rootIndices U).card + 1) * b ≤ d + 1)
    (hsize : U.card < 2*b) (hU : U.Nonempty) (hno : ∀ w, ∃ w', T.Adj w w')
    (hbipT : T.IsBipartite) :
    ∃ p N : ℕ, 0 < p ∧ (graph T U p).IsBipartite ∧ ∀ n ≥ N,
      n^(2*b - U.card) ≤ (2^b * (2^(b+1))^(2*b - U.card)) *
        (graphDistinctExtremalNumber T Uᶜ p n)^b ∧
      graphDistinctExtremalNumber T Uᶜ p n ≤ SimpleGraph.extremalNumber n (graph T U p) ∧
      n^(2*b - U.card) ≤ (2^b * (2^(b+1))^(2*b - U.card)) *
        (SimpleGraph.extremalNumber n (graph T U p))^b := by
  classical
  obtain ⟨p, N, hp, hbip, hN⟩ := balanced_dense_family_and_power_all_n T U b d
    hbalanced hb hbpos hdpos hdegree hsize hU hno hbipT
  refine ⟨p, N, hp, hbip, ?_⟩
  intro n hn
  obtain ⟨H, _, hfamily, _, hedges⟩ := hN n hn
  have hH : H.edgeFinset.card ≤ graphDistinctExtremalNumber T Uᶜ p n := by
    unfold graphDistinctExtremalNumber
    refine @Finset.le_sup ℕ (SimpleGraph (Fin n)) _ _
      {G : SimpleGraph (Fin n) | ∀ K ∈ graphDistinctFamily T Uᶜ p, K.2.Free G}
      (fun G => G.edgeFinset.card) H ?_
    simpa using hfamily
  have hfamilybound : n^(2*b - U.card) ≤ (2^b * (2^(b+1))^(2*b - U.card)) *
      (graphDistinctExtremalNumber T Uᶜ p n)^b := by
    exact hedges.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH b))
  have hmono := graphDistinctExtremalNumber_le_power T U p n hp (Or.inr hU)
  exact ⟨hfamilybound, hmono,
    hfamilybound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmono b))⟩

/-- The polynomial interpolation degree can be selected uniformly; it need
not be supplied as an additional hypothesis. -/
theorem balanced_family_and_power_extremal_lower_exists_degree
    (T : SimpleGraph W) (U : Finset W) (b : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hsize : U.card < 2*b) (hU : U.Nonempty)
    (hno : ∀ w, ∃ w', T.Adj w w') (hbipT : T.IsBipartite) :
    ∃ p N : ℕ, 0 < p ∧ (graph T U p).IsBipartite ∧ ∀ n ≥ N,
      n^(2*b - U.card) ≤ (2^b * (2^(b+1))^(2*b - U.card)) *
        (graphDistinctExtremalNumber T Uᶜ p n)^b ∧
      graphDistinctExtremalNumber T Uᶜ p n ≤ SimpleGraph.extremalNumber n (graph T U p) ∧
      n^(2*b - U.card) ≤ (2^b * (2^(b+1))^(2*b - U.card)) *
        (SimpleGraph.extremalNumber n (graph T U p))^b := by
  let d := (b * (E571LowerTrdeg.rootIndices U).card + 1) * b
  have hdpos : 1 ≤ d := Nat.mul_pos (by omega) hbpos
  have hdegree : (b * (E571LowerTrdeg.rootIndices U).card + 1) * b ≤ d + 1 := by
    dsimp [d]
    omega
  exact balanced_family_and_power_extremal_lower T U b d hbalanced hb hbpos hdpos
    hdegree hsize hU hno hbipT

/-- A single, fixed forbidden graph on an actual `Fin m`.  It is bipartite,
isomorphic to the disjoint power, and is itself isomorphic to a member of
the exact graph-distinct overlap family.  Its displayed extremal estimate
is only a lower bound. -/
theorem balanced_finite_bipartite_power_lower
    (T : SimpleGraph W) (U : Finset W) (b : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hsize : U.card < 2*b) (hU : U.Nonempty)
    (hno : ∀ w, ∃ w', T.Adj w w') (hbipT : T.IsBipartite) :
    ∃ (p m N : ℕ) (H : SimpleGraph (Fin m)),
      0 < p ∧ m = Fintype.card W - U.card + p * U.card ∧
      H.IsBipartite ∧ Nonempty (graph T U p ≃g H) ∧
      (∃ K ∈ graphDistinctFamily T Uᶜ p, Nonempty (H ≃g K.2)) ∧
      ∀ n ≥ N, n^(2*b - U.card) ≤ (2^b * (2^(b+1))^(2*b - U.card)) *
        (SimpleGraph.extremalNumber n H)^b := by
  obtain ⟨p, N, hp, _, hN⟩ := balanced_family_and_power_extremal_lower_exists_degree
    T U b hbalanced hb hbpos hsize hU hno hbipT
  refine ⟨p, (packed T U p hp).1.val, N, (packed T U p hp).2, hp,
    vertex_card U p, packed_bipartite T U p hp hbipT, ⟨packedIso T U p hp⟩, ?_, ?_⟩
  · exact ⟨packed T U p hp, packed_mem_graphDistinctFamily T U p hp (Or.inr hU), ⟨SimpleGraph.Iso.refl⟩⟩
  · intro n hn
    rw [← extremalNumber_power_eq_packed T U p n hp]
    exact (hN n hn).2.2

end E571RootedPower
