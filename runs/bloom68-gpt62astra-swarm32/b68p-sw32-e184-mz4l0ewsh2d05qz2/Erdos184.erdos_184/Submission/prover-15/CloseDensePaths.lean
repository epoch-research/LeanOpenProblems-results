import Submission.RequestWalks
import Submission.ReservoirBatch
import Submission.DenseNumbers
import Submission.DenseProxy

/-! # Closing the internal paths in a semidense block -/
namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

/-- The internal path family, whose endpoints have bounded multiplicity, can be
closed along the prepared ports, proxy pools, and robust reservoir. The return
walks encounter `X` only at their endpoints and use no edge of `G[X]`. -/
theorem close_dense_paths {V : Type*} [Fintype V] (G : SimpleGraph V)
    {A : Finset V} {q : ℕ} (hs : DenseScale (Fintype.card V) q) (D : DenseSetup G A q)
    (X : Finset V) (hX : X ⊆ D.ports) (J : Sym2 (Fin (q^5)) → Finset (Sym2 V))
    (hJ : ∀ c e, e ∈ J c → e ∈ G.edgeSet ∧ e.map D.block = c ∧
      ∀ z ∈ e, z ∈ D.ports ∧ z ∉ X)
    (hL : ∀ c v, ((J c).filter (fun e => v ∈ e)).card ≤ q^42)
    (hcap : ∀ c, min (2 * Fintype.card V) (((G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ X)).filter
      (fun e => e.map D.block = c)).card) ≤ (J c).card)
    {k : ℕ} (a b : Fin k → V) (p : ∀ i, G.Walk (a i) (b i))
    (hk : k ≤ 2 * Fintype.card V) (hpx : ∀ i, ∀ v ∈ (p i).support, v ∈ X)
    (he : ∀ v, (univ.filter (fun i => a i = v)).card + (univ.filter (fun i => b i = v)).card ≤ 4)
    (hpdis : Pairwise (fun i j => Disjoint (p i).edgeSet (p j).edgeSet)) :
    ∃ (r : ∀ i, G.Walk (a i) (b i)),
      Pairwise (fun i j => Disjoint (r i).edgeSet (r j).edgeSet) ∧
      (∀ i v, v ∈ (r i).support → v ∈ X → v = a i ∨ v = b i) ∧
      (∀ i e, e ∈ (r i).edgeSet → ¬ ∀ v ∈ e, v ∈ X) := by
  classical
  let XX := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ X)
  have hpXX (i : Fin k) : (p i).edges.toFinset ⊆ XX := by
    intro e h
    have hm := List.mem_toFinset.mp h
    exact mem_filter.mpr ⟨(G.mem_edgeFinset).mpr ((p i).edges_subset_edgeSet hm),
      fun v hv => hpx i _ (Walk.mem_support_of_mem_edges hm hv)⟩
  have hh : Pairwise (fun i j => Disjoint (p i).edges.toFinset (p j).edges.toFinset) := by
    intro i j h
    simpa only [← Finset.disjoint_coe,Walk.coe_edges_toFinset] using hpdis h
  obtain ⟨c,hc,g,hg,hinj⟩ := route_proxies G D.block p hh XX hpXX J
    (fun c e h => (hJ c e h).2.1) (fun c _ =>
      (min_le_min_right _ (by simpa using hk)).trans (by
        dsimp only [XX]
        convert! hcap c using 1
        congr! 10))
  have oracle : RequestWalk.IntraOracle.{_,_,0} G D.block D.ports D.reservoir
      (Fintype.card (Fin k) * Fintype.card (Fin (q^5)))
      (4 + 2 * (Fintype.card (Sym2 (Fin (q^5))) * q^42)) := by
    intro R _ s t hR hT hCl hLoad
    have hlo := hs.proxyLoad (card_sym2_labels q)
    rw [Nat.mul_assoc] at hlo
    have hcount : Fintype.card R ≤ q^108 := (by simpa only [Fintype.card_fin] using hR : Fintype.card R ≤ k*q^5).trans
      (hs.requestCount hk)
    have hw : 4 * (4 + 2 * (Fintype.card (Sym2 (Fin (q ^ 5))) * q ^ 42)) ≤ q ^ 69 :=
      (Nat.mul_le_mul_left _ hlo).trans (hs.mulPow_le (by decide) (by decide))
    have hF : Fintype.card R * q^27 ≤ q^135 :=
      (Nat.mul_le_mul_right _ hcount).trans (by rw [← pow_add])
    obtain ⟨P,hP,hdis⟩ := route_reservoir_batch G D.block D.ports D.reservoir D.route D.disj
      s t (fun i => (hT i).1) (fun i => (hT i).2) hCl hLoad hw hF
    refine ⟨P,hdis,?_,fun i => (hP i).2.2.2⟩
    intro i v hv
    by_cases hs : v = s i
    · exact .inl hs
    by_cases ht : v = t i
    · exact .inr (.inl ht)
    exact Or.inr (.inr ((hP i).2.2.1 _ hv hs ht))
  obtain ⟨r,hr,hrX,hrE⟩ := RequestWalk.closing_walks G D.block X D.ports D.reservoir
    (Finset.disjoint_left.mpr fun _ hx hu => Finset.disjoint_left.mp D.disj (hX hx) hu) D.disj
    a b (fun i => hX (hpx i _ (p i).start_mem_support)) (fun i => hX (hpx i _ (p i).end_mem_support))
    4 (q^42) he c hc J hL (fun c e h => (hJ c e h).1) (fun c e h => (hJ c e h).2.1)
    (fun c e h => (hJ c e h).2.2) g hg hinj oracle
  refine ⟨r,?_,hrX,?_⟩
  · intro i j hi
    simpa only [← Finset.disjoint_coe,Walk.coe_edges_toFinset] using hr hi
  · intro i e he hXall
    obtain ⟨v,hv,hvX⟩ := hrE i e he
    exact hvX (hXall v hv)

end Erdos184Aux
