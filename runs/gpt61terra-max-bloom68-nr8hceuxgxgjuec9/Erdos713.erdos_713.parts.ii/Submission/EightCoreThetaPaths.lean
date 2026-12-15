import Submission.EightCoreThetaDecomposition

/-!
# Bounded codegrees and length-three paths

In a bipartite theta-free graph with codegrees at most seven, at most 28
non-backtracking three-edge paths have any fixed ordered endpoints. A greedy
matching argument chooses three internally disjoint paths if there were more.
-/
open SimpleGraph
open scoped BigOperators
namespace Erdos713EightCoreTheta
open Erdos713EightCore

open scoped Classical in
/-- A three-path with specified endpoints is recorded by its two internal
    vertices. The nonbacktracking conditions remove the endpoints. -/
noncomputable def pathPairs {V : Type*} [Fintype V] (G : SimpleGraph V) (r t : V) :
    Finset (V × V) := Finset.univ.filter fun p =>
  G.Adj r p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 t ∧ p.2 ≠ r ∧ p.1 ≠ t

open scoped Classical in
@[simp] theorem mem_pathPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r t a b : V} : (a,b) ∈ pathPairs G r t ↔
      G.Adj r a ∧ G.Adj a b ∧ G.Adj b t ∧ b ≠ r ∧ a ≠ t := by
  simp [pathPairs]

open scoped Classical in
/-- At most seven paths can share a given first internal vertex. -/
theorem pathPairs_same_first_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : ∀ u v, u ≠ v → (Erdos713SixVertex.commonNeighbors G u v).card ≤ 7)
    {r t : V} {p : V × V} (hp : p ∈ pathPairs G r t) :
    ((pathPairs G r t).filter (fun q => q.1 = p.1)).card ≤ 7 := by
  classical
  have hp' : G.Adj r p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 t ∧ p.2 ≠ r ∧ p.1 ≠ t := by
    exact (Finset.mem_filter.mp hp).2
  calc
    ((pathPairs G r t).filter (fun q => q.1 = p.1)).card ≤
        (Erdos713SixVertex.commonNeighbors G p.1 t).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hpath : G.Adj r q.1 ∧ G.Adj q.1 q.2 ∧ G.Adj q.2 t ∧
            q.2 ≠ r ∧ q.1 ≠ t := by
          exact (Finset.mem_filter.mp hq'.1).2
        apply (Erdos713SixVertex.mem_commonNeighbors G).mpr
        exact ⟨by simpa only [← hq'.2] using hpath.2.1, hpath.2.2.1.symm⟩
      · intro q hq q' hq' he
        apply Prod.ext
        · exact ((Finset.mem_filter.mp hq).2).trans ((Finset.mem_filter.mp hq').2).symm
        · exact he
    _ ≤ 7 := hc p.1 t hp'.2.2.2.2

open scoped Classical in
/-- At most seven paths can share a given second internal vertex. -/
theorem pathPairs_same_second_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : ∀ u v, u ≠ v → (Erdos713SixVertex.commonNeighbors G u v).card ≤ 7)
    {r t : V} {p : V × V} (hp : p ∈ pathPairs G r t) :
    ((pathPairs G r t).filter (fun q => q.2 = p.2)).card ≤ 7 := by
  classical
  have hp' : G.Adj r p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 t ∧ p.2 ≠ r ∧ p.1 ≠ t := by
    exact (Finset.mem_filter.mp hp).2
  calc
    ((pathPairs G r t).filter (fun q => q.2 = p.2)).card ≤
        (Erdos713SixVertex.commonNeighbors G r p.2).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hpath : G.Adj r q.1 ∧ G.Adj q.1 q.2 ∧ G.Adj q.2 t ∧
            q.2 ≠ r ∧ q.1 ≠ t := by
          exact (Finset.mem_filter.mp hq'.1).2
        apply (Erdos713SixVertex.mem_commonNeighbors G).mpr
        exact ⟨hpath.1, by simpa only [← hq'.2] using hpath.2.1.symm⟩
      · intro q hq q' hq' he
        apply Prod.ext
        · exact he
        · exact ((Finset.mem_filter.mp hq).2).trans ((Finset.mem_filter.mp hq').2).symm
    _ ≤ 7 := hc r p.2 hp'.2.2.2.1.symm

open scoped Classical in
/-- At most fourteen paths can meet a fixed path in either internal vertex. -/
theorem pathPairs_conflict_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : ∀ u v, u ≠ v → (Erdos713SixVertex.commonNeighbors G u v).card ≤ 7)
    {r t : V} {p : V × V} (hp : p ∈ pathPairs G r t) :
    ((pathPairs G r t).filter (fun q => q.1 = p.1 ∨ q.2 = p.2)).card ≤ 14 := by
  classical
  rw [Finset.filter_or]
  have h := Finset.card_union_le ((pathPairs G r t).filter (fun q => q.1 = p.1))
    ((pathPairs G r t).filter (fun q => q.2 = p.2))
  have h1 := pathPairs_same_first_le G hc hp
  have h2 := pathPairs_same_second_le G hc hp
  omega

open scoped Classical in
/-- More than 28 such paths force a three-edge matching between the two
    internal layers, hence a theta subgraph. -/
theorem pathPairs_card_le_twentyEight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G)
    (hc : ∀ u v, u ≠ v → (Erdos713SixVertex.commonNeighbors G u v).card ≤ 7)
    (r t : V) : (pathPairs G r t).card ≤ 28 := by
  classical
  by_contra hn
  have hbig : 28 < (pathPairs G r t).card := by omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < (pathPairs G r t).card)
  let B0 := (pathPairs G r t).filter (fun q => q.1 = p0.1 ∨ q.2 = p0.2)
  have hB0 : B0.card ≤ 14 := pathPairs_conflict_le G hc hp0
  obtain ⟨p1, hp1, hn1⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show B0.card < (pathPairs G r t).card by omega)
  have ha10 : p1.1 ≠ p0.1 := by
    intro h
    exact hn1 (Finset.mem_filter.mpr ⟨hp1, Or.inl h⟩)
  have hb10 : p1.2 ≠ p0.2 := by
    intro h
    exact hn1 (Finset.mem_filter.mpr ⟨hp1, Or.inr h⟩)
  let B1 := (pathPairs G r t).filter (fun q => q.1 = p1.1 ∨ q.2 = p1.2)
  have hB1 : B1.card ≤ 14 := pathPairs_conflict_le G hc hp1
  have hB01 : (B0 ∪ B1).card ≤ 28 := by
    have hh := Finset.card_union_le B0 B1
    omega
  obtain ⟨p2, hp2, hn2⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (B0 ∪ B1).card < (pathPairs G r t).card by omega)
  have hn20 : p2 ∉ B0 := fun h => hn2 (Finset.mem_union_left _ h)
  have hn21 : p2 ∉ B1 := fun h => hn2 (Finset.mem_union_right _ h)
  have ha20 : p2.1 ≠ p0.1 := by
    intro h
    exact hn20 (Finset.mem_filter.mpr ⟨hp2, Or.inl h⟩)
  have hb20 : p2.2 ≠ p0.2 := by
    intro h
    exact hn20 (Finset.mem_filter.mpr ⟨hp2, Or.inr h⟩)
  have ha21 : p2.1 ≠ p1.1 := by
    intro h
    exact hn21 (Finset.mem_filter.mpr ⟨hp2, Or.inl h⟩)
  have hb21 : p2.2 ≠ p1.2 := by
    intro h
    exact hn21 (Finset.mem_filter.mpr ⟨hp2, Or.inr h⟩)
  let x : Fin 3 → V := ![p0.1, p1.1, p2.1]
  let w : Fin 3 → V := ![p0.2, p1.2, p2.2]
  have hx : Function.Injective x := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hw : Function.Injective w := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [w]
  have h0 : G.Adj r p0.1 ∧ G.Adj p0.1 p0.2 ∧ G.Adj p0.2 t ∧ p0.2 ≠ r ∧ p0.1 ≠ t := by
    exact (Finset.mem_filter.mp hp0).2
  have h1 : G.Adj r p1.1 ∧ G.Adj p1.1 p1.2 ∧ G.Adj p1.2 t ∧ p1.2 ≠ r ∧ p1.1 ≠ t := by
    exact (Finset.mem_filter.mp hp1).2
  have h2 : G.Adj r p2.1 ∧ G.Adj p2.1 p2.2 ∧ G.Adj p2.2 t ∧ p2.2 ≠ r ∧ p2.1 ≠ t := by
    exact (Finset.mem_filter.mp hp2).2
  have hpath (i : Fin 3) : G.Adj r (x i) ∧ G.Adj (x i) (w i) ∧
      G.Adj (w i) t ∧ w i ≠ r ∧ x i ≠ t := by
    fin_cases i
    · simpa [x,w] using h0
    · simpa [x,w] using h1
    · simpa [x,w] using h2
  have hrt : r ≠ t := by
    intro he
    have hnot := Erdos713SixVertex.bipartite_not_adj_of_common_neighbor G hbip
      (hpath 0).1 (hpath 0).2.1.symm
    apply hnot
    simpa only [← he] using (hpath 0).2.2.1.symm
  have hxw (i j : Fin 3) : x i ≠ w j := by
    intro he
    have hnot := Erdos713SixVertex.bipartite_not_adj_of_common_neighbor G hbip
      (hpath j).1 (hpath j).2.1.symm
    apply hnot
    simpa only [he] using (hpath i).1
  apply hfree
  exact theta_contained_of_three_paths G r t w x hw hx hrt
    (fun i => (hpath i).2.2.1) (fun i => (hpath i).1)
    (fun i => (hpath i).2.1.symm) (fun i => (hpath i).2.2.2.1)
    (fun i => (hpath i).2.2.2.2) hxw


open scoped Classical in
/-- Every nonbacktracking three-walk is uniquely determined by its endpoint
    and its pair of internal vertices. -/
theorem threePaths_card_le_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    Fintype.card (Erdos713SixVertexGirth.ThreePaths G r) ≤
      ∑ t : V, (pathPairs G r t).card := by
  classical
  let f : Erdos713SixVertexGirth.ThreePaths G r → Σ t : V, (pathPairs G r t) := fun p =>
    ⟨p.2.2.val, ⟨(p.1.val, p.2.1.val), by
      apply (mem_pathPairs G).mpr
      refine ⟨(G.mem_neighborFinset r p.1.val).mp p.1.property, ?_, ?_, ?_, ?_⟩
      · exact (G.mem_neighborFinset p.1.val p.2.1.val).mp (Finset.mem_erase.mp p.2.1.property).2
      · exact (G.mem_neighborFinset p.2.1.val p.2.2.val).mp (Finset.mem_erase.mp p.2.2.property).2
      · exact (Finset.mem_erase.mp p.2.1.property).1
      · exact (Finset.mem_erase.mp p.2.2.property).1.symm⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, ⟨⟨b, hb⟩, ⟨t, ht⟩⟩⟩ ⟨⟨a', ha'⟩, ⟨⟨b', hb'⟩, ⟨t', ht'⟩⟩⟩ he
    have hends := congrArg (fun z : Σ t : V, (pathPairs G r t) => z.1) he
    have hpair := congrArg (fun z : Σ t : V, (pathPairs G r t) => z.2.val) he
    change t = t' at hends
    change (a,b) = (a',b') at hpair
    have haeq : a = a' := congrArg Prod.fst hpair
    have hbeq : b = b' := congrArg Prod.snd hpair
    subst a'
    subst b'
    subst t'
    rfl
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_sigma, Fintype.card_coe] using h

open scoped Classical in
/-- A minimum-degree `d` bounded-codegree theta-free bipartite graph has at
    least `d(d-1)²/28` vertices. -/
theorem bounded_codegree_moore {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G)
    (hc : ∀ u v, u ≠ v → (Erdos713SixVertex.commonNeighbors G u v).card ≤ 7)
    (d : ℕ) (hdeg : ∀ v, d ≤ G.degree v) :
    d * (d - 1) ^ 2 ≤ 28 * Fintype.card V := by
  classical
  let r : V := Classical.choice ‹Nonempty V›
  calc
    d * (d - 1) ^ 2 ≤ Fintype.card (Erdos713SixVertexGirth.ThreePaths G r) :=
      Erdos713SixVertexGirth.threePaths_card_lower G d hdeg r
    _ ≤ ∑ t : V, (pathPairs G r t).card := threePaths_card_le_sum G r
    _ ≤ ∑ _t : V, 28 := by
      apply Finset.sum_le_sum
      intro t _
      exact pathPairs_card_le_twentyEight G hbip hfree hc r t
    _ = 28 * Fintype.card V := by simp [mul_comm]

#print axioms pathPairs_same_first_le
#print axioms pathPairs_same_second_le
#print axioms pathPairs_conflict_le
#print axioms pathPairs_card_le_twentyEight
#print axioms threePaths_card_le_sum
#print axioms bounded_codegree_moore
end Erdos713EightCoreTheta
