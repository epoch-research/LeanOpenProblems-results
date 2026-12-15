import Submission.ThreeSideMain

/-!
# A 2+2 vertex-cover consequence for Erdős 713(ii)

This independent partial theorem does not import `Submission.Spec`.  It assumes
only that the 2-core has a bipartition and a vertex cover with at most two
vertices on each side.  A four-cycle then gives exponent 3/2 by the exceptional
degree theorem.  Without a four-cycle, a pair-count argument forces a side of
size at most three, so the existing three-side classification applies.

It does not assert the unrestricted rational-exponent conjecture.
-/

open SimpleGraph Filter Asymptotics
namespace Erdos713VertexCover

open scoped Classical in
/-- Outside the left part of a vertex cover, all neighbors lie in its right part. -/
theorem neighbors_subset_right_cover {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t A B : Set V}
    (hbip : G.IsBipartiteWith s t) (hA : A ⊆ s) (hB : B ⊆ t)
    (hcover : G.IsVertexCover (A ∪ B)) {v : V} (hv : v ∈ s) (hvA : v ∉ A) :
    G.neighborSet v ⊆ B := by
  intro w hvw
  have hwt : w ∈ t := hbip.mem_of_mem_adj hv hvw
  have hvB : v ∉ B := fun h => (Set.disjoint_left.mp hbip.disjoint hv) (hB h)
  have hwA : w ∉ A := fun h => (Set.disjoint_left.mp hbip.disjoint (hA h)) hwt
  rcases hcover hvw with hvcover | hwcover
  · rcases hvcover with hvA' | hvB'
    · exact (hvA hvA').elim
    · exact (hvB hvB').elim
  · rcases hwcover with hwA' | hwB'
    · exact (hwA hwA').elim
    · exact hwB'

open scoped Classical in
/-- If the opposite cover part has size at most `k`, every degree-`>k` vertex
on this side must itself be in the cover. -/
theorem high_degree_mem_right_cover {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t A B : Set V}
    (hbip : G.IsBipartiteWith s t) (hA : A ⊆ s) (hB : B ⊆ t)
    (hcover : G.IsVertexCover (A ∪ B)) (k : ℕ) (hAcard : A.ncard ≤ k)
    {v : V} (hv : v ∈ t) (hhigh : k < G.degree v) : v ∈ B := by
  by_contra hvB
  have hcover' : G.IsVertexCover (B ∪ A) := by simpa only [Set.union_comm] using hcover
  have hN := neighbors_subset_right_cover G hbip.symm hB hA hcover' hv hvB
  have hcard := Set.ncard_le_ncard hN
  have hdegree : (G.neighborSet v).ncard = G.degree v := by
    simpa only [Set.fintypeCard_eq_ncard] using G.card_neighborSet_eq_degree v
  rw [hdegree] at hcard
  omega

open scoped Classical in
/-- Cardinality version in the exact shape expected by the exceptional-degree
extremal theorem. -/
theorem high_degree_right_card_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t A B : Set V}
    (hbip : G.IsBipartiteWith s t) (hA : A ⊆ s) (hB : B ⊆ t)
    (hcover : G.IsVertexCover (A ∪ B)) (k : ℕ) (hAcard : A.ncard ≤ k) :
    Nat.card {r : t // k < G.degree r.val} ≤ B.ncard := by
  let f : {r : t // k < G.degree r.val} → B := fun r =>
    ⟨r.val.val, high_degree_mem_right_cover G hbip hA hB hcover k hAcard
      r.val.property r.property⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    simpa only [f] using congrArg (fun z : B => z.val) hxy
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hinj

open scoped Classical in
/-- In a minimum-degree-two graph, an opposite cover part of size at most
one forces the entire side into its own cover part. -/
theorem left_subset_cover_of_opposite_cover_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t A B : Set V}
    (hbip : G.IsBipartiteWith s t) (hA : A ⊆ s) (hB : B ⊆ t)
    (hcover : G.IsVertexCover (A ∪ B)) (hBcard : B.ncard ≤ 1)
    (hmin : ∀ v, 2 ≤ G.degree v) : s ⊆ A := by
  intro v hv
  by_contra hvA
  have hsub := neighbors_subset_right_cover G hbip hA hB hcover hv hvA
  have hcard := Set.ncard_le_ncard hsub
  have hd : 2 ≤ (G.neighborSet v).ncard := by
    have heq : (G.neighborSet v).ncard = G.degree v := by
      simpa only [Set.fintypeCard_eq_ncard] using G.card_neighborSet_eq_degree v
    rw [heq]
    exact hmin v
  omega

open scoped Classical in
/-- In a `C₄`-free minimum-degree-two graph, a 2+2 vertex cover forces the
left side to have at most three vertices. -/
theorem left_side_small_of_free_C4 {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t A B : Set V}
    (hbip : G.IsBipartiteWith s t) (hA : A ⊆ s) (hB : B ⊆ t)
    (hcover : G.IsVertexCover (A ∪ B)) (hAcard : A.ncard ≤ 2)
    (hBcard : B.ncard ≤ 2) (hmin : ∀ v, 2 ≤ G.degree v)
    (hfree : (cycleGraph 4).Free G) : s.ncard ≤ 3 := by
  have hd (v : V) : 2 ≤ (G.neighborSet v).ncard := by
    have heq : (G.neighborSet v).ncard = G.degree v := by
      simpa only [Set.fintypeCard_eq_ncard] using G.card_neighborSet_eq_degree v
    rw [heq]
    exact hmin v
  have hdiff : (s \ A).ncard ≤ 1 := by
    by_contra hn
    have hn' : 1 < (s \ A).ncard := by omega
    obtain ⟨x, z, hx, hz, hxz⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hn'
    have hxsub : G.neighborSet x ⊆ B :=
      neighbors_subset_right_cover G hbip hA hB hcover hx.1 hx.2
    have hzsub : G.neighborSet z ⊆ B :=
      neighbors_subset_right_cover G hbip hA hB hcover hz.1 hz.2
    have hxb := Set.ncard_le_ncard hxsub
    have hzb := Set.ncard_le_ncard hzsub
    have hxdegree := hd x
    have hzdegree := hd z
    have hxEq : G.neighborSet x = B :=
      Set.eq_of_subset_of_ncard_le hxsub (by omega)
    have hzEq : G.neighborSet z = B :=
      Set.eq_of_subset_of_ncard_le hzsub (by omega)
    have hB2 : 1 < B.ncard := by omega
    obtain ⟨p, q, hp, hq, hpq⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hB2
    have hxp : G.Adj x p := by change p ∈ G.neighborSet x; simpa only [hxEq] using hp
    have hxq : G.Adj x q := by change q ∈ G.neighborSet x; simpa only [hxEq] using hq
    have hzp : G.Adj z p := by change p ∈ G.neighborSet z; simpa only [hzEq] using hp
    have hzq : G.Adj z q := by change q ∈ G.neighborSet z; simpa only [hzEq] using hq
    exact hfree (Erdos713SixVertex.cycle4_contained_of_quad G hxz hpq
      hxp hzp.symm hzq hxq.symm)
  have hsum := Set.ncard_le_ncard_sdiff_add_ncard s A
  omega

open scoped Classical in
/-- If the bipartite 2-core admits a 2+2 cover and contains a four-cycle,
the original graph has full `Θ(n^(3/2))` growth, with no assumption that a
leading coefficient exists. -/
theorem two_by_two_core_C4_isTheta {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    (s : Set S) (hbip : (G.induce S).IsBipartiteWith s sᶜ)
    (A B : Set S) (hA : A ⊆ s) (hB : B ⊆ sᶜ)
    (hcover : (G.induce S).IsVertexCover (A ∪ B))
    (hAcard : A.ncard ≤ 2) (hBcard : B.ncard ≤ 2)
    (h4 : cycleGraph 4 ⊑ G.induce S) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hh : Nat.card {r : (sᶜ : Set S) // 2 < (G.induce S).degree r.val} ≤ 2 :=
    (high_degree_right_card_le (G.induce S) hbip hA hB hcover 2 hAcard).trans hBcard
  have h4G : cycleGraph 4 ⊑ G :=
    h4.trans (SimpleGraph.Embedding.induce (G := G) S).isContained
  exact Erdos713Exceptional.two_core_exceptional_two_C4_isTheta
    G S hS s sᶜ hbip hh h4G

open scoped Classical in
/-- With a 2+2 cover, the four-cycle-free 2-core is either empty or a
six-cycle. This is a finite structural statement, without asymptotics. -/
theorem two_by_two_C4_free_core_empty_or_C6 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    (s : Set S) (hbip : (G.induce S).IsBipartiteWith s sᶜ)
    (A B : Set S) (hA : A ⊆ s) (hB : B ⊆ sᶜ)
    (hcover : (G.induce S).IsVertexCover (A ∪ B))
    (hAcard : A.ncard ≤ 2) (hBcard : B.ncard ≤ 2)
    (hfree : (cycleGraph 4).Free (G.induce S)) :
    S = ∅ ∨ Nonempty (cycleGraph 6 ≃g G.induce S) := by
  classical
  have hsmall : s.ncard ≤ 3 :=
    left_side_small_of_free_C4 (G.induce S) hbip hA hB hcover
      hAcard hBcard hS.1 hfree
  have hsize : S.ncard ≤ 6 :=
    Erdos713ThreeSideStructure.two_core_order_le_six_of_core_small_side
      G S hS hbip (Or.inl hsmall) hfree
  have hcard : Fintype.card S ≤ 6 := by
    simpa only [Set.fintypeCard_eq_ncard] using hsize
  rcases Erdos713SixVertex.acyclic_or_contains_C4_or_C6
      (G.induce S) hbip.isBipartite hcard with hforest | h4 | h6
  · left
    by_contra hne
    have hsne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv⟩ := hsne
    let : Nonempty S := ⟨⟨v, hv⟩⟩
    obtain ⟨w, hw⟩ := Erdos713Forest.forest_exists_degree_le_one
      (G.induce S) hforest
    have hw2 : 2 ≤ ((G.induce S).neighborSet w).ncard := by
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hS.1 w
    have hw1 : ((G.induce S).neighborSet w).ncard ≤ 1 := by
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hw
    omega
  · exact (hfree h4).elim
  · exact Or.inr (Erdos713SixVertex.cycle6_iso_of_C4_free
      (G.induce S) hbip.isBipartite hcard hfree h6)

open scoped Classical in
/-- **Unconditional Θ classification for a 2+2 core cover.**  If the
original graph has at least two edges, its extremal number has one of the
three stated rational orders, whether or not a sharp leading coefficient
exists. -/
theorem two_by_two_core_isTheta_cases {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    (s : Set S) (hbip : (G.induce S).IsBipartiteWith s sᶜ)
    (A B : Set S) (hA : A ⊆ s) (hB : B ⊆ sᶜ)
    (hcover : (G.induce S).IsVertexCover (A ∪ B))
    (hAcard : A.ncard ≤ 2) (hBcard : B.ncard ≤ 2)
    (hedges : 2 ≤ G.edgeFinset.card) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ)) ∨
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) ∨
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  by_cases h4 : cycleGraph 4 ⊑ G.induce S
  · exact Or.inr (Or.inr (two_by_two_core_C4_isTheta
      G S hS s hbip A B hA hB hcover hAcard hBcard h4))
  · rcases two_by_two_C4_free_core_empty_or_C6
      G S hS s hbip A B hA hB hcover hAcard hBcard h4 with hempty | hcycle
    · left
      let : IsEmpty S := ⟨fun v => by simpa only [hempty, Set.mem_empty_iff_false] using v.property⟩
      have hh : Nat.card {r : (sᶜ : Set S) // 1 < (G.induce S).degree r.val} ≤ 1 := by
        let : IsEmpty {r : (sᶜ : Set S) // 1 < (G.induce S).degree r.val} :=
          ⟨fun r => isEmptyElim r.val.val⟩
        rw [Nat.card_of_isEmpty]
        omega
      exact Erdos713Exceptional.two_core_exceptional_one_isTheta
        G S hS s sᶜ hbip hh hedges
    · right; left
      let e : cycleGraph 6 ≃g G.induce S := Classical.choice hcycle
      have ht : IsTheta atTop (fun n : ℕ => (extremalNumber n (G.induce S) : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
        simpa only [SimpleGraph.extremalNumber_congr_right e] using
          Erdos713SixVertexTheta.cycle6_isTheta
      have hn : (fun n : ℕ => (n : ℝ)) =o[atTop]
          (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
        simpa only [Real.rpow_one] using
          (Erdos713C4Upper.natCast_rpow_isLittleO_of_lt (by norm_num : (1 : ℝ) < 4 / 3))
      have hsuper : (fun n : ℕ => (n : ℝ)) =o[atTop]
          (fun n : ℕ => (extremalNumber n (G.induce S) : ℝ)) :=
        hn.trans_isBigO ht.2
      have heq := LeafPeeling.two_core_equivalent_of_superlinear G S hS hsuper
      exact heq.isTheta.trans ht

open scoped Classical in
/-- **2+2-cover classification.**  A positive sharp extremal power for any
finite graph whose bipartite 2-core has a vertex cover with at most two
vertices on each side has exponent 1, 4/3, or 3/2.  The original graph may
have arbitrarily many peeled leaves and isolated vertices. -/
theorem two_by_two_core_power_exponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    (s : Set S) (hbip : (G.induce S).IsBipartiteWith s sᶜ)
    (A B : Set S) (hA : A ⊆ s) (hB : B ⊆ sᶜ)
    (hcover : (G.induce S).IsVertexCover (A ∪ B))
    (hAcard : A.ncard ≤ 2) (hBcard : B.ncard ≤ 2)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 1 ∨ a = 4 / 3 ∨ a = 3 / 2 := by
  classical
  by_cases h4 : cycleGraph 4 ⊑ G.induce S
  · have hh : Nat.card {r : (sᶜ : Set S) // 2 < (G.induce S).degree r.val} ≤ 2 :=
      (high_degree_right_card_le (G.induce S) hbip hA hB hcover 2 hAcard).trans hBcard
    have ha := Erdos713Exceptional.two_core_exceptional_two_C4_exponent_eq
      G S hS s sᶜ hbip hh h4 hc heq
    exact Or.inr (Or.inr ha)
  · have hsmall : s.ncard ≤ 3 := left_side_small_of_free_C4 (G.induce S)
      hbip hA hB hcover hAcard hBcard hS.1 h4
    by_cases h1 : a = 1
    · exact Or.inl h1
    · have ha : 1 < a := lt_of_le_of_ne
        (Erdos713Exceptional.positive_power_exponent_at_least_one G hc heq) (Ne.symm h1)
      have hcore : IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n (G.induce S) : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ a) :=
        (LeafPeeling.two_core_power_iff G S hS ha (ne_of_gt hc)).mp heq
      obtain ⟨T, hT, _⟩ := LeafPeeling.exists_unique_two_core (G.induce S)
      have hcases := (Erdos713ThreeSideMain.three_side_C4_free_core_exponent
        (G.induce S) T hT hbip (Or.inl hsmall) h4 hc hcore).2
      rcases hcases with h1' | ⟨_, h43⟩
      · exact Or.inl h1'
      · exact Or.inr (Or.inl h43)

open scoped Classical in
/-- The preceding exponent classification implies rationality, under the
same explicit 2+2 cover hypothesis. -/
theorem two_by_two_core_rationality {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    (s : Set S) (hbip : (G.induce S).IsBipartiteWith s sᶜ)
    (A B : Set S) (hA : A ⊆ s) (hB : B ⊆ sᶜ)
    (hcover : (G.induce S).IsVertexCover (A ∪ B))
    (hAcard : A.ncard ≤ 2) (hBcard : B.ncard ≤ 2)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases two_by_two_core_power_exponent G S hS s hbip A B hA hB hcover
    hAcard hBcard hc heq with h1 | h43 | h32
  · exact ⟨1, by norm_num [h1]⟩
  · exact ⟨4 / 3, by norm_num [h43]⟩
  · exact ⟨3 / 2, by norm_num [h32]⟩

open scoped Classical in
/-- An irrational sharp-power witness cannot have a core vertex cover of
size below four. More strongly, any cover with at most four vertices must
be exactly one full side of a four-vertex bipartition. -/
theorem irrational_four_cover_is_full_side {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    (s : Set S) (hbip : (G.induce S).IsBipartiteWith s sᶜ)
    (A B : Set S) (hA : A ⊆ s) (hB : B ⊆ sᶜ)
    (hcover : (G.induce S).IsVertexCover (A ∪ B))
    (hsum : A.ncard + B.ncard ≤ 4)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    (A = s ∧ B = ∅ ∧ s.ncard = 4) ∨
      (B = sᶜ ∧ A = ∅ ∧ (sᶜ : Set S).ncard = 4) := by
  classical
  have hlarge := Erdos713ThreeSideMain.irrational_power_core_bipartition_sides_large
    G S hS hc heq hirr s sᶜ hbip
  by_cases hAsmall : A.ncard ≤ 2
  · by_cases hBsmall : B.ncard ≤ 2
    · exact (hirr (two_by_two_core_rationality G S hS s hbip A B hA hB hcover
        hAsmall hBsmall hc heq)).elim
    · have hAone : A.ncard ≤ 1 := by omega
      have hcover' : (G.induce S).IsVertexCover (B ∪ A) := by
        simpa only [Set.union_comm] using hcover
      have hsub : sᶜ ⊆ B := left_subset_cover_of_opposite_cover_le_one
        (G.induce S) hbip.symm hB hA hcover' hAone hS.1
      have hBsub := Set.ncard_le_ncard hsub
      have hBeq : B = sᶜ := Set.Subset.antisymm hB hsub
      have hA0 : A.ncard = 0 := by omega
      have hAempty : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).mp hA0
      have hB4 : (sᶜ : Set S).ncard = 4 := by omega
      exact Or.inr ⟨hBeq, hAempty, hB4⟩
  · have hBone : B.ncard ≤ 1 := by omega
    have hsub : s ⊆ A := left_subset_cover_of_opposite_cover_le_one
      (G.induce S) hbip hA hB hcover hBone hS.1
    have hAsub := Set.ncard_le_ncard hsub
    have hAeq : A = s := Set.Subset.antisymm hA hsub
    have hB0 : B.ncard = 0 := by omega
    have hBempty : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hB0
    have hA4 : s.ncard = 4 := by omega
    exact Or.inl ⟨hAeq, hBempty, hA4⟩

open scoped Classical in
/-- The preceding conclusion stated for an arbitrary vertex cover rather
than two pre-split parts. -/
theorem irrational_small_cover_is_full_side {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    (s : Set S) (hbip : (G.induce S).IsBipartiteWith s sᶜ)
    (C : Set S) (hcover : (G.induce S).IsVertexCover C) (hC : C.ncard ≤ 4)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    (C = s ∧ s.ncard = 4) ∨ (C = sᶜ ∧ (sᶜ : Set S).ncard = 4) := by
  classical
  let A : Set S := C ∩ s
  let B : Set S := C \ s
  have hsplit : A ∪ B = C := by
    simpa only [A, B] using Set.inter_union_sdiff C s
  have hA : A ⊆ s := Set.inter_subset_right
  have hB : B ⊆ sᶜ := by
    intro v hv
    exact hv.2
  have hcover' : (G.induce S).IsVertexCover (A ∪ B) := by
    rw [hsplit]
    exact hcover
  have hsum : A.ncard + B.ncard ≤ 4 := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard C s
    change A.ncard + B.ncard = C.ncard at h
    omega
  rcases irrational_four_cover_is_full_side G S hS s hbip A B hA hB
      hcover' hsum hc heq hirr with ⟨hAeq, hBeq, hs⟩ | ⟨hBeq, hAeq, hs⟩
  · left
    refine ⟨?_, hs⟩
    calc
      C = A ∪ B := hsplit.symm
      _ = s := by rw [hAeq, hBeq]; simp
  · right
    refine ⟨?_, hs⟩
    calc
      C = A ∪ B := hsplit.symm
      _ = sᶜ := by rw [hAeq, hBeq]; simp

open scoped Classical in
/-- Every vertex cover of an irrational witness's 2-core has at least four
vertices; if both sides have at least five, every cover has at least five. -/
theorem irrational_core_vertex_cover_lower {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    (s : Set S) (hbip : (G.induce S).IsBipartiteWith s sᶜ)
    (C : Set S) (hcover : (G.induce S).IsVertexCover C)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    4 ≤ C.ncard ∧ (5 ≤ s.ncard → 5 ≤ (sᶜ : Set S).ncard → 5 ≤ C.ncard) := by
  constructor
  · by_contra hlt
    have hC : C.ncard ≤ 4 := by omega
    rcases irrational_small_cover_is_full_side G S hS s hbip C hcover hC hc heq hirr with
      ⟨hCeq, hs⟩ | ⟨hCeq, hs⟩
    · rw [hCeq] at hlt
      omega
    · rw [hCeq] at hlt
      omega
  · intro hleft hright
    by_contra hlt
    have hC : C.ncard ≤ 4 := by omega
    rcases irrational_small_cover_is_full_side G S hS s hbip C hcover hC hc heq hirr with
      ⟨_, hs⟩ | ⟨_, hs⟩ <;> omega

#print axioms neighbors_subset_right_cover
#print axioms high_degree_right_card_le
#print axioms left_subset_cover_of_opposite_cover_le_one
#print axioms left_side_small_of_free_C4
#print axioms two_by_two_core_C4_isTheta
#print axioms two_by_two_C4_free_core_empty_or_C6
#print axioms two_by_two_core_isTheta_cases
#print axioms two_by_two_core_power_exponent
#print axioms two_by_two_core_rationality
#print axioms irrational_four_cover_is_full_side
#print axioms irrational_small_cover_is_full_side
#print axioms irrational_core_vertex_cover_lower

end Erdos713VertexCover
