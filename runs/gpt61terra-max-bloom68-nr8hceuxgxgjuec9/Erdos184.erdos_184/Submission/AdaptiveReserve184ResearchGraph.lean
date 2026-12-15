import Mathlib

/-!
# Graph-level odd-reservoir obstruction

This file formalizes the unconditional graph theorem from Section 2 of
`AdaptiveReserve184Research.md`, not the unrestricted Erdős 184 conjecture.
The final theorem takes an explicit edge partition into source walks and
cycles, and explicit edge-disjoint links; their vertices may intersect.
It proves incompatibility with an all-odd reserve under the degree, girth,
and edge-count hypotheses, with no bound on the number of source pieces or
reserve edges.  The old arithmetic-only check remains in the companion file.
-/

open scoped BigOperators
namespace AdaptiveReserve184ResearchGraph

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V}

theorem paths_ne_of_edge_disjoint {u v : V} {P Q : G.Walk u v}
    (hends : u ≠ v) (hdis : Disjoint P.edges.toFinset Q.edges.toFinset) : P ≠ Q := by
  intro heq
  have hempty : P.edges ≠ [] := by
    intro h
    exact hends ((SimpleGraph.Walk.edges_eq_nil.mp h).eq)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil P.edges hempty
  have hp : e ∈ P.edges.toFinset := by simpa using he
  have hq : e ∈ Q.edges.toFinset := by simpa [← heq] using he
  exact (Finset.disjoint_left.mp hdis) hp hq

theorem disjoint_paths_charge {u v : V} {P Q : G.Walk u v} (g : ℕ)
    (hends : u ≠ v) (hp : P.IsPath) (hq : Q.IsPath)
    (hdis : Disjoint P.edges.toFinset Q.edges.toFinset)
    (hgirth : ∀ (w : V) (C : G.Walk w w), C.IsCycle → g ≤ C.length) :
    g ≤ P.length + Q.length := by
  have hne : P ≠ Q := paths_ne_of_edge_disjoint hends hdis
  obtain ⟨w, _, _, C, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  exact (hgirth w C hc).trans hcl



/-- The number of edges of a finite edge set incident to a vertex. -/
def ideg (E : Finset (Sym2 V)) (x : V) : ℕ :=
  (E.filter fun e => x ∈ e).card

/-- Number of endpoint occurrences of `x` in a path from `u` to `v`. -/
def endpoint (u v x : V) : ℕ := (if x = u then 1 else 0) + (if x = v then 1 else 0)

theorem endpoint_le_one {u v x : V} (hends : u ≠ v) : endpoint u v x ≤ 1 := by
  unfold endpoint
  split_ifs with hu hv <;> simp_all

theorem walk_incidence_mod {u v x : V} {P : G.Walk u v} (ht : P.IsTrail)
    (hends : u ≠ v) : ideg P.edges.toFinset x % 2 = endpoint u v x := by
  have hcount : ideg P.edges.toFinset x = P.edges.countP (fun e => x ∈ e) := by
    exact ht.edges_nodup.card_eq_countP
  have hlogic : ideg P.edges.toFinset x % 2 = 0 ↔ x ≠ u ∧ x ≠ v := by
    have h := ht.even_countP_edges_iff x
    rw [Nat.even_iff, ← hcount] at h
    simpa [hends] using h
  by_cases hu : x = u
  · have hv : x ≠ v := by
      intro h
      exact hends (hu.symm.trans h)
    have hn : ideg P.edges.toFinset x % 2 ≠ 0 := by
      intro h
      exact (hlogic.mp h).1 hu
    have hm := Nat.mod_two_eq_zero_or_one (ideg P.edges.toFinset x)
    simp only [endpoint, if_pos hu, if_neg hv, Nat.add_zero]
    omega
  · by_cases hv : x = v
    · have hn : ideg P.edges.toFinset x % 2 ≠ 0 := by
        intro h
        exact (hlogic.mp h).2 hv
      have hm := Nat.mod_two_eq_zero_or_one (ideg P.edges.toFinset x)
      simp only [endpoint, if_neg hu, if_pos hv, Nat.zero_add]
      omega
    · have hz := hlogic.mpr ⟨hu, hv⟩
      simpa [endpoint, hu, hv] using hz

theorem walk_incidence_modeq {u v x : V} {P : G.Walk u v} (ht : P.IsTrail)
    (hends : u ≠ v) : ideg P.edges.toFinset x ≡ endpoint u v x [MOD 2] := by
  change ideg P.edges.toFinset x % 2 = endpoint u v x % 2
  rw [walk_incidence_mod ht hends]
  have hl := endpoint_le_one (x := x) hends
  rw [Nat.mod_eq_of_lt (by omega)]

theorem endpoint_le_walk_incidence {u v x : V} {P : G.Walk u v} (ht : P.IsTrail)
    (hends : u ≠ v) : endpoint u v x ≤ ideg P.edges.toFinset x := by
  rw [← walk_incidence_mod ht hends]
  exact Nat.mod_le _ _

theorem ideg_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) (x : V) : ideg A x ≤ ideg B x := by
  apply Finset.card_le_card
  exact Finset.filter_subset_filter (fun e => x ∈ e) h

theorem ideg_union {A B : Finset (Sym2 V)} (h : Disjoint A B) (x : V) :
    ideg (A ∪ B) x = ideg A x + ideg B x := by
  unfold ideg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem ideg_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → Finset (Sym2 V)) (h : (s : Set ι).PairwiseDisjoint F) (x : V) :
    ideg (s.biUnion F) x = ∑ i ∈ s, ideg (F i) x := by
  unfold ideg
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro i hi j hj hij
  exact (h hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem endpoint_sum [Fintype V] (u v : V) : ∑ x : V, endpoint u v x = 2 := by
  simp [endpoint, Finset.sum_add_distrib]


variable [Fintype V] [DecidableRel G.Adj]

/-- Incidence counting agrees with Mathlib's usual graph degree. -/
theorem ideg_graph (x : V) : ideg G.edgeFinset x = G.degree x := by
  rw [← G.card_incidenceFinset_eq_degree x, G.incidenceFinset_eq_filter x]
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
/-- Triangle-freeness implies that every simple cycle has at least four edges. -/
theorem triangle_free_girth_four
    (htriangle : ∀ x y z : V, ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj z x)) :
    ∀ (w : V) (C : G.Walk w w), C.IsCycle → 4 ≤ C.length := by
  intro w C hC
  have hthree := hC.three_le_length
  by_contra! hlt
  have hlen : C.length = 3 := by omega
  have hclique : ∃ s : Finset V, G.IsNClique 3 s :=
    SimpleGraph.is3Clique_iff_exists_cycle_length_three.mpr ⟨w, C, hC, hlen⟩
  obtain ⟨s, hs⟩ := hclique
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact htriangle x y z ⟨hxy, hyz, hxz.symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- An edge-disjoint union of closed trails, in particular source cycles,
has even incident degree at every vertex. -/
theorem closed_trails_even (q : ℕ) (a : Fin q → V) (C : ∀ i, G.Walk (a i) (a i))
    (htrail : ∀ i, (C i).IsTrail)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i).edges.toFinset (C j).edges.toFinset) :
    ∀ x : V, ideg (Finset.univ.biUnion (fun i => (C i).edges.toFinset)) x % 2 = 0 := by
  intro x
  have hpd : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
      (fun i => (C i).edges.toFinset) := by
    intro i _ j _ hij
    exact hdis i j hij
  rw [ideg_biUnion Finset.univ _ hpd x]
  have hs : (∑ i : Fin q, ideg (C i).edges.toFinset x) ≡
      (∑ _i : Fin q, (0 : ℕ)) [MOD 2] := by
    apply Nat.ModEq.sum
    intro i _
    change ideg (C i).edges.toFinset x % 2 = 0 % 2
    have hcount : ideg (C i).edges.toFinset x =
        (C i).edges.countP (fun e => x ∈ e) := (htrail i).edges_nodup.card_eq_countP
    rw [hcount]
    apply Nat.even_iff.mp
    exact ((htrail i).even_countP_edges_iff x).mpr (by simp)
  simpa [Nat.ModEq] using hs

/-- Separate source/link edge-disjointness and the side containment conditions
imply edge-disjoint unions for distinct source/link pairs. -/
theorem pair_disjointness_from_sides (p : ℕ) (R : Finset (Sym2 V)) (u v : Fin p → V)
    (P Q : ∀ i, G.Walk (u i) (v i))
    (hPside : ∀ i, (P i).edges.toFinset ⊆ G.edgeFinset \ R)
    (hQside : ∀ i, (Q i).edges.toFinset ⊆ R)
    (hPdis : ∀ i j, i ≠ j → Disjoint (P i).edges.toFinset (P j).edges.toFinset)
    (hQdis : ∀ i j, i ≠ j → Disjoint (Q i).edges.toFinset (Q j).edges.toFinset) :
    (∀ i, Disjoint (P i).edges.toFinset (Q i).edges.toFinset) ∧
    (∀ i j, i ≠ j → Disjoint ((P i).edges.toFinset ∪ (Q i).edges.toFinset)
                                 ((P j).edges.toFinset ∪ (Q j).edges.toFinset)) := by
  have cross (i j : Fin p) : Disjoint (P i).edges.toFinset (Q j).edges.toFinset :=
    disjoint_sdiff_self_left.mono (hPside i) (hQside j)
  constructor
  · intro i
    exact cross i i
  · intro i j hij
    apply Finset.disjoint_union_left.mpr
    constructor
    · exact Finset.disjoint_union_right.mpr ⟨hPdis i j hij, cross i j⟩
    · exact Finset.disjoint_union_right.mpr ⟨(cross j i).symm, hQdis i j hij⟩

/-- Girth cost for an entire edge-disjoint family of linked path pairs. -/
theorem family_charge (p g : ℕ) (u v : Fin p → V)
    (P Q : ∀ i, G.Walk (u i) (v i))
    (hends : ∀ i, u i ≠ v i) (hp : ∀ i, (P i).IsPath)
    (hq : ∀ i, (Q i).IsPath)
    (hwithin : ∀ i, Disjoint (P i).edges.toFinset (Q i).edges.toFinset)
    (hacross : ∀ i j, i ≠ j →
      Disjoint ((P i).edges.toFinset ∪ (Q i).edges.toFinset)
               ((P j).edges.toFinset ∪ (Q j).edges.toFinset))
    (hgirth : ∀ (w : V) (C : G.Walk w w), C.IsCycle → g ≤ C.length) :
    g * p ≤ G.edgeFinset.card := by
  let U (i : Fin p) := (P i).edges.toFinset ∪ (Q i).edges.toFinset
  have hpd : ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint U := by
    intro i _ j _ hij
    exact hacross i j hij
  have hcard (i : Fin p) : (U i).card = (P i).length + (Q i).length := by
    change ((P i).edges.toFinset ∪ (Q i).edges.toFinset).card = _
    rw [Finset.card_union_of_disjoint (hwithin i)]
    rw [List.toFinset_card_of_nodup (hp i).isTrail.edges_nodup,
        List.toFinset_card_of_nodup (hq i).isTrail.edges_nodup]
    simp
  have hsub : (Finset.univ.biUnion U) ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
    rcases Finset.mem_union.mp he with he | he
    · exact SimpleGraph.mem_edgeFinset.mpr ((P i).edges_subset_edgeSet (by simpa using he))
    · exact SimpleGraph.mem_edgeFinset.mpr ((Q i).edges_subset_edgeSet (by simpa using he))
  calc
    g * p = ∑ _i : Fin p, g := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin p, ((P i).length + (Q i).length) := by
      apply Finset.sum_le_sum
      intro i _
      exact disjoint_paths_charge g (hends i) (hp i) (hq i) (hwithin i) hgirth
    _ = (Finset.univ.biUnion U).card := by
      rw [Finset.card_biUnion hpd]
      apply Finset.sum_congr rfl
      intro i _
      exact (hcard i).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub


/-- Graph-level obstruction.  `C` is the even-degree leftover of the source
side, so it covers any edge-disjoint family of source cycles, and more.
All path and link intersections at vertices are allowed. -/
theorem no_odd_reserve_graph
    (p g : ℕ) (R C : Finset (Sym2 V)) (u v : Fin p → V)
    (P Q : ∀ i, G.Walk (u i) (v i))
    (hends : ∀ i, u i ≠ v i) (hp : ∀ i, (P i).IsPath)
    (hq : ∀ i, (Q i).IsPath)
    (hwithin : ∀ i, Disjoint (P i).edges.toFinset (Q i).edges.toFinset)
    (hacross : ∀ i j, i ≠ j →
      Disjoint ((P i).edges.toFinset ∪ (Q i).edges.toFinset)
               ((P j).edges.toFinset ∪ (Q j).edges.toFinset))
    (hRsub : R ⊆ G.edgeFinset)
    (hsource : G.edgeFinset \ R = C ∪ Finset.univ.biUnion (fun i => (P i).edges.toFinset))
    (hCdis : Disjoint C (Finset.univ.biUnion (fun i => (P i).edges.toFinset)))
    (hlinksub : Finset.univ.biUnion (fun i => (Q i).edges.toFinset) ⊆ R)
    (hCeven : ∀ x, ideg C x % 2 = 0)
    (hGeven : ∀ x, ideg G.edgeFinset x % 2 = 0)
    (hRodd : ∀ x, ideg R x % 2 = 1)
    (hmax : ∀ x, ideg G.edgeFinset x ≤ 4)
    (hgirth : ∀ (w : V) (W : G.Walk w w), W.IsCycle → g ≤ W.length)
    (hsmall : 2 * G.edgeFinset.card < g * Fintype.card V) : False := by
  let S : Finset (Sym2 V) := Finset.univ.biUnion (fun i => (P i).edges.toFinset)
  let L : Finset (Sym2 V) := Finset.univ.biUnion (fun i => (Q i).edges.toFinset)
  let ep : V → ℕ := fun x => ∑ i : Fin p, endpoint (u i) (v i) x
  have hPdis : ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      (fun i => (P i).edges.toFinset) := by
    intro i _ j _ hij
    exact (hacross i j hij).mono Finset.subset_union_left Finset.subset_union_left
  have hQdis : ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      (fun i => (Q i).edges.toFinset) := by
    intro i _ j _ hij
    exact (hacross i j hij).mono Finset.subset_union_right Finset.subset_union_right
  have hSsub : S ⊆ G.edgeFinset \ R := by
    rw [hsource]
    exact Finset.subset_union_right
  have hSsum (x : V) : ideg S x = ∑ i : Fin p, ideg (P i).edges.toFinset x := by
    exact ideg_biUnion Finset.univ (fun i => (P i).edges.toFinset) hPdis x
  have hLsum (x : V) : ideg L x = ∑ i : Fin p, ideg (Q i).edges.toFinset x := by
    exact ideg_biUnion Finset.univ (fun i => (Q i).edges.toFinset) hQdis x
  have heS (x : V) : ep x ≤ ideg S x := by
    rw [hSsum]
    apply Finset.sum_le_sum
    intro i _
    exact endpoint_le_walk_incidence (hp i).isTrail (hends i)
  have heL (x : V) : ep x ≤ ideg L x := by
    rw [hLsum]
    apply Finset.sum_le_sum
    intro i _
    exact endpoint_le_walk_incidence (hq i).isTrail (hends i)
  have heH (x : V) : ep x ≤ ideg (G.edgeFinset \ R) x :=
    (heS x).trans (ideg_mono hSsub x)
  have heR (x : V) : ep x ≤ ideg R x :=
    (heL x).trans (ideg_mono hlinksub x)
  have hSmod (x : V) : ideg S x % 2 = ep x % 2 := by
    rw [hSsum]
    change Nat.ModEq 2 (∑ i : Fin p, ideg (P i).edges.toFinset x)
      (∑ i : Fin p, endpoint (u i) (v i) x)
    apply Nat.ModEq.sum
    intro i _
    exact walk_incidence_modeq (hp i).isTrail (hends i)
  have hHdeg (x : V) : ideg (G.edgeFinset \ R) x = ideg C x + ideg S x := by
    rw [hsource]
    exact ideg_union hCdis x
  have hGdeg (x : V) : ideg G.edgeFinset x = ideg (G.edgeFinset \ R) x + ideg R x := by
    calc
      ideg G.edgeFinset x = ideg ((G.edgeFinset \ R) ∪ R) x := by
        rw [Finset.sdiff_union_of_subset hRsub]
      _ = ideg (G.edgeFinset \ R) x + ideg R x := ideg_union disjoint_sdiff_self_left x
  have heodd (x : V) : ep x % 2 = 1 := by
    have h1 := hGeven x
    have h2 := hRodd x
    have h3 := hCeven x
    have h4 := hGdeg x
    have h5 := hHdeg x
    have h6 := hSmod x
    omega
  have heone (x : V) : ep x = 1 := by
    have h1 := heodd x
    have h2 := heH x
    have h3 := heR x
    have h4 := hGdeg x
    have h5 := hmax x
    omega
  have htotal : (∑ x : V, ep x) = 2 * p := by
    change (∑ x : V, ∑ i : Fin p, endpoint (u i) (v i) x) = 2 * p
    rw [Finset.sum_comm]
    simp [endpoint_sum, Nat.mul_comm]
  have hn : Fintype.card V = 2 * p := by
    have heq : ep = fun _ => 1 := funext heone
    rw [heq] at htotal
    simpa using htotal
  have hcharge := family_charge p g u v P Q hends hp hq hwithin hacross hgirth
  rw [hn] at hsmall
  nlinarith


/-- The obstruction stated directly for a path/cycle partition and linked
paths.  The indices may be empty; all intersections in vertices are allowed. -/
theorem no_odd_reserve_path_cycle_partition
    (p q g : ℕ) (R : Finset (Sym2 V))
    (u v : Fin p → V) (P Q : ∀ i, G.Walk (u i) (v i))
    (a : Fin q → V) (C : ∀ j, G.Walk (a j) (a j))
    (hends : ∀ i, u i ≠ v i) (hp : ∀ i, (P i).IsPath)
    (hq : ∀ i, (Q i).IsPath) (hc : ∀ j, (C j).IsCycle)
    (hRsub : R ⊆ G.edgeFinset)
    (hsource : G.edgeFinset \ R =
      (Finset.univ.biUnion (fun j => (C j).edges.toFinset)) ∪
      (Finset.univ.biUnion (fun i => (P i).edges.toFinset)))
    (hCdisP : Disjoint (Finset.univ.biUnion (fun j => (C j).edges.toFinset))
      (Finset.univ.biUnion (fun i => (P i).edges.toFinset)))
    (hPdis : ∀ i j, i ≠ j → Disjoint (P i).edges.toFinset (P j).edges.toFinset)
    (hQdis : ∀ i j, i ≠ j → Disjoint (Q i).edges.toFinset (Q j).edges.toFinset)
    (hCdis : ∀ i j, i ≠ j → Disjoint (C i).edges.toFinset (C j).edges.toFinset)
    (hQside : ∀ i, (Q i).edges.toFinset ⊆ R)
    (hGeven : ∀ x, G.degree x % 2 = 0)
    (hRodd : ∀ x, ideg R x % 2 = 1)
    (hmax : ∀ x, G.degree x ≤ 4)
    (hgirth : ∀ (w : V) (W : G.Walk w w), W.IsCycle → g ≤ W.length)
    (hsmall : 2 * G.edgeFinset.card < g * Fintype.card V) : False := by
  let Cset := Finset.univ.biUnion (fun j => (C j).edges.toFinset)
  have hPside (i : Fin p) : (P i).edges.toFinset ⊆ G.edgeFinset \ R := by
    rw [hsource]
    exact (Finset.subset_biUnion_of_mem (fun i => (P i).edges.toFinset)
      (Finset.mem_univ i)).trans Finset.subset_union_right
  have hQsub : Finset.univ.biUnion (fun i => (Q i).edges.toFinset) ⊆ R := by
    intro e he
    obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
    exact hQside i he
  have hboth := pair_disjointness_from_sides p R u v P Q hPside hQside hPdis hQdis
  have hCeven : ∀ x, ideg Cset x % 2 = 0 :=
    closed_trails_even q a C (fun i => (hc i).isCircuit.isTrail) hCdis
  apply no_odd_reserve_graph p g R Cset u v P Q hends hp hq hboth.1 hboth.2 hRsub
    hsource hCdisP hQsub hCeven
  · intro x
    rw [ideg_graph]
    exact hGeven x
  · exact hRodd
  · intro x
    rw [ideg_graph]
    exact hmax x
  · exact hgirth
  · exact hsmall

#print axioms paths_ne_of_edge_disjoint
#print axioms disjoint_paths_charge
#print axioms family_charge
#print axioms triangle_free_girth_four
#print axioms no_odd_reserve_graph
#print axioms closed_trails_even
#print axioms pair_disjointness_from_sides
#print axioms no_odd_reserve_path_cycle_partition
end AdaptiveReserve184ResearchGraph
