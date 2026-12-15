import Submission.ThetaFamilyApexEmbedding

/-!
# A universal heavy-neighborhood counting estimate

We use Turán's theorem inside each neighborhood and double-count the
remaining light two-walks.  The conclusion is a reusable `O(n^(3/2))`
bound under an explicit, hereditary heavy-neighborhood clique obstruction.
This is weaker than the Faudree–Simonovits exponent at lengths above two.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ThetaFamilyApex

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The auxiliary graph of pairs with at least `q` common neighbors. -/
noncomputable def heavyGraph (q : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ q ≤ #(E571ThetaFamilyThreeUpper.common G x y)
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    simpa only [E571ThetaFamilyThreeUpper.common, Finset.inter_comm] using h.2⟩
  loopless := ⟨by intro x; simp⟩

@[simp] theorem heavyGraph_adj (q : ℕ) (x y : V) :
    (heavyGraph G q).Adj x y ↔ x ≠ y ∧ q ≤ #(E571ThetaFamilyThreeUpper.common G x y) := Iff.rfl

/-- The common, multiplicative form of Turán's clique-free bound. -/
theorem cliqueFree_mul_edges_le (r : ℕ) (hr : 0 < r) (h : G.CliqueFree (r+1)) :
    2*r*#G.edgeFinset ≤ (r-1)*(Fintype.card V)^2 := by
  classical
  obtain ⟨H, _, hH⟩ := SimpleGraph.exists_isTuranMaximal (V := V) (r := r) hr
  have hbound : #G.edgeFinset ≤ #H.edgeFinset := hH.2 h
  obtain ⟨iso⟩ := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph hr).mp hH
  rw [iso.card_edgeFinset_eq] at hbound
  exact (Nat.mul_le_mul_left (2*r) hbound).trans SimpleGraph.mul_card_edgeFinset_turanGraph_le

/-- Counting ordered adjacent pairs is the handshaking sum. -/
theorem ordered_adjacent_pairs :
    #((univ : Finset (V × V)).filter fun xy => G.Adj xy.1 xy.2) = 2*#G.edgeFinset := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  calc
    (∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0) = ∑ x : V, G.degree x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.card_filter]
      simpa only [G.neighborFinset_eq_filter] using G.card_neighborFinset_eq_degree x
    _ = 2*#G.edgeFinset := G.sum_degrees_eq_twice_card_edges

/-- Ordered light pairs of neighbors of `z`; equal pairs are light. -/
noncomputable def lightPairs (q : ℕ) (z : V) : Finset (V × V) :=
  univ.filter fun xy => G.Adj z xy.1 ∧ G.Adj z xy.2 ∧ ¬ (heavyGraph G q).Adj xy.1 xy.2

/-- A clique-free heavy graph on the neighborhood forces many light pairs. -/
theorem degree_sq_le_lightPairs (q r : ℕ) (hr : 0 < r) (z : V)
    (hclique : ((heavyGraph G q).induce (G.neighborSet z)).CliqueFree (r+1)) :
    (G.degree z)^2 ≤ r * #(lightPairs G q z) := by
  classical
  let U := G.neighborSet z
  let H : SimpleGraph U := (heavyGraph G q).induce U
  let localLight : Finset (U × U) := univ.filter fun xy => ¬ H.Adj xy.1 xy.2
  let pairVal : U × U ↪ V × V :=
    (Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _)
  have hmap : localLight.map pairVal = lightPairs G q z := by
    ext xy
    rcases xy with ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩, hab, he⟩ := Finset.mem_map.mp h
      have ha : G.Adj z a.val := a.property
      have hb : G.Adj z b.val := b.property
      have hn := (Finset.mem_filter.mp hab).2
      have he1 : a.val = x := congrArg Prod.fst he
      have he2 : b.val = y := congrArg Prod.snd he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · simpa [he1] using ha
      · simpa [he2] using hb
      · intro hh
        apply hn
        change (heavyGraph G q).Adj a.val b.val
        simpa [he1, he2] using hh
    · intro h
      obtain ⟨_, hx, hy, hh⟩ := Finset.mem_filter.mp h
      let a : U := ⟨x, hx⟩
      let b : U := ⟨y, hy⟩
      refine Finset.mem_map.mpr ⟨(a,b), ?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hh⟩
  have hlight : #localLight = #(lightPairs G q z) := by
    simpa only [Finset.card_map] using congrArg Finset.card hmap
  have hU : Fintype.card U = G.degree z := G.card_neighborSet_eq_degree z
  have hpart : 2*#H.edgeFinset + #localLight = (G.degree z)^2 := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (U × U)))
      (fun xy => H.Adj xy.1 xy.2)
    rw [ordered_adjacent_pairs H] at h
    simpa only [localLight, Finset.card_univ, Fintype.card_prod, hU, pow_two] using h
  have hT := cliqueFree_mul_edges_le H r hr hclique
  rw [hU] at hT
  have heq : (r-1) * (G.degree z)^2 + (G.degree z)^2 = r * (G.degree z)^2 := by
    calc
      _ = (r-1+1) * (G.degree z)^2 := by ring
      _ = r * (G.degree z)^2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hmul : 2*r*#H.edgeFinset + r*#localLight = r*(G.degree z)^2 := by
    rw [← hpart]
    ring
  rw [← hlight]
  nlinarith

/-- Common neighbors retained only when the pair is light. -/
noncomputable def lightCommon (q : ℕ) (x y : V) : Finset V :=
  univ.filter fun z => G.Adj x z ∧ G.Adj y z ∧ ¬ (heavyGraph G q).Adj x y

/-- Double-count ordered light two-walks by their center and their endpoints. -/
theorem sum_lightPairs_eq_sum_lightCommon (q : ℕ) :
    (∑ z : V, #(lightPairs G q z)) =
      ∑ xy : V × V, #(lightCommon G q xy.1 xy.2) := by
  classical
  simp only [lightPairs, lightCommon, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro xy _
  apply Finset.sum_congr rfl
  intro z _
  simp only [G.adj_comm z xy.1, G.adj_comm z xy.2]

/-- A light off-diagonal pair has fewer than `q` common neighbors; the
at most `n` diagonal pairs cost at most `n` each. -/
theorem card_lightCommon_le (q : ℕ) (x y : V) :
    #(lightCommon G q x y) ≤ q + (if x = y then Fintype.card V else 0) := by
  classical
  by_cases hxy : x = y
  · rw [if_pos hxy]
    exact (Finset.card_le_univ _).trans (by omega)
  · rw [if_neg hxy, add_zero]
    by_cases hh : (heavyGraph G q).Adj x y
    · have hempty : lightCommon G q x y = ∅ := by
        ext z
        constructor
        · intro hz
          exact False.elim ((Finset.mem_filter.mp hz).2.2.2 hh)
        · intro hz
          exact False.elim (Finset.notMem_empty z hz)
      rw [hempty]
      simp
    · have hq : #(E571ThetaFamilyThreeUpper.common G x y) < q := by
        have hn : ¬ q ≤ #(E571ThetaFamilyThreeUpper.common G x y) := by
          intro h
          exact hh ((heavyGraph_adj G q x y).mpr ⟨hxy, h⟩)
        exact Nat.lt_of_not_ge hn
      have hsub : lightCommon G q x y ⊆ E571ThetaFamilyThreeUpper.common G x y := by
        intro z hz
        have hz' := (Finset.mem_filter.mp hz).2
        exact (E571ThetaFamilyThreeUpper.mem_common G).mpr ⟨hz'.1, hz'.2.1⟩
      exact (Finset.card_le_card hsub).trans (Nat.le_of_lt hq)

/-- The total number of light two-walks is at most `(q+1)n²`. -/
theorem sum_lightPairs_le (q : ℕ) :
    (∑ z : V, #(lightPairs G q z)) ≤ (q+1)*(Fintype.card V)^2 := by
  classical
  rw [sum_lightPairs_eq_sum_lightCommon]
  calc
    _ ≤ ∑ xy : V × V, (q + (if xy.1 = xy.2 then Fintype.card V else 0)) := by
      exact Finset.sum_le_sum (fun xy _ => card_lightCommon_le G q xy.1 xy.2)
    _ = (q+1)*(Fintype.card V)^2 := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq', pow_two]
      ring

/-- If every heavy graph induced on a neighborhood is `(r+1)`-clique-free,
then the original graph satisfies an all-orders cubic edge bound. -/
theorem four_edges_sq_le_of_heavy_cliqueFree (q r : ℕ) (hr : 0 < r)
    (hclique : ∀ z, ((heavyGraph G q).induce (G.neighborSet z)).CliqueFree (r+1)) :
    4 * (#G.edgeFinset)^2 ≤ r * (q+1) * (Fintype.card V)^3 := by
  classical
  have hlocal : (∑ z : V, (G.degree z)^2) ≤ r * ∑ z : V, #(lightPairs G q z) := by
    calc
      _ ≤ ∑ z : V, r * #(lightPairs G q z) := by
        exact Finset.sum_le_sum (fun z _ => degree_sq_le_lightPairs G q r hr z (hclique z))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have htotal : (∑ z : V, (G.degree z)^2) ≤ r * ((q+1)*(Fintype.card V)^2) :=
    hlocal.trans (Nat.mul_le_mul_left r (sum_lightPairs_le G q))
  have hcauchy : (∑ z : V, G.degree z)^2 ≤
      Fintype.card V * ∑ z : V, (G.degree z)^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V))
      (f := fun z : V => G.degree z))
  rw [G.sum_degrees_eq_twice_card_edges] at hcauchy
  calc
    4 * (#G.edgeFinset)^2 = (2*#G.edgeFinset)^2 := by ring
    _ ≤ Fintype.card V * ∑ z : V, (G.degree z)^2 := hcauchy
    _ ≤ Fintype.card V * (r * ((q+1)*(Fintype.card V)^2)) :=
      Nat.mul_le_mul_left _ htotal
    _ = r * (q+1) * (Fintype.card V)^3 := by ring

end E571ThetaFamilyApex
