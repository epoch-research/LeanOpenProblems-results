import Submission.Domination

/-!
# Four colors from small short-odd-walk transversals

This file is independent of `Submission.Spec`. The cutoff at scale `i` is
`16 * (i + 2)^3`. A transversal of at most `i` edges for all odd closed walks
up to that cutoff, at every scale, forces four-colorability. The vertex type
need not be finite, and the transversals need not be subsets of the edge set.
-/

namespace Erdos74Annuli

set_option backward.isDefEq.respectTransparency false

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The polynomial short-walk cutoff used by the multiscale lemma. -/
def cutoff (i : ℕ) : ℕ := 16 * (i + 2) ^ 3

/-- Vertices within walk-distance `r` of a set of centers. -/
def neighborhood (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {v | ∃ s ∈ S, ∃ w : G.Walk v s, w.length ≤ r}

private lemma subset_neighborhood (S : Set V) (r : ℕ) :
    S ⊆ neighborhood G S r := by
  intro v hv
  exact ⟨v, hv, .nil, Nat.zero_le _⟩

private lemma neighborhood_mono {S T : Set V} {r t : ℕ}
    (hST : S ⊆ T) (hrt : r ≤ t) :
    neighborhood G S r ⊆ neighborhood G T t := by
  rintro v ⟨s, hs, w, hw⟩
  exact ⟨s, hST hs, w, hw.trans hrt⟩

private lemma neighbor_mem_neighborhood {S : Set V} {r : ℕ} {v w : V}
    (hv : v ∈ neighborhood G S r) (hvw : G.Adj v w) :
    w ∈ neighborhood G S (r + 1) := by
  obtain ⟨s, hs, q, hq⟩ := hv
  exact ⟨s, hs, .cons hvw.symm q, by simpa using Nat.add_le_add_right hq 1⟩

/-- Stop a walk at its first center. Deleting edges with both endpoints among
centers does not obstruct this initial segment, which stays in the original
radius neighborhood. -/
private lemma first_hit_walk {S : Set V} {F : Set (Sym2 V)} {r : ℕ}
    (hF : ∀ a b : V, s(a, b) ∈ F → a ∈ S)
    {a s : V} (w : G.Walk a s) (hs : s ∈ S) (hw : w.length ≤ r) :
    ∃ t : neighborhood G S r, t.1 ∈ S ∧
      ∃ q : ((G.deleteEdges F).induce (neighborhood G S r)).Walk
        ⟨a, ⟨s, hs, w, hw⟩⟩ t, q.length ≤ w.length := by
  revert hw
  induction w with
  | nil =>
    intro hw
    exact ⟨⟨_, subset_neighborhood S r hs⟩, hs, .nil, by simp⟩
  | @cons a b s hab w ih =>
    intro hw
    by_cases ha : a ∈ S
    · exact ⟨⟨a, subset_neighborhood S r ha⟩, ha, .nil, Nat.zero_le _⟩
    · have hw' : w.length ≤ r := by
        simp only [Walk.length_cons] at hw
        omega
      obtain ⟨t, ht, q, hq⟩ := ih hs hw'
      refine ⟨t, ht, .cons ?_ q, ?_⟩
      · exact deleteEdges_adj.mpr ⟨hab, fun he => ha (hF a b he)⟩
      · exact Nat.succ_le_succ hq

/-- A neighborhood remains radius-covered by its centers after deleting
edges internal to the center set. -/
private lemma neighborhood_deleted_radius_cover {S : Set V} {F : Set (Sym2 V)}
    {r : ℕ} (hF : ∀ a b : V, s(a, b) ∈ F → a ∈ S) :
    ∀ v : neighborhood G S r,
      ∃ t ∈ (Subtype.val ⁻¹' S : Set (neighborhood G S r)),
        ∃ q : ((G.deleteEdges F).induce (neighborhood G S r)).Walk v t,
          q.length ≤ r := by
  intro v
  obtain ⟨s, hs, w, hw⟩ := v.property
  obtain ⟨t, ht, q, hq⟩ := first_hit_walk hF w hs hw
  exact ⟨t, ht, q, hq.trans hw⟩

/-- All transversals through a given scale. -/
noncomputable def cumulative (E : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset (Sym2 V) := by
  classical
  exact (Finset.range (i + 1)).biUnion E

/-- The endpoints of a finite collection of pairs. -/
noncomputable def endpoints (D : Finset (Sym2 V)) : Finset V := by
  classical
  exact D.biUnion Sym2.toFinset

private lemma mem_cumulative {E : ℕ → Finset (Sym2 V)} {i : ℕ} {e : Sym2 V} :
    e ∈ cumulative E i ↔ ∃ j ≤ i, e ∈ E j := by
  classical
  simp only [cumulative, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

private lemma subset_cumulative (E : ℕ → Finset (Sym2 V)) (i : ℕ) :
    E i ⊆ cumulative E i := by
  intro e he
  exact mem_cumulative.mpr ⟨i, le_rfl, he⟩

private lemma cumulative_mono (E : ℕ → Finset (Sym2 V)) : Monotone (cumulative E) := by
  intro i j hij e he
  obtain ⟨k, hk, he⟩ := mem_cumulative.mp he
  exact mem_cumulative.mpr ⟨k, hk.trans hij, he⟩

private lemma cumulative_card_le (E : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (cumulative E i).card ≤ i * (i + 1) := by
  classical
  calc
    (cumulative E i).card ≤ (Finset.range (i + 1)).card * i := by
      apply Finset.card_biUnion_le_card_mul
      intro j hj
      exact (hcard j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = i * (i + 1) := by simp [Nat.mul_comm]

private lemma cumulative_zero (E : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (E i).card ≤ i) : cumulative E 0 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact Nat.eq_zero_of_le_zero (by simpa using cumulative_card_le E hcard 0)

private lemma mem_endpoints {D : Finset (Sym2 V)} {v : V} :
    v ∈ endpoints D ↔ ∃ e ∈ D, v ∈ e := by
  classical
  simp [endpoints, Sym2.mem_toFinset]

private lemma endpoints_mono : Monotone (endpoints (V := V)) := by
  intro D F hDF v hv
  obtain ⟨e, he, hv⟩ := mem_endpoints.mp hv
  exact mem_endpoints.mpr ⟨e, hDF he, hv⟩

private lemma left_mem_endpoints {D : Finset (Sym2 V)} {v w : V}
    (h : s(v, w) ∈ D) : v ∈ endpoints D :=
  mem_endpoints.mpr ⟨s(v, w), h, by simp⟩

private lemma endpoints_card_le (D : Finset (Sym2 V)) :
    (endpoints D).card ≤ 2 * D.card := by
  classical
  calc
    (endpoints D).card ≤ D.card * 2 := by
      apply Finset.card_biUnion_le_card_mul
      intro e he
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    _ = 2 * D.card := Nat.mul_comm _ _

private lemma endpoints_empty : endpoints (∅ : Finset (Sym2 V)) = ∅ := by
  classical
  simp [endpoints]

/-- The radius-`i` neighborhood of all endpoints selected up to scale `i`. -/
noncomputable def region (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V)) (i : ℕ) : Set V :=
  neighborhood G (endpoints (cumulative E i) : Set V) i

private lemma region_mono (E : ℕ → Finset (Sym2 V)) : Monotone (region G E) := by
  intro i j hij
  exact neighborhood_mono (endpoints_mono (cumulative_mono E hij)) hij

private lemma region_zero (E : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (E i).card ≤ i) : region G E 0 = ∅ := by
  simp [region, cumulative_zero E hcard, endpoints_empty, neighborhood]

private lemma neighbor_mem_region (E : ℕ → Finset (Sym2 V)) {i : ℕ} {v w : V}
    (hv : v ∈ region G E i) (hvw : G.Adj v w) : w ∈ region G E (i + 1) := by
  exact neighborhood_mono (endpoints_mono (cumulative_mono E (Nat.le_succ i)))
    le_rfl (neighbor_mem_neighborhood hv hvw)

private lemma centers_card_le (E : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (endpoints (cumulative E i)).card ≤ 2 * (i + 1) ^ 2 := by
  have hD := cumulative_card_le E hcard i
  have hS := endpoints_card_le (cumulative E i)
  nlinarith

private lemma center_preimage_finite (S : Finset V) (r : ℕ) :
    (Subtype.val ⁻¹' (S : Set V) : Set (neighborhood G (S : Set V) r)).Finite :=
  S.finite_toSet.preimage Subtype.val_injective.injOn

private lemma center_preimage_ncard (S : Finset V) (r : ℕ) :
    (Subtype.val ⁻¹' (S : Set V) : Set (neighborhood G (S : Set V) r)).ncard = S.card := by
  rw [Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
  · exact Set.ncard_coe_finset S
  · intro v hv
    exact ⟨⟨v, subset_neighborhood (S : Set V) r hv⟩, rfl⟩

private lemma domination_cutoff_le (i : ℕ) :
    (2 * (i + 1) + 1) * (2 * (2 * (i + 2) ^ 2)) ≤ cutoff i := by
  calc
    (2 * (i + 1) + 1) * (2 * (2 * (i + 2) ^ 2)) ≤
        (2 * (i + 2)) * (2 * (2 * (i + 2) ^ 2)) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 8 * (i + 2) ^ 3 := by ring
    _ ≤ cutoff i := by unfold cutoff; omega

section Transversals

variable (E : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (E i).card ≤ i)
    (hnoOdd : ∀ i (v : V) (w : (G.deleteEdges (E i : Set (Sym2 V))).Walk v v),
      w.length ≤ cutoff i → ¬ Odd w.length)

include hcard hnoOdd in
/-- At scale `i + 1`, deleting the cumulative transversal from scale `i`
makes the whole neighborhood bipartite. -/
private lemma deleted_region_bipartite (i : ℕ) :
    ((G.deleteEdges (cumulative E i : Set (Sym2 V))).induce
      (region G E (i + 1))).IsBipartite := by
  apply Erdos74Domination.isBipartite_of_radius_cover
    (S := Subtype.val ⁻¹' (endpoints (cumulative E (i + 1)) : Set V))
    (r := i + 1) (p := 2 * (i + 2) ^ 2)
  · exact center_preimage_finite _ _
  · exact (center_preimage_ncard (G := G) (endpoints (cumulative E (i + 1)))
      (i + 1)).le.trans (centers_card_le E hcard (i + 1))
  · apply neighborhood_deleted_radius_cover
    intro a b hab
    exact endpoints_mono (cumulative_mono E (Nat.le_succ i)) (left_mem_endpoints hab)
  · intro v w hw
    let q := (w.map (Embedding.induce (region G E (i + 1))).toHom).mapLe
      (deleteEdges_anti (show (E i : Set (Sym2 V)) ⊆ cumulative E i from
        subset_cumulative E i))
    have hq : q.length ≤ cutoff i := by
      simpa only [q, Walk.length_mapLe, Walk.length_map] using
        hw.trans (domination_cutoff_le i)
    have hn := hnoOdd i v.1 q hq
    simpa only [q, Walk.length_mapLe, Walk.length_map] using hn

include hcard hnoOdd in
/-- A genuine annulus does not meet any edge of the preceding cumulative
transversal, so the original graph on that annulus is bipartite. -/
private lemma annulus_bipartite (i : ℕ) :
    (G.induce (region G E (i + 1) \ region G E i)).IsBipartite := by
  let f : G.induce (region G E (i + 1) \ region G E i) →g
      (G.deleteEdges (cumulative E i : Set (Sym2 V))).induce
        (region G E (i + 1)) :=
    { toFun := fun v => ⟨v.1, v.2.1⟩
      map_rel' := by
        intro v w hvw
        refine deleteEdges_adj.mpr ⟨hvw, ?_⟩
        intro he
        exact v.2.2 (subset_neighborhood _ _ (left_mem_endpoints he)) }
  exact Colorable.of_hom f (deleted_region_bipartite E hcard hnoOdd i)

private lemma self_le_cutoff (i : ℕ) : i ≤ cutoff i := by
  unfold cutoff
  nlinarith [Nat.zero_le (i ^ 2), Nat.zero_le (i ^ 3)]

include hnoOdd in
/-- Outside every neighborhood, no closed walk is odd: a scale larger than
its length supplies a transversal none of whose endpoints occur there. -/
private lemma outside_bipartite :
    (G.induce {v | ¬ ∃ i, v ∈ region G E (i + 1)}).IsBipartite := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro v w
  let i := w.length
  let f : G.induce {v | ¬ ∃ j, v ∈ region G E (j + 1)} →g
      G.deleteEdges (E i : Set (Sym2 V)) :=
    { toFun := Subtype.val
      map_rel' := by
        intro a b hab
        refine deleteEdges_adj.mpr ⟨hab, ?_⟩
        intro he
        apply a.property
        refine ⟨i, subset_neighborhood _ _ ?_⟩
        apply left_mem_endpoints
        exact mem_cumulative.mpr ⟨i, Nat.le_succ i, he⟩ }
  have hn := hnoOdd i v.1 (w.map f) (by simpa only [Walk.length_map] using self_le_cutoff i)
  exact Nat.not_odd_iff_even.mp (by simpa only [Walk.length_map] using hn)

end Transversals

/-- Bipartite annuli admit alternating two-color palettes. The complement
is anticomplete to all the annuli and can reuse either palette.

The neighbor-expansion hypothesis implies that the least annulus indices
of adjacent vertices differ by at most one. -/
theorem colorable_four_of_bipartite_annuli (U : ℕ → Set V)
    (hzero : U 0 = ∅)
    (hstep : ∀ i {v w : V}, v ∈ U i → G.Adj v w → w ∈ U (i + 1))
    (hband : ∀ i, (G.induce (U (i + 1) \ U i)).IsBipartite)
    (hout : (G.induce {v | ¬ ∃ i, v ∈ U (i + 1)}).IsBipartite) :
    G.Colorable 4 := by
  classical
  let P (v : V) := ∃ i, v ∈ U (i + 1)
  have hmem {v : V} (hv : P v) :
      v ∈ U (Nat.find hv + 1) \ U (Nat.find hv) := by
    refine ⟨Nat.find_spec hv, ?_⟩
    intro hprev
    by_cases hn : Nat.find hv = 0
    · simp only [hn, hzero, Set.mem_empty_iff_false] at hprev
    · have hpos : 0 < Nat.find hv := Nat.pos_of_ne_zero hn
      apply Nat.find_min hv (Nat.sub_lt hpos (by decide : 0 < 1))
      simpa only [Nat.sub_add_cancel hpos] using hprev
  have hP {v w : V} (hv : P v) (hvw : G.Adj v w) : P w := by
    obtain ⟨i, hi⟩ := hv
    exact ⟨i + 1, hstep (i + 1) hi hvw⟩
  have hlevel {v w : V} (hv : P v) (hw : P w) (hvw : G.Adj v w) :
      Nat.find hv ≤ Nat.find hw + 1 :=
    Nat.find_min' hv (hstep (Nat.find hw + 1) (Nat.find_spec hw) hvw.symm)
  let c : ∀ i, (G.induce (U (i + 1) \ U i)).Coloring (Fin 2) :=
    fun i => (hband i).some
  have hc_eq {i j : ℕ} (hij : i = j) (v : V)
      (hi : v ∈ U (i + 1) \ U i) (hj : v ∈ U (j + 1) \ U j) :
      c i ⟨v, hi⟩ = c j ⟨v, hj⟩ := by
    subst j
    rfl
  let cout := hout.some
  let f : V → Fin 2 × Fin 2 := fun v =>
    if hv : P v then
      (⟨Nat.find hv % 2, Nat.mod_lt _ (by decide)⟩,
        c (Nat.find hv) ⟨v, hmem hv⟩)
    else (0, cout ⟨v, hv⟩)
  have hf : ∀ {v w : V}, G.Adj v w → f v ≠ f w := by
    intro v w hvw heq
    by_cases hv : P v
    · have hw : P w := hP hv hvw
      have heq' :
          ((⟨Nat.find hv % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2),
            c (Nat.find hv) ⟨v, hmem hv⟩) =
          ((⟨Nat.find hw % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2),
            c (Nat.find hw) ⟨w, hmem hw⟩) := by
        simpa only [f, dif_pos hv, dif_pos hw] using heq
      have hpar : Nat.find hv % 2 = Nat.find hw % 2 :=
        congrArg (fun x : Fin 2 × Fin 2 => x.1.val) heq'
      have hleft := hlevel hv hw hvw
      have hright := hlevel hw hv hvw.symm
      have heqlevel : Nat.find hv = Nat.find hw := by omega
      have hv' : v ∈ U (Nat.find hw + 1) \ U (Nat.find hw) := by
        simpa only [heqlevel] using hmem hv
      have hcolors : c (Nat.find hw) ⟨v, hv'⟩ = c (Nat.find hw) ⟨w, hmem hw⟩ :=
        (hc_eq heqlevel v (hmem hv) hv').symm.trans (congrArg Prod.snd heq')
      exact (c (Nat.find hw)).valid (v := ⟨v, hv'⟩) (w := ⟨w, hmem hw⟩) hvw hcolors
    · have hw : ¬ P w := fun hw => hv (hP hw hvw.symm)
      have hcolors : cout ⟨v, hv⟩ = cout ⟨w, hw⟩ := by
        have hp : ((0 : Fin 2), cout ⟨v, hv⟩) = (0, cout ⟨w, hw⟩) := by
          simpa only [f, dif_neg hv, dif_neg hw] using heq
        exact congrArg Prod.snd hp
      exact cout.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hvw hcolors
  let C : G.Coloring (Fin 2 × Fin 2) := Coloring.mk f hf
  simpa using C.colorable

/-- The multiscale lemma for an explicitly chosen sequence of transversals.
There is no finiteness assumption on `V`, and no edge-set containment
assumption on `E`. -/
theorem colorable_four_of_transversal_sequence (G : SimpleGraph V)
    (E : ℕ → Finset (Sym2 V)) (hcard : ∀ i, (E i).card ≤ i)
    (hnoOdd : ∀ i (v : V) (w : (G.deleteEdges (E i : Set (Sym2 V))).Walk v v),
      w.length ≤ cutoff i → ¬ Odd w.length) :
    G.Colorable 4 := by
  apply colorable_four_of_bipartite_annuli (region G E) (region_zero E hcard)
  · intro i v w hv hvw
    exact neighbor_mem_region E hv hvw
  · exact annulus_bipartite E hcard hnoOdd
  · exact outside_bipartite E hnoOdd

/-- Small transversals for short odd closed walks at every polynomial scale
force four-colorability, even for an infinite graph. -/
theorem colorable_four_of_small_short_odd_walk_transversals (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ (v : V) (w : (G.deleteEdges (E : Set (Sym2 V))).Walk v v),
        w.length ≤ cutoff i → ¬ Odd w.length) :
    G.Colorable 4 := by
  classical
  choose E hcard hnoOdd using h
  exact colorable_four_of_transversal_sequence G E hcard hnoOdd

end Erdos74Annuli

#print axioms Erdos74Annuli.colorable_four_of_bipartite_annuli
#print axioms Erdos74Annuli.colorable_four_of_transversal_sequence
#print axioms Erdos74Annuli.colorable_four_of_small_short_odd_walk_transversals
