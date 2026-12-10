import Submission.ClusterMoments

/-!
# A finite cap for large codeighborhoods

An off-diagonal ordered pair whose codeighborhood is a `J`-clique of size `> t`
has one of two certificates: an exceptional vertex `z ∈ Z`, or a clique `F` of
size `t+1` outside `Z`. The corresponding endpoint rectangles are `N(z)²` and
`(common G F)²`. Bounding the cardinality of their union needs no disjointness
or multiplicity hypothesis. Truncating at `R` then converts pair counts to
wedge mass.
-/

open Finset SimpleGraph

namespace E713.Cluster

variable {V : Type*} [Fintype V]

section Ordered

variable (G : SimpleGraph V)

open Classical in
/-- The ordered, off-diagonal endpoint pairs passing a test on their codeighborhood. -/
noncomputable def orderedFailPairs (bad : Finset V → Prop) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ bad (pair G p.1 p.2)

@[simp] theorem mem_orderedFailPairs {bad : Finset V → Prop} {p : V × V} :
    p ∈ orderedFailPairs G bad ↔ p.1 ≠ p.2 ∧ bad (pair G p.1 p.2) := by
  simp [orderedFailPairs]

/-- Off the diagonal `pair` is the raw intersection, also when the caller supplies
its own neighborhood enumerations and decidable equality. -/
theorem pair_eq_inter_of_ne [DecidableEq V] [∀ u, Fintype (G.neighborSet u)]
    {x y : V} (hxy : x ≠ y) : pair G x y = G.neighborFinset x ∩ G.neighborFinset y := by
  ext u; simp [mem_pair_iff, hxy]

/-- Removing the diagonal does not change the mass, even when `bad ∅` holds. -/
theorem failMass_eq_sum_orderedFailPairs (bad : Finset V → Prop) :
    failMass G bad = ∑ p ∈ orderedFailPairs G bad, ((pair G p.1 p.2).card : ℝ) := by
  classical
  rw [failMass, orderedFailPairs, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst y; simp
  · simp [hxy]

/-- Express the ordered count literally in terms of raw common neighborhoods. -/
theorem orderedFailPairs_eq_filter_inter [DecidableEq V] [∀ u, Fintype (G.neighborSet u)]
    (bad : Finset V → Prop) [DecidablePred bad] :
    orderedFailPairs G bad = univ.filter (fun p : V × V =>
      p.1 ≠ p.2 ∧ bad (G.neighborFinset p.1 ∩ G.neighborFinset p.2)) := by
  ext p
  simp only [mem_orderedFailPairs, mem_filter, mem_univ, true_and]
  exact and_congr_right fun h => by rw [pair_eq_inter_of_ne G h]

/-- A failure of the clique test is precisely an ordered square with a missing
corner edge in `J`. The four incidences are stated without any decidability or
neighborhood-enumeration arguments. -/
theorem mem_orderedFailPairs_nonclique (J : SimpleGraph V) {p : V × V} :
    p ∈ orderedFailPairs G (fun C => ¬ (C : Set V).Pairwise J.Adj) ↔
      p.1 ≠ p.2 ∧ ∃ r s : V, r ≠ s ∧ G.Adj p.1 r ∧ G.Adj p.2 r ∧
        G.Adj p.1 s ∧ G.Adj p.2 s ∧ ¬ J.Adj r s := by
  rw [mem_orderedFailPairs]
  refine and_congr_right fun hxy => ?_
  simp only [Set.Pairwise, mem_coe, mem_pair_iff, not_forall]
  constructor
  · rintro ⟨r, ⟨_, hr₁, hr₂⟩, s, ⟨_, hs₁, hs₂⟩, hrs, hJ⟩
    exact ⟨r, s, hrs, hr₁, hr₂, hs₁, hs₂, hJ⟩
  · rintro ⟨r, s, hrs, hr₁, hr₂, hs₁, hs₂, hJ⟩
    exact ⟨r, ⟨hxy, hr₁, hr₂⟩, s, ⟨hxy, hs₁, hs₂⟩, hrs, hJ⟩

/-- Bridge from a *natural-valued sum of raw codegrees* to `failMass`. In
particular take `bad := fun C => R < C.card` (or use a weak threshold). The
explicit unequal-endpoint test is essential: the raw diagonal is a degree. -/
theorem failMass_eq_cast_sum_inter [DecidableEq V] [∀ u, Fintype (G.neighborSet u)]
    (bad : Finset V → Prop) [DecidablePred bad] :
    failMass G bad = ((∑ p : V × V with
      p.1 ≠ p.2 ∧ bad (G.neighborFinset p.1 ∩ G.neighborFinset p.2),
      (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℕ) : ℝ) := by
  rw [failMass_eq_sum_orderedFailPairs, orderedFailPairs_eq_filter_inter, Nat.cast_sum]
  exact sum_congr rfl fun p hp => by rw [pair_eq_inter_of_ne G (mem_filter.mp hp).2.1]

end Ordered

section Certificates

open Classical in
/-- Clique certificates after removing the exceptional vertices. -/
noncomputable def capWitnesses (J : SimpleGraph V) (t : ℕ) (Z : Finset V) : Finset (Finset V) :=
  (powersetCard (t + 1) Zᶜ).filter fun F => (F : Set V).Pairwise J.Adj

@[simp] theorem mem_capWitnesses {J : SimpleGraph V} {t : ℕ} {Z F : Finset V} :
    F ∈ capWitnesses J t Z ↔ F.card = t + 1 ∧ (F : Set V).Pairwise J.Adj ∧ Disjoint F Z := by
  classical
  simp only [capWitnesses, mem_filter, mem_powersetCard, subset_iff, mem_compl, Finset.disjoint_left]
  tauto

/-- Root each witness at any one of its vertices. All its vertices are in the
closed `J`-neighborhood of that root, which has at most `L+1` elements. -/
theorem card_capWitnesses_le (J : SimpleGraph V) [∀ u, Fintype (J.neighborSet u)]
    (t : ℕ) (Z : Finset V) {L : ℕ} (hL : ∀ u, J.degree u ≤ L) :
    (capWitnesses J t Z).card ≤ Fintype.card V * 2^(L + 1) := by
  classical
  let options (u : V) := (insert u (J.neighborFinset u)).powerset
  have hsub : capWitnesses J t Z ⊆ univ.biUnion options := by
    intro F hF
    obtain ⟨hc, hJ, _⟩ := mem_capWitnesses.mp hF
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < F.card by rw [hc]; exact Nat.succ_pos _)
    refine mem_biUnion.mpr ⟨u, mem_univ _, mem_powerset.mpr ?_⟩
    intro v hv
    by_cases huv : u = v
    · exact mem_insert.mpr (.inl huv.symm)
    · exact mem_insert_of_mem ((J.mem_neighborFinset ..).mpr (hJ hu hv huv))
  calc
    _ ≤ (univ.biUnion options).card := card_le_card hsub
    _ ≤ ∑ u : V, (options u).card := card_biUnion_le
    _ ≤ ∑ _u : V, 2^(L + 1) := by
      refine sum_le_sum fun u _ => ?_
      simp only [options, card_powerset]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) ((card_insert_le ..).trans
        (Nat.add_le_add_right (hL u) 1))
    _ = _ := by simp

/-- Any certificate inside a codeighborhood sees *both* endpoints of the pair. -/
theorem mem_common_product_of_subset_pair (G : SimpleGraph V) {F : Finset V} {p : V × V}
    (hF : F ⊆ pair G p.1 p.2) : p ∈ common G F ×ˢ common G F :=
  mem_product.mpr ⟨(mem_common ..).mpr (fun _ hu => ((mem_pair_iff G).mp (hF hu)).2.1.symm),
    (mem_common ..).mpr (fun _ hu => ((mem_pair_iff G).mp (hF hu)).2.2.symm)⟩

private theorem card_rectangles_le {ι W : Type*} [DecidableEq W] (I : Finset ι) (s : ι → Finset W) :
    (I.biUnion (fun i => s i ×ˢ s i)).card ≤ ∑ i ∈ I, (s i).card^2 := by
  simpa only [card_product, pow_two] using
    (card_biUnion_le (s := I) (t := fun i => s i ×ˢ s i))

/-- Unweighted certificate count before taking any uniform bounds. The first
term pays for all pairs meeting `Z`; the second is a sum over `t+1`-cliques,
not a sum over all large codeighborhoods. -/
theorem card_large_clique_pairs_le (G J : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (t : ℕ) (Z : Finset V) :
    (orderedFailPairs G (fun C => t < C.card ∧ (C : Set V).Pairwise J.Adj)).card ≤
      (∑ z ∈ Z, (G.degree z)^2) + ∑ F ∈ capWitnesses J t Z, (common G F).card^2 := by
  classical
  let exc := Z.biUnion (fun z => G.neighborFinset z ×ˢ G.neighborFinset z)
  let cert := (capWitnesses J t Z).biUnion (fun F => common G F ×ˢ common G F)
  have hsub : orderedFailPairs G (fun C => t < C.card ∧ (C : Set V).Pairwise J.Adj) ⊆ exc ∪ cert := by
    intro p hp
    obtain ⟨_, hc, hJ⟩ := (mem_orderedFailPairs G).mp hp
    by_cases hz : Disjoint (pair G p.1 p.2) Z
    · obtain ⟨F, hF, hcF⟩ := exists_subset_card_eq (show t + 1 ≤ (pair G p.1 p.2).card from hc)
      have hJF : (F : Set V).Pairwise J.Adj := fun _ hu _ hv hne => hJ (hF hu) (hF hv) hne
      exact mem_union_right _ (mem_biUnion.mpr ⟨F,
        mem_capWitnesses.mpr ⟨hcF, hJF, hz.mono_left hF⟩, mem_common_product_of_subset_pair G hF⟩)
    · obtain ⟨z, hzC, hzZ⟩ := not_disjoint_iff.mp hz
      obtain ⟨_, hx, hy⟩ := (mem_pair_iff G).mp hzC
      exact mem_union_left _ (mem_biUnion.mpr ⟨z, hzZ, mem_product.mpr
        ⟨(G.mem_neighborFinset ..).mpr hx.symm, (G.mem_neighborFinset ..).mpr hy.symm⟩⟩)
  calc
    _ ≤ (exc ∪ cert).card := card_le_card hsub
    _ ≤ exc.card + cert.card := card_union_le _ _
    _ ≤ _ := by
      apply add_le_add _ (card_rectangles_le (capWitnesses J t Z) (common G))
      simpa only [exc, card_neighborFinset_eq_degree] using (card_rectangles_le Z (fun z => G.neighborFinset z))

end Certificates

section Truncation

variable (G : SimpleGraph V)

/-- A finite cover of just the *small* failing pairs suffices: pay `R` per
covered pair and the actual wedge mass in the tail. -/
theorem failMass_le_tail_add_of_cover (bad : Finset V → Prop) (R : ℕ) {A : Finset (V × V)}
    (hA : orderedFailPairs G (fun C => bad C ∧ C.card ≤ R) ⊆ A) :
    failMass G bad ≤ failMass G (fun C => R < C.card) + (R : ℝ) * A.card := by
  let small := fun C : Finset V => bad C ∧ C.card ≤ R
  have hs : failMass G small ≤ (R : ℝ) * A.card := calc
    _ = ∑ p ∈ orderedFailPairs G small, ((pair G p.1 p.2).card : ℝ) := failMass_eq_sum_orderedFailPairs G small
    _ ≤ ∑ _p ∈ orderedFailPairs G small, (R : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      exact_mod_cast ((mem_orderedFailPairs G).mp hp).2.2
    _ = (R : ℝ) * (orderedFailPairs G small).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hA) (Nat.cast_nonneg _)
  have hcases (C : Finset V) (h : bad C) : R < C.card ∨ small C :=
    (lt_or_ge R C.card).imp_right fun hc => ⟨h, hc⟩
  exact ((failMass_mono G hcases).trans (failMass_or_le G _ _)).trans (add_le_add_right hs _)

/-- No certificates are needed to use a bound on the number of failing ordered pairs. -/
theorem failMass_le_tail_add_mul_card (bad : Finset V → Prop) (R : ℕ) :
    failMass G bad ≤ failMass G (fun C => R < C.card) + (R : ℝ) * (orderedFailPairs G bad).card := by
  apply failMass_le_tail_add_of_cover
  intro p hp
  obtain ⟨hne, hb, _⟩ := (mem_orderedFailPairs G).mp hp
  exact (mem_orderedFailPairs G).mpr ⟨hne, hb⟩

/-- In particular, convert an ordered non-clique pair bound into the precise
non-clique `failMass` used in the cap and candidate-packing estimates. -/
theorem failMass_nonclique_le_of_card (J : SimpleGraph V) (R : ℕ) {K : ℝ}
    (hK : ((orderedFailPairs G (fun C => ¬ (C : Set V).Pairwise J.Adj)).card : ℝ) ≤ K) :
    failMass G (fun C => ¬ (C : Set V).Pairwise J.Adj) ≤
      failMass G (fun C => R < C.card) + (R : ℝ) * K :=
  (failMass_le_tail_add_mul_card G _ R).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg R)) _)

end Truncation

section Cap

variable (G J : SimpleGraph V)

/-- Pay non-clique mass directly, tail mass directly, and use a count for the
remaining large cliques. No cutoff order such as `t ≤ R` is necessary. -/
theorem failMass_above_le_of_clique_count (t R : ℕ) {K : ℝ}
    (hK : ((orderedFailPairs G (fun C => t < C.card ∧ (C : Set V).Pairwise J.Adj)).card : ℝ) ≤ K) :
    failMass G (fun C => t < C.card) ≤ failMass G (fun C => ¬ (C : Set V).Pairwise J.Adj) +
      failMass G (fun C => R < C.card) + (R : ℝ) * K := by
  let large := fun C : Finset V => t < C.card ∧ (C : Set V).Pairwise J.Adj
  let miss := fun C : Finset V => ¬ (C : Set V).Pairwise J.Adj
  have hcases (C : Finset V) (h : t < C.card) : miss C ∨ large C := by
    by_cases hc : (C : Set V).Pairwise J.Adj
    · exact .inr ⟨h, hc⟩
    · exact .inl hc
  have hsplit := (failMass_mono G hcases).trans (failMass_or_le G miss large)
  have hlarge := (failMass_le_tail_add_mul_card G large R).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg R)) _)
  exact (hsplit.trans (add_le_add_right hlarge _)).trans_eq (add_assoc ..).symm

/-- Moment version of the finite cap: only the degrees on `Z` are charged. A
real collapse threshold `B` is allowed, with no rounding or positivity needed. -/
theorem failMass_above_le_of_collapse_moment [∀ u, Fintype (G.neighborSet u)]
    [∀ u, Fintype (J.neighborSet u)] (t R : ℕ) (Z : Finset V) {L : ℕ} {B : ℝ}
    (hL : ∀ u, J.degree u ≤ L)
    (hB : ∀ F : Finset V, F.card = t + 1 → Disjoint F Z → (F : Set V).Pairwise J.Adj →
      ((common G F).card : ℝ) ≤ B) :
    failMass G (fun C => t < C.card) ≤ failMass G (fun C => ¬ (C : Set V).Pairwise J.Adj) +
      failMass G (fun C => R < C.card) +
      (R : ℝ) * ((∑ z ∈ Z, (G.degree z : ℝ)^2) + nV V * 2^(L + 1) * B^2) := by
  apply failMass_above_le_of_clique_count
  calc
    _ ≤ (∑ z ∈ Z, (G.degree z : ℝ)^2) + ∑ F ∈ capWitnesses J t Z, ((common G F).card : ℝ)^2 := by
      exact_mod_cast card_large_clique_pairs_le G J t Z
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ ∑ _F ∈ capWitnesses J t Z, B^2 := by
          refine sum_le_sum fun F hF => ?_
          obtain ⟨hc, hJ, hz⟩ := mem_capWitnesses.mp hF
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hB F hc hz hJ) 2
        _ = ((capWitnesses J t Z).card : ℝ) * B^2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_capWitnesses_le J t Z hL) (sq_nonneg _)

/-- Uniform-degree finite cap. All parameters are natural numbers. The witness
size `t+1` is positive even for `t=0`, so `1 ≤ t` need not be assumed. -/
theorem failMass_above_le_of_collapse [∀ u, Fintype (G.neighborSet u)]
    [∀ u, Fintype (J.neighborSet u)] (t R : ℕ) (Z : Finset V) {Δ L B : ℕ}
    (hΔ : ∀ u, G.degree u ≤ Δ) (hL : ∀ u, J.degree u ≤ L)
    (hB : ∀ F : Finset V, F.card = t + 1 → Disjoint F Z → (F : Set V).Pairwise J.Adj →
      (common G F).card ≤ B) :
    failMass G (fun C => t < C.card) ≤ failMass G (fun C => ¬ (C : Set V).Pairwise J.Adj) +
      failMass G (fun C => R < C.card) +
      (R : ℝ) * ((Z.card : ℝ) * (Δ : ℝ)^2 + nV V * 2^(L + 1) * (B : ℝ)^2) := by
  have h := failMass_above_le_of_collapse_moment G J t R Z hL (B := (B : ℝ))
    (fun F hc hz hJ => by exact_mod_cast hB F hc hz hJ)
  apply h.trans
  gcongr
  calc
    _ ≤ ∑ _z ∈ Z, (Δ : ℝ)^2 := by
      refine sum_le_sum fun z _ => ?_
      exact_mod_cast Nat.pow_le_pow_left (hΔ z) 2
    _ = _ := by simp

/-- Direct `SimpleGraph.maxDegree` interface for the uniform estimate. -/
theorem failMass_above_le_of_maxDegree [DecidableRel G.Adj] [DecidableRel J.Adj]
    (t R : ℕ) (Z : Finset V) {Δ L B : ℕ} (hΔ : G.maxDegree ≤ Δ) (hL : J.maxDegree ≤ L)
    (hB : ∀ F : Finset V, F.card = t + 1 → Disjoint F Z → (F : Set V).Pairwise J.Adj →
      (common G F).card ≤ B) :
    failMass G (fun C => t < C.card) ≤ failMass G (fun C => ¬ (C : Set V).Pairwise J.Adj) +
      failMass G (fun C => R < C.card) +
      (R : ℝ) * ((Z.card : ℝ) * (Δ : ℝ)^2 + nV V * 2^(L + 1) * (B : ℝ)^2) :=
  failMass_above_le_of_collapse G J t R Z (fun u => (G.degree_le_maxDegree u).trans hΔ)
    (fun u => (J.degree_le_maxDegree u).trans hL) hB

end Cap

end E713.Cluster
