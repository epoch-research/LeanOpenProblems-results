import Submission.BankDefs

/-!
# Deleting the boundaries of coarse components

`Coarse.boundary_bounds` bounds the graph of edges crossing between zones; its
only quantitative hypothesis is on the number of parts. `Coarse.remainder_bounds`
gives zone containment, full thick-link capacity, and the cluster parameters after
additionally deleting a bounded-degree graph internal to the parts. Both thresholds
are uniform in the graph and partition, and one can take `n = Fintype.card V`.
-/

open Finset SimpleGraph Filter
open scoped Classical

namespace EG184.Coarse

variable {V : Type*} [Fintype V]

/-- The boundary between components of the coarse graph, in the original graph. -/
noncomputable abbrev boundary (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (n : ℕ) :=
  across G (zone G P n)

/-- What remains after deleting the boundary and an auxiliary graph `K`. -/
noncomputable abbrev remainder (G : SimpleGraph V) (P : Finpartition (univ : Finset V))
    (n : ℕ) (K : SimpleGraph V) := G \ (boundary G P n ⊔ K)

variable {G K : SimpleGraph V} {P : Finpartition (univ : Finset V)} {n : ℕ}

theorem boundary_le : boundary G P n ≤ G := fun _ _ h => h.1

theorem partOf_eq_of_mem {C : ↥P.parts} {x : V} (hx : x ∈ C.val) : partOf P x = C :=
  Subtype.ext (P.part_eq_of_mem C.property hx)

theorem zone_eq_of_mem {C : ↥P.parts} {x : V} (hx : x ∈ C.val) :
    zone G P n x = (coarse G P n).connectedComponentMk C :=
  congrArg _ (partOf_eq_of_mem hx)

theorem boundary_not_adj {C : Finset V} (hC : C ∈ P.parts) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    ¬ (boundary G P n).Adj x y := fun h =>
  h.2 ((zone_eq_of_mem (C := ⟨C, hC⟩) hx).trans (zone_eq_of_mem (C := ⟨C, hC⟩) hy).symm)

/-- A boundary edge certifies that its ordered pair of parts is distinct and thin. -/
theorem thin_of_boundary_adj {C D : ↥P.parts} {x y : V} (hx : x ∈ C.val) (hy : y ∈ D.val)
    (hxy : (boundary G P n).Adj x y) :
    C ≠ D ∧ ((G.interedges C.val D.val).card : ℝ) < (n : ℝ) ^ (1.25 : ℝ) := by
  have hne : (coarse G P n).connectedComponentMk C ≠ (coarse G P n).connectedComponentMk D :=
    fun e => hxy.2 ((zone_eq_of_mem hx).trans (e.trans (zone_eq_of_mem hy).symm))
  have hCD : C ≠ D := fun e => hne (congrArg _ e)
  exact ⟨hCD, lt_of_not_ge fun ht => hne (ConnectedComponent.sound
    (show (coarse G P n).Adj C D from ⟨hCD, ht⟩).reachable)⟩

private lemma boundary_interedges_le {C D : Finset V} (hC : C ∈ P.parts) (hD : D ∈ P.parts) :
    (((boundary G P n).interedges C D).card : ℝ) ≤ (n : ℝ) ^ (1.25 : ℝ) := by
  rcases ((boundary G P n).interedges C D).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hx, hy, hxy⟩ := ((boundary G P n).mem_interedges_iff).mp hp
  have hthin := thin_of_boundary_adj (C := ⟨C, hC⟩) (D := ⟨D, hD⟩) hx hy hxy
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hthin.2.le
  intro e he
  obtain ⟨ha, hb, hab⟩ := ((boundary G P n).mem_interedges_iff).mp he
  exact (G.mem_interedges_iff).mpr ⟨ha, hb, hab.1⟩

/-- Sum the boundary interedges over all ordered pairs of parts. Each undirected
edge is counted twice; even ignoring the factor of two suffices. -/
theorem boundary_card_le_pairs :
    ((boundary G P n).edgeFinset.card : ℝ) ≤ (P.parts.card : ℝ) ^ 2 * (n : ℝ) ^ (1.25 : ℝ) := by
  let F := boundary G P n
  have hor : 2 * F.edgeFinset.card = (F.interedges univ univ).card := by
    simpa only [SimpleGraph.interedges_def, univ_product_univ] using F.two_mul_card_edgeFinset
  calc
    (F.edgeFinset.card : ℝ) ≤ (F.interedges univ univ).card := Nat.cast_le.mpr (by omega)
    _ = ∑ p ∈ P.parts ×ˢ P.parts, ((F.interedges p.1 p.2).card : ℝ) := by
      exact_mod_cast Rel.card_interedges_finpartition F.Adj P P
    _ ≤ ∑ _p ∈ P.parts ×ˢ P.parts, (n : ℝ) ^ (1.25 : ℝ) := sum_le_sum fun p hp =>
      boundary_interedges_le (mem_product.mp hp).1 (mem_product.mp hp).2
    _ = _ := by simp [pow_two]

/-- Absorb a fixed real coefficient in a positive exponent gap. -/
private lemma eventually_mul_rpow_le (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop c, eventually_ge_atTop (1 : ℕ)] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hn), sub_add_cancel]

/-- The boundary graph is small enough to absorb, and has no internal edges.
Pass `hP.card_le` for the cardinality hypothesis. -/
theorem boundary_bounds.{u} :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      (P : Finpartition (univ : Finset V)), (P.parts.card : ℝ) ≤ 2 * (n : ℝ) ^ (0.0001 : ℝ) →
      let F := boundary G P n
      F ≤ G ∧ (∀ C ∈ P.parts, ∀ ⦃x y : V⦄, x ∈ C → y ∈ C → ¬ F.Adj x y) ∧
        (F.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ (1.26 : ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_mul_rpow_le 4 (by norm_num : (1.2502 : ℝ) < 1.26)] with n hn hgap
  intro V _ G P hparts
  refine ⟨boundary_le, fun C hC _ _ => boundary_not_adj hC, boundary_card_le_pairs.trans ?_⟩
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpairs : (P.parts.card : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (0.0002 : ℝ) := calc
    _ ≤ (2 * (n : ℝ) ^ (0.0001 : ℝ)) ^ 2 := by gcongr
    _ = 4 * ((n : ℝ) ^ (0.0001 : ℝ) * (n : ℝ) ^ (0.0001 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  calc
    _ ≤ 4 * (n : ℝ) ^ (0.0002 : ℝ) * (n : ℝ) ^ (1.25 : ℝ) := by gcongr
    _ = 4 * (n : ℝ) ^ (1.2502 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hn₀]; norm_num
    _ ≤ _ := hgap

/-- No edge of the remainder crosses a zone, even for arbitrary `K`. -/
theorem zone_eq_of_remainder_adj {x y : V} (h : (remainder G P n K).Adj x y) :
    zone G P n x = zone G P n y := by
  by_contra hne
  exact h.2 (Or.inl ⟨h.1, hne⟩)

theorem zone_eq_of_coarse_adj {C D : ↥P.parts} (hCD : (coarse G P n).Adj C D) {x y : V}
    (hx : x ∈ C.val) (hy : y ∈ D.val) : zone G P n x = zone G P n y :=
  (zone_eq_of_mem hx).trans ((ConnectedComponent.sound hCD.reachable).trans (zone_eq_of_mem hy).symm)

/-- On a thick link the entire oriented edge relation is unchanged. `K` cannot
meet the link because it is internal, and the boundary cannot meet it because
coarse neighbors lie in the same component. -/
theorem bankLink_remainder_eq
    (hK : ∀ ⦃x y⦄, K.Adj x y → ∃ C ∈ P.parts, x ∈ C ∧ y ∈ C)
    {C D : ↥P.parts} (hCD : (coarse G P n).Adj C D) :
    bankLink (remainder G P n K) C.val D.val = bankLink G C.val D.val := by
  funext x y
  apply propext
  constructor
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨hx, hy, hxy.1⟩
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨hx, hy, hxy, ?_⟩
    rintro (hb | hk)
    · exact hb.2 (zone_eq_of_coarse_adj hCD hx hy)
    · obtain ⟨B, hB, hxB, hyB⟩ := hK hk
      exact hCD.1 (Subtype.ext ((P.eq_of_mem_parts C.property hB hx hxB).trans
        (P.eq_of_mem_parts hB D.property hyB hy)))

/-- Sampling counts the same ordered edges as `interedges`, with no factor of two. -/
theorem linkEdges_bankLink_univ (G : SimpleGraph V) [DecidableRel G.Adj] (C D : Finset V) :
    Sampling.linkEdges (bankLink G C D) univ univ = (G.interedges C D).card := by
  rw [Sampling.linkEdges, card_interedges_eq_sum_degInto]
  trans ∑ x ∈ C, (univ.bipartiteAbove (bankLink G C D) x).card
  · symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    apply card_eq_zero.mpr
    ext y; simp [bankLink, hx]
  · apply sum_congr rfl
    intro x hx
    rw [degInto_eq_card_inter]
    congr 1
    ext y; simp [bankLink, hx, and_comm]

/-- Full (pre-sampling) capacity in the remaining graph. -/
theorem le_linkEdges_remainder
    (hK : ∀ ⦃x y⦄, K.Adj x y → ∃ C ∈ P.parts, x ∈ C ∧ y ∈ C)
    {C D : ↥P.parts} (hCD : (coarse G P n).Adj C D) :
    (n : ℝ) ^ (1.25 : ℝ) ≤ Sampling.linkEdges (bankLink (remainder G P n K) C.val D.val) univ univ := by
  rw [bankLink_remainder_eq hK hCD, linkEdges_bankLink_univ]
  exact hCD.2

/-- At a vertex of `C`, even when counting only neighbors in `B ⊆ C`, the
only lost neighbors are charged to `K`. -/
theorem degInto_le_remainder_add_degree {C B : Finset V} (hC : C ∈ P.parts) (hB : B ⊆ C)
    {x : V} (hx : x ∈ C) [Fintype (K.neighborSet x)] :
    degInto G B x ≤ degInto (remainder G P n K) B x + K.degree x := by
  let H := remainder G P n K
  have hsub : G.neighborFinset x ∩ B ⊆ (H.neighborFinset x ∩ B) ∪ K.neighborFinset x := by
    intro y hy
    obtain ⟨hyG, hyB⟩ := mem_inter.mp hy
    by_cases hk : K.Adj x y
    · exact mem_union_right _ ((K.mem_neighborFinset ..).mpr hk)
    exact mem_union_left _ (mem_inter.mpr ⟨(H.mem_neighborFinset ..).mpr
      ⟨(G.mem_neighborFinset ..).mp hyG, fun h => h.elim (boundary_not_adj hC hx (hB hyB)) hk⟩, hyB⟩)
  rw [degInto_eq_card_inter, degInto_eq_card_inter]
  exact (card_le_card hsub).trans (card_union_le ..)

private lemma interedges_loss_left [DecidableRel G.Adj] [DecidableRel K.Adj]
    {C A B : Finset V} (hC : C ∈ P.parts) (hA : A ⊆ C) (hB : B ⊆ C)
    {d : ℝ} (hd : ∀ x, (K.degree x : ℝ) ≤ d) :
    ((G.interedges A B).card : ℝ) ≤ ((remainder G P n K).interedges A B).card + d * (A.card : ℝ) := by
  simp only [card_interedges_eq_sum_degInto, Nat.cast_sum]
  calc
    _ ≤ ∑ x ∈ A, ((degInto (remainder G P n K) B x : ℝ) + d) := by
      apply sum_le_sum
      intro x hx
      have h : (degInto G B x : ℝ) ≤ (degInto (remainder G P n K) B x : ℝ) + K.degree x := by
        exact_mod_cast degInto_le_remainder_add_degree (G := G) (n := n) (K := K) hC hB (hA hx)
      exact h.trans (add_le_add le_rfl (hd x))
    _ = _ := by simp [sum_add_distrib, mul_comm]

omit [Fintype V] in
private lemma card_interedges_comm (J : SimpleGraph V) [DecidableRel J.Adj] (A B : Finset V) :
    (J.interedges A B).card = (J.interedges B A).card := by
  have := J.symm
  exact Rel.card_interedges_comm A B

/-- Charge deleted edges to their endpoints on the *smaller* side. This also
holds for arbitrary subsets `A,B` of the part, not just for a bipartition. -/
theorem interedges_loss [DecidableRel G.Adj] [DecidableRel K.Adj]
    {C A B : Finset V} (hC : C ∈ P.parts) (hA : A ⊆ C) (hB : B ⊆ C)
    {d : ℝ} (hd : ∀ x, (K.degree x : ℝ) ≤ d) :
    ((G.interedges A B).card : ℝ) ≤ ((remainder G P n K).interedges A B).card +
      d * min (A.card : ℝ) (B.card : ℝ) := by
  rcases le_total (A.card : ℝ) (B.card : ℝ) with h | h
  · rw [min_eq_left h]
    exact interedges_loss_left hC hA hB hd
  · rw [min_eq_right h, card_interedges_comm G A B, card_interedges_comm (remainder G P n K) A B]
    exact interedges_loss_left hC hB hA hd

/-- Each of expansion and internal minimum degree loses at most `d`; this
estimate does not need `K` to be internal or contained in `G`. -/
theorem clusterPartition_remainder [DecidableRel G.Adj] [DecidableRel K.Adj]
    {k s r d s' r' : ℝ} (hP : IsClusterPartition G P k s r) (hd : ∀ x, (K.degree x : ℝ) ≤ d)
    (hs : s' + d ≤ s) (hr : r' + d ≤ r) : IsClusterPartition (remainder G P n K) P k s' r' := by
  refine ⟨hP.card_le, ?_, ?_⟩
  · intro C hC X hX
    let m := min (X.card : ℝ) ((C \ X).card : ℝ)
    have hm : 0 ≤ m := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h : (s' + d) * m ≤ ((remainder G P n K).interedges X (C \ X)).card + d * m :=
      (mul_le_mul_of_nonneg_right hs hm).trans ((hP.expands C hC X hX).trans
        (interedges_loss hC hX sdiff_subset hd))
    rw [add_mul] at h
    exact le_of_add_le_add_right h
  · intro C hC x hx
    have h : (degInto G C x : ℝ) ≤ (degInto (remainder G P n K) C x : ℝ) + K.degree x := by
      exact_mod_cast degInto_le_remainder_add_degree (G := G) (n := n) (K := K) hC Subset.rfl hx
    exact le_of_add_le_add_right (hr.trans ((hP.degree C hC x hx).trans (h.trans (add_le_add le_rfl (hd x)))))

/-- All residual guarantees at one uniform threshold. The coarse graph and zones
are measured in `G`, whereas links and the new expansion and degree are measured
in `H`. No hypothesis `K ≤ G` is needed (edges outside `G` do not hurt). -/
theorem remainder_bounds.{u} :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : Finpartition (univ : Finset V)) (K : SimpleGraph V) [DecidableRel K.Adj],
      IsClusterPartition G P (2 * (n : ℝ) ^ (0.0001 : ℝ))
        ((n : ℝ) ^ (0.9998 : ℝ) / 8) ((n : ℝ) ^ (0.9998 : ℝ) / 4) →
      (∀ ⦃x y⦄, K.Adj x y → ∃ C ∈ P.parts, x ∈ C ∧ y ∈ C) →
      (∀ x, (K.degree x : ℝ) ≤ (n : ℝ) ^ (0.94 : ℝ)) →
      let H := remainder G P n K
      (∀ ⦃x y⦄, H.Adj x y → zone G P n x = zone G P n y) ∧
      (∀ C D : ↥P.parts, (coarse G P n).Adj C D →
        (n : ℝ) ^ (1.25 : ℝ) ≤ Sampling.linkEdges (bankLink H C.val D.val) univ univ) ∧
      IsClusterPartition H P (2 * (n : ℝ) ^ (0.0001 : ℝ)) ((n : ℝ) ^ (0.999 : ℝ)) ((n : ℝ) ^ (0.999 : ℝ)) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_mul_rpow_le 16 (by norm_num : (0.999 : ℝ) < 0.9998)] with n hn hgap
  intro V _ G _ P K _ hP hK hd
  have hsmall : (n : ℝ) ^ (0.94 : ℝ) ≤ (n : ℝ) ^ (0.999 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)
  have hs : (n : ℝ) ^ (0.999 : ℝ) + (n : ℝ) ^ (0.94 : ℝ) ≤ (n : ℝ) ^ (0.9998 : ℝ) / 8 := by
    linarith only [hgap, hsmall]
  refine ⟨fun _ _ h => zone_eq_of_remainder_adj h, fun C D h => le_linkEdges_remainder hK h,
    clusterPartition_remainder hP hd hs ?_⟩
  linarith only [hs, Real.rpow_nonneg (Nat.cast_nonneg n) (0.9998 : ℝ)]

end EG184.Coarse
