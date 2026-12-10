import FormalConjecturesUtil

/-!
# Scarcity of fixed squared chords in the Euclidean plane

For a finite set `P`, the graph joining distinct points at squared distance `d` has
at most two common neighbors per pair of distinct vertices. Double-counting
ordered two-edge walks and applying Cauchy–Schwarz bounds its ordered edge
count `e` by `e ^ 2 ≤ 3 * P.card ^ 3`. The unordered count `u` satisfies
`2 * u = e`. Distinct centers of circles of any one fixed radius that carry
such a chord number at most `2 * u`. For a finite palette of `k` squared
lengths the squared edge and center bounds acquire a factor of `k ^ 2`.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.FixedChord

/-- The squared-distance graph on the entire plane; we count its edges induced by `P`. -/
def sqDistGraph (d : ℝ) : SimpleGraph ℝ² where
  Adj p q := p ≠ q ∧ dist p q ^ 2 = d
  symm.symm p q h := ⟨h.1.symm, by simpa only [dist_comm q p] using h.2⟩
  loopless.irrefl _ := by simp

@[simp] theorem sqDistGraph_adj {d : ℝ} {p q : ℝ²} :
    (sqDistGraph d).Adj p q ↔ p ≠ q ∧ dist p q ^ 2 = d := Iff.rfl

noncomputable instance (d : ℝ) : DecidableRel (sqDistGraph d).Adj :=
  fun p q => inferInstanceAs (Decidable (p ≠ q ∧ dist p q ^ 2 = d))

/-- Two different pins with prescribed distances have at most two possible centers
in the *whole* plane. The two prescribed distances need not be equal. -/
theorem two_point_distance_cover {p q : ℝ²} (hpq : p ≠ q) (r s : ℝ) :
    ∃ T : Finset ℝ², T.card ≤ 2 ∧
      ∀ x : ℝ², dist x p = r → dist x q = s → x ∈ T := by
  classical
  let S : Set ℝ² := {x | dist x p = r ∧ dist x q = s}
  by_cases hS : S.Nontrivial
  · obtain ⟨a, ha, b, hb, hab⟩ := hS
    refine ⟨{a, b}, Finset.card_le_two, fun x hxp hxq => ?_⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := ℝ²) finrank_euclideanSpace_fin
        hpq hab ha.1 hb.1 hxp ha.2 hb.2 hxq
  · by_cases hn : S.Nonempty
    · obtain ⟨a, ha⟩ := hn
      refine ⟨{a}, by simp, fun x hxp hxq => Finset.mem_singleton.mpr ?_⟩
      exact (Set.not_nontrivial_iff.mp hS) (show x ∈ S from ⟨hxp, hxq⟩) ha
    · exact ⟨∅, by simp, fun x hxp hxq => (hn ⟨x, hxp, hxq⟩).elim⟩

/-- Cardinal form of the two-circle intersection bound, for any finite candidate set. -/
theorem card_le_two_of_dist {C : Finset ℝ²} {p q : ℝ²} (hpq : p ≠ q) {r s : ℝ}
    (hC : ∀ x ∈ C, dist x p = r ∧ dist x q = s) : C.card ≤ 2 := by
  obtain ⟨T, hT, hmem⟩ := two_point_distance_cover hpq r s
  exact (Finset.card_le_card (show C ⊆ T from
    fun x hx => hmem x (hC x hx).1 (hC x hx).2)).trans hT

private theorem dist_eq_sqrt_of_sq_eq {x p : ℝ²} {d : ℝ} (h : dist x p ^ 2 = d) :
    dist x p = Real.sqrt d := by rw [← h, Real.sqrt_sq dist_nonneg]

/-- In particular, the squared-distance graph is `K_{2,3}`-free. This even allows
independent squared distances at the two pins. -/
theorem common_sq_neighbors_le_two (P : Finset ℝ²) {p q : ℝ²} (hpq : p ≠ q) (d₁ d₂ : ℝ) :
    (P.filter (fun x => dist x p ^ 2 = d₁ ∧ dist x q ^ 2 = d₂)).card ≤ 2 := by
  apply card_le_two_of_dist hpq (r := Real.sqrt d₁) (s := Real.sqrt d₂)
  intro x hx
  obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hx).2
  exact ⟨dist_eq_sqrt_of_sq_eq h₁, dist_eq_sqrt_of_sq_eq h₂⟩

/-- There is no (even non-induced) copy of `K_{2,3}` in the fixed-distance graph. -/
theorem sqDistGraph_free_K23 (d : ℝ) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Free (sqDistGraph d) := by
  intro h
  obtain ⟨A, B, hA, hB, hAB⟩ := SimpleGraph.completeBipartiteGraph_isContained_iff.mp h
  simp only [Fintype.card_fin] at hA hB
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have : B.card ≤ 2 := card_le_two_of_dist hpq (r := Real.sqrt d) (s := Real.sqrt d)
    fun x hx => ⟨dist_eq_sqrt_of_sq_eq (sqDistGraph_adj.mp (hAB hp hx).symm).2,
      dist_eq_sqrt_of_sq_eq (sqDistGraph_adj.mp (hAB hq hx).symm).2⟩
  omega

/-- A finite bipartite graph with neighborhoods `N x ⊆ B` for `x ∈ A` and
codegrees at most `k`. Count ordered pairs of *different* neighbors of each
`x`, then restore the diagonal term in the second moment. -/
theorem cauchy_of_codegree_le {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (N : α → Finset β) (k : ℕ)
    (hN : ∀ x ∈ A, N x ⊆ B)
    (hcodeg : ∀ z ∈ B.offDiag, (A.filter (fun x => z.1 ∈ N x ∧ z.2 ∈ N x)).card ≤ k) :
    (∑ x ∈ A, (N x).card) ^ 2 ≤ A.card * (k * B.offDiag.card + ∑ x ∈ A, (N x).card) := by
  classical
  let inc (x : α) (z : β × β) := z.1 ∈ N x ∧ z.2 ∈ N x
  have above (x : α) (hx : x ∈ A) : B.offDiag.bipartiteAbove inc x = (N x).offDiag := by
    ext z
    simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, inc]
    exact ⟨fun ⟨⟨_, _, hne⟩, hp, hq⟩ => ⟨hp, hq, hne⟩,
      fun ⟨hp, hq, hne⟩ => ⟨⟨hN x hx hp, hN x hx hq, hne⟩, hp, hq⟩⟩
  have walks : ∑ x ∈ A, (N x).offDiag.card ≤ k * B.offDiag.card := calc
    _ = ∑ x ∈ A, (B.offDiag.bipartiteAbove inc x).card :=
      Finset.sum_congr rfl fun x hx => congrArg Finset.card (above x hx).symm
    _ = ∑ z ∈ B.offDiag, (A.bipartiteBelow inc z).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow inc
    _ ≤ ∑ _z ∈ B.offDiag, k := Finset.sum_le_sum fun z hz => hcodeg z hz
    _ = _ := by simp [mul_comm]
  have split (x : α) : (N x).card ^ 2 = (N x).offDiag.card + (N x).card := by
    rw [sq, Finset.offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
  calc
    _ ≤ A.card * ∑ x ∈ A, (N x).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = A.card * ((∑ x ∈ A, (N x).offDiag.card) + ∑ x ∈ A, (N x).card) := by
      simp_rw [split, Finset.sum_add_distrib]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right walks _)

/-- Oriented chords, excluding loops even when `d = 0`. -/
noncomputable def orderedPairs (P : Finset ℝ²) (d : ℝ) : Finset (ℝ² × ℝ²) :=
  (P ×ˢ P).filter (fun z => (sqDistGraph d).Adj z.1 z.2)

@[simp] theorem mem_orderedPairs {P : Finset ℝ²} {d : ℝ} {p q : ℝ²} :
    (p, q) ∈ orderedPairs P d ↔ p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ dist p q ^ 2 = d := by
  simp [orderedPairs, and_assoc]

/-- For nonzero squared distance the off-diagonal condition is automatic. -/
theorem orderedPairs_eq_filter_of_ne_zero (P : Finset ℝ²) {d : ℝ} (hd : d ≠ 0) :
    orderedPairs P d = (P ×ˢ P).filter (fun z => dist z.1 z.2 ^ 2 = d) := by
  ext ⟨p, q⟩
  simp only [mem_orderedPairs, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun ⟨hp, hq, _, h⟩ => ⟨⟨hp, hq⟩, h⟩,
    fun ⟨⟨hp, hq⟩, h⟩ => ⟨hp, hq, fun he => hd (by simpa [he] using h.symm), h⟩⟩

/-- The walks with equal endpoints contribute exactly the ordered edge count;
the codegree bound of two is only used for different endpoints. -/
theorem orderedPairs_cauchy (P : Finset ℝ²) (d : ℝ) :
    (orderedPairs P d).card ^ 2 ≤ P.card * (2 * P.offDiag.card + (orderedPairs P d).card) := by
  classical
  let N (x : ℝ²) := P.filter (fun p => x ≠ p ∧ dist x p ^ 2 = d)
  have hE : (orderedPairs P d).card = ∑ x ∈ P, (N x).card := by
    simp only [orderedPairs, N, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product,
      sqDistGraph_adj]
  rw [hE]
  apply cauchy_of_codegree_le P P N 2 (fun _ _ => Finset.filter_subset _ _)
  intro z hz
  apply (Finset.card_le_card ?_).trans (common_sq_neighbors_le_two P (Finset.mem_offDiag.mp hz).2.2 d d)
  intro x hx
  obtain ⟨hxP, hp, hq⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxP, (Finset.mem_filter.mp hp).2.2, (Finset.mem_filter.mp hq).2.2⟩

/-- Uniform integer scarcity bound for the ordered squared-distance graph. -/
theorem orderedPairs_card_sq_le (P : Finset ℝ²) (d : ℝ) :
    (orderedPairs P d).card ^ 2 ≤ 3 * P.card ^ 3 := by
  have hE : (orderedPairs P d).card ≤ P.card * P.card := by
    simpa only [Finset.card_product] using
      (Finset.card_le_card (Finset.filter_subset _ (P ×ˢ P)) : (orderedPairs P d).card ≤ _)
  have hoff : P.offDiag.card ≤ P.card * P.card := by
    rw [Finset.offDiag_card]; exact Nat.sub_le _ _
  calc
    _ ≤ _ := orderedPairs_cauchy P d
    _ ≤ P.card * (2 * (P.card * P.card) + P.card * P.card) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 2 hoff) hE)
    _ = _ := by ring

/-- The actual unordered edges, as unordered pairs of points rather than a
numerical division of the ordered count. -/
noncomputable def unorderedPairs (P : Finset ℝ²) (d : ℝ) : Finset (Sym2 ℝ²) :=
  (orderedPairs P d).image (fun z => Sym2.mk z.1 z.2)

private theorem swap_mem_orderedPairs {P : Finset ℝ²} {d : ℝ} {z : ℝ² × ℝ²}
    (hz : z ∈ orderedPairs P d) : z.swap ∈ orderedPairs P d := by
  obtain ⟨hp, hq, hne, hd⟩ := mem_orderedPairs.mp hz
  exact mem_orderedPairs.mpr ⟨hq, hp, hne.symm, by rwa [dist_comm]⟩

@[simp] theorem mk_mem_unorderedPairs {P : Finset ℝ²} {d : ℝ} {p q : ℝ²} :
    Sym2.mk p q ∈ unorderedPairs P d ↔ (p, q) ∈ orderedPairs P d := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp h
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact swap_mem_orderedPairs hab
  · exact fun h => Finset.mem_image.mpr ⟨(p, q), h, rfl⟩

/-- Each unordered edge has exactly two orientations: the two-element fiber
is exhibited before taking its cardinality. -/
private theorem two_mul_card_image_mk {α : Type*} [DecidableEq α] (E : Finset (α × α))
    (hne : ∀ z ∈ E, z.1 ≠ z.2) (hswap : ∀ z ∈ E, z.swap ∈ E) :
    2 * (E.image (fun z => Sym2.mk z.1 z.2)).card = E.card := by
  classical
  let f (z : α × α) := Sym2.mk z.1 z.2
  symm
  calc
    E.card = ∑ e ∈ E.image f, (E.filter (fun z => f z = e)).card :=
      Finset.card_eq_sum_card_image f E
    _ = (E.image f).card * 2 := by
      apply Finset.sum_const_nat
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      have fiber : E.filter (fun z => f z = f u) = {u, u.swap} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, f, Sym2.mk_eq_mk_iff]
        refine ⟨And.right, fun h => ⟨?_, h⟩⟩
        rcases h with rfl | rfl
        · exact hu
        · exact hswap u hu
      rw [fiber, Finset.card_pair_eq_two_iff]
      exact fun h => hne u hu (congrArg Prod.fst h)
    _ = _ := Nat.mul_comm _ _

/-- Handshaking for the two explicit chord finsets. -/
theorem two_mul_card_unorderedPairs (P : Finset ℝ²) (d : ℝ) :
    2 * (unorderedPairs P d).card = (orderedPairs P d).card :=
  two_mul_card_image_mk _ (fun _ hz => (mem_orderedPairs.mp hz).2.2.1)
    (fun _ hz => swap_mem_orderedPairs hz)

/-- Unordered fixed squared chords satisfy `4 u² ≤ 3 n³`. -/
theorem four_mul_unorderedPairs_card_sq_le (P : Finset ℝ²) (d : ℝ) :
    4 * (unorderedPairs P d).card ^ 2 ≤ 3 * P.card ^ 3 := calc
  _ = (2 * (unorderedPairs P d).card) ^ 2 := by ring
  _ = (orderedPairs P d).card ^ 2 := by rw [two_mul_card_unorderedPairs]
  _ ≤ _ := orderedPairs_card_sq_le P d

/-- In particular the unordered count has the simple integer bound `u² ≤ n³`. -/
theorem unorderedPairs_card_sq_le (P : Finset ℝ²) (d : ℝ) :
    (unorderedPairs P d).card ^ 2 ≤ P.card ^ 3 := by
  have := four_mul_unorderedPairs_card_sq_le P d
  omega

/-- The unordered finset counts precisely mathlib's `edgeFinset` on the induced graph. -/
theorem card_edgeFinset_induce (P : Finset ℝ²) (d : ℝ) :
    ((sqDistGraph d).induce (P : Set ℝ²)).edgeFinset.card = (unorderedPairs P d).card := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_card_unorderedPairs, SimpleGraph.two_mul_card_edgeFinset]
  refine Finset.card_bij (fun z _ => (z.1.1, z.2.1)) ?_ ?_ ?_
  · intro z hz
    exact mem_orderedPairs.mpr ⟨z.1.2, z.2.2, (Finset.mem_filter.mp hz).2⟩
  · intro z _ w _ he
    exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Subtype.ext (Prod.mk.inj he).2)
  · intro z hz
    obtain ⟨hp, hq, hadj⟩ := mem_orderedPairs.mp hz
    exact ⟨(⟨z.1, hp⟩, ⟨z.2, hq⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

/-- Edge bound stated directly for the induced mathlib simple graph. -/
theorem induced_edgeFinset_card_sq_le (P : Finset ℝ²) (d : ℝ) :
    4 * ((sqDistGraph d).induce (P : Set ℝ²)).edgeFinset.card ^ 2 ≤ 3 * P.card ^ 3 := by
  rw [card_edgeFinset_induce]
  exact four_mul_unorderedPairs_card_sq_le P d

/-- Convert the integer scarcity estimate to its real `n ^ (3/2)` form, including `n = 0`. -/
theorem le_rpow_three_halves_of_sq_le {e n k : ℕ} (h : e ^ 2 ≤ k * n ^ 3) :
    (e : ℝ) ≤ Real.sqrt k * (n : ℝ) ^ (3 / 2 : ℝ) := calc
  _ ≤ Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3) := Real.le_sqrt_of_sq_le (by exact_mod_cast h)
  _ = _ := by
    rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_eq_rpow ((n : ℝ) ^ 3),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
    norm_num

private theorem isBigO_three_halves_of_sq_le {ι : Type*} (l : Filter ι) (e n : ι → ℕ) (k : ℕ)
    (h : ∀ i, e i ^ 2 ≤ k * n i ^ 3) :
    (fun i => (e i : ℝ)) =O[l] (fun i => (n i : ℝ) ^ (3 / 2 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (Real.sqrt k)
  apply Filter.Eventually.of_forall
  intro i
  simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    using le_rpow_three_halves_of_sq_le (h i)

/-- The big-O bound is uniform, even if the chosen squared distance varies with the configuration. -/
theorem orderedPairs_isBigO {ι : Type*} (l : Filter ι) (P : ι → Finset ℝ²) (d : ι → ℝ) :
    (fun i => ((orderedPairs (P i) (d i)).card : ℝ)) =O[l]
      (fun i => ((P i).card : ℝ) ^ (3 / 2 : ℝ)) :=
  isBigO_three_halves_of_sq_le l _ _ 3 (fun i => orderedPairs_card_sq_le (P i) (d i))

/-- The corresponding uniform big-O bound for unordered pairs. -/
theorem unorderedPairs_isBigO {ι : Type*} (l : Filter ι) (P : ι → Finset ℝ²) (d : ι → ℝ) :
    (fun i => ((unorderedPairs (P i) (d i)).card : ℝ)) =O[l]
      (fun i => ((P i).card : ℝ) ^ (3 / 2 : ℝ)) :=
  isBigO_three_halves_of_sq_le l _ _ 1 fun i =>
    (unorderedPairs_card_sq_le (P i) (d i)).trans_eq (one_mul _).symm

/-- Ordered chords whose squared distance belongs to a finite palette `D`. -/
noncomputable def orderedPairsIn (P : Finset ℝ²) (D : Finset ℝ) : Finset (ℝ² × ℝ²) :=
  D.biUnion (orderedPairs P)

/-- Unordered chords for a finite palette of allowed squared distances. -/
noncomputable def unorderedPairsIn (P : Finset ℝ²) (D : Finset ℝ) : Finset (Sym2 ℝ²) :=
  (orderedPairsIn P D).image (fun z => Sym2.mk z.1 z.2)

@[simp] theorem mem_orderedPairsIn {P : Finset ℝ²} {D : Finset ℝ} {p q : ℝ²} :
    (p, q) ∈ orderedPairsIn P D ↔ p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ dist p q ^ 2 ∈ D := by
  simp only [orderedPairsIn, Finset.mem_biUnion, mem_orderedPairs]
  exact ⟨fun ⟨_, hd, hp, hq, hne, he⟩ => ⟨hp, hq, hne, he ▸ hd⟩,
    fun ⟨hp, hq, hne, hd⟩ => ⟨_, hd, hp, hq, hne, rfl⟩⟩

@[simp] theorem orderedPairsIn_singleton (P : Finset ℝ²) (d : ℝ) :
    orderedPairsIn P {d} = orderedPairs P d := by simp [orderedPairsIn]

@[simp] theorem unorderedPairsIn_singleton (P : Finset ℝ²) (d : ℝ) :
    unorderedPairsIn P {d} = unorderedPairs P d := by simp [unorderedPairsIn, unorderedPairs]

theorem two_mul_card_unorderedPairsIn (P : Finset ℝ²) (D : Finset ℝ) :
    2 * (unorderedPairsIn P D).card = (orderedPairsIn P D).card := by
  apply two_mul_card_image_mk _ (fun _ hz => (mem_orderedPairsIn.mp hz).2.2.1)
  intro z hz
  obtain ⟨d, hd, hz⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨d, hd, swap_mem_orderedPairs hz⟩

/-- The finite-palette count is linear in the number of allowed values before squaring. -/
theorem orderedPairsIn_card_sq_le (P : Finset ℝ²) (D : Finset ℝ) :
    (orderedPairsIn P D).card ^ 2 ≤ D.card ^ 2 * (3 * P.card ^ 3) := calc
  _ ≤ (∑ d ∈ D, (orderedPairs P d).card) ^ 2 := Nat.pow_le_pow_left Finset.card_biUnion_le 2
  _ ≤ D.card * ∑ d ∈ D, (orderedPairs P d).card ^ 2 := sq_sum_le_card_mul_sum_sq
  _ ≤ D.card * ∑ _d ∈ D, 3 * P.card ^ 3 :=
    Nat.mul_le_mul_left _ (Finset.sum_le_sum fun d _ => orderedPairs_card_sq_le P d)
  _ = _ := by simp [sq, mul_assoc]

/-- For the finite palette the same factor of four is saved when counting unordered pairs. -/
theorem four_mul_unorderedPairsIn_card_sq_le (P : Finset ℝ²) (D : Finset ℝ) :
    4 * (unorderedPairsIn P D).card ^ 2 ≤ D.card ^ 2 * (3 * P.card ^ 3) := calc
  _ = (2 * (unorderedPairsIn P D).card) ^ 2 := by ring
  _ = (orderedPairsIn P D).card ^ 2 := by rw [two_mul_card_unorderedPairsIn]
  _ ≤ _ := orderedPairsIn_card_sq_le P D

/-- All radius-`r` centers through both endpoints of at least one chord in `E`.
The centers are points in the ambient plane, not necessarily members of `P`. -/
def centerSet (E : Finset (Sym2 ℝ²)) (r : ℝ) : Set ℝ² :=
  {c | ∃ e ∈ E, ∀ p ∈ e, dist c p = r}

/-- A collection of non-diagonal unordered pairs gives genuinely finitely many centers,
at most two per pair, even before imposing a third pin or any other conditions. -/
theorem centerSet_finite_and_ncard_le (E : Finset (Sym2 ℝ²)) (r : ℝ)
    (hne : ∀ e ∈ E, ¬e.IsDiag) :
    (centerSet E r).Finite ∧ (centerSet E r).ncard ≤ 2 * E.card := by
  classical
  have hc (e : E) : ∃ T : Finset ℝ², T.card ≤ 2 ∧
      ∀ c : ℝ², (∀ p ∈ (e : Sym2 ℝ²), dist c p = r) → c ∈ T := by
    rcases e with ⟨e, he⟩
    obtain ⟨p, q⟩ := e
    have hpq : p ≠ q := fun h => hne _ he (Sym2.mk_isDiag_iff.mpr h)
    obtain ⟨T, hT, hmem⟩ := two_point_distance_cover hpq r r
    exact ⟨T, hT, fun c h => hmem c (h p (Sym2.mem_mk_left p q)) (h q (Sym2.mem_mk_right p q))⟩
  choose T hT hmem using hc
  let U := Finset.univ.biUnion T
  have hsub : centerSet E r ⊆ (U : Set ℝ²) := by
    rintro c ⟨e, he, h⟩
    exact Finset.mem_biUnion.mpr ⟨⟨e, he⟩, Finset.mem_univ _, hmem ⟨e, he⟩ c h⟩
  refine ⟨U.finite_toSet.subset hsub, ?_⟩
  calc
    _ ≤ (U : Set ℝ²).ncard := Set.ncard_le_ncard hsub U.finite_toSet
    _ = U.card := Set.ncard_coe_finset _
    _ ≤ ∑ e : E, (T e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e : E, 2 := Finset.sum_le_sum fun e _ => hT e
    _ = _ := by simp [mul_comm]

/-- A marked radius-`r` center has *some* chord from `P` with squared length in `D`.
No chord-selection function, injectivity of selections, or third vertex is required. -/
def HasChordIn (P : Finset ℝ²) (D : Finset ℝ) (r : ℝ) (c : ℝ²) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist p q ^ 2 ∈ D ∧ dist c p = r ∧ dist c q = r

theorem mem_centerSet_unorderedPairsIn {P : Finset ℝ²} {D : Finset ℝ} {r : ℝ} {c : ℝ²} :
    c ∈ centerSet (unorderedPairsIn P D) r ↔ HasChordIn P D r c := by
  constructor
  · rintro ⟨e, he, hc⟩
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hp, hq, hne, hd⟩ := mem_orderedPairsIn.mp hpq
    exact ⟨p, hp, q, hq, hne, hd, Sym2.ball.mp hc⟩
  · rintro ⟨p, hp, q, hq, hne, hd, h₁, h₂⟩
    exact ⟨Sym2.mk p q, Finset.mem_image.mpr ⟨(p, q), mem_orderedPairsIn.mpr ⟨hp, hq, hne, hd⟩, rfl⟩,
      Sym2.ball.mpr ⟨h₁, h₂⟩⟩

/-- Counting distinct marked centers costs at most two per *unordered* allowed chord. -/
theorem centers_card_le_twice_unorderedPairsIn (P C : Finset ℝ²) (D : Finset ℝ) (r : ℝ)
    (hC : ∀ c ∈ C, HasChordIn P D r c) : C.card ≤ 2 * (unorderedPairsIn P D).card := by
  have hne : ∀ e ∈ unorderedPairsIn P D, ¬e.IsDiag := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    exact fun h => (mem_orderedPairsIn.mp hz).2.2.1 (Sym2.mk_isDiag_iff.mp h)
  obtain ⟨hfin, hcard⟩ := centerSet_finite_and_ncard_le (unorderedPairsIn P D) r hne
  have hsub : (C : Set ℝ²) ⊆ centerSet (unorderedPairsIn P D) r :=
    fun c hc => mem_centerSet_unorderedPairsIn.mpr (hC c hc)
  simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard hsub hfin).trans hcard

/-- Fixed nonzero squared distance: the witnesses are automatically distinct.
In particular take `r = 1` for distinct unit-circle centers. -/
theorem centers_card_le_twice_unorderedPairs (P C : Finset ℝ²) {d : ℝ} (hd : d ≠ 0) (r : ℝ)
    (hC : ∀ c ∈ C, ∃ p ∈ P, ∃ q ∈ P, dist p q ^ 2 = d ∧ dist c p = r ∧ dist c q = r) :
    C.card ≤ 2 * (unorderedPairs P d).card := by
  rw [← unorderedPairsIn_singleton]
  apply centers_card_le_twice_unorderedPairsIn P C {d} r
  intro c hc
  obtain ⟨p, hp, q, hq, hlen, h₁, h₂⟩ := hC c hc
  exact ⟨p, hp, q, hq, fun h => hd (by simpa [h] using hlen.symm),
    Finset.mem_singleton.mpr hlen, h₁, h₂⟩

/-- Uniform `O(n^{3/2})` integer bound for the distinct marked centers themselves. -/
theorem centers_card_sq_le (P C : Finset ℝ²) {d : ℝ} (hd : d ≠ 0) (r : ℝ)
    (hC : ∀ c ∈ C, ∃ p ∈ P, ∃ q ∈ P, dist p q ^ 2 = d ∧ dist c p = r ∧ dist c q = r) :
    C.card ^ 2 ≤ 3 * P.card ^ 3 := by
  have h := centers_card_le_twice_unorderedPairs P C hd r hC
  rw [two_mul_card_unorderedPairs] at h
  exact (Nat.pow_le_pow_left h 2).trans (orderedPairs_card_sq_le P d)

/-- A finite palette of `k` squared distances costs a factor `k²` in the squared bound. -/
theorem centers_card_sq_le_of_hasChordIn (P C : Finset ℝ²) (D : Finset ℝ) (r : ℝ)
    (hC : ∀ c ∈ C, HasChordIn P D r c) : C.card ^ 2 ≤ D.card ^ 2 * (3 * P.card ^ 3) := by
  have h := centers_card_le_twice_unorderedPairsIn P C D r hC
  rw [two_mul_card_unorderedPairsIn] at h
  exact (Nat.pow_le_pow_left h 2).trans (orderedPairsIn_card_sq_le P D)

/-- List version; duplicates in the list of squared lengths do not cause any problem. -/
theorem centers_card_sq_le_of_list (P C : Finset ℝ²) (L : List ℝ) (r : ℝ)
    (hC : ∀ c ∈ C, ∃ p ∈ P, ∃ q ∈ P,
      p ≠ q ∧ dist p q ^ 2 ∈ L ∧ dist c p = r ∧ dist c q = r) :
    C.card ^ 2 ≤ L.length ^ 2 * (3 * P.card ^ 3) := by
  have h : ∀ c ∈ C, HasChordIn P L.toFinset r c := by simpa [HasChordIn] using hC
  exact (centers_card_sq_le_of_hasChordIn P C L.toFinset r h).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left L.toFinset_card_le 2))

end Erdos104.FixedChord
