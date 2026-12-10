import FormalConjecturesUtil

/-!
# Transfer of repeated joins to an original codegree tail

All masses count ordered pairs of distinct endpoints. For a pair of quotient vertices,
use the union of their common-neighbor clusters as the available middle vertices. A
middle vertex that does not give a path is missing an edge to at least one endpoint.
Summing this observation over the endpoint rectangle charges the loss to the two
missing-edge budgets. No upper bound on cluster size or maximum degree is needed.
-/

namespace Erdos713.Compress

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Size of the common neighborhood. There is no special convention on the diagonal. -/
def qrepCodeg (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card

@[simp] theorem qrepCodeg_self (u : V) : qrepCodeg G u u = G.degree u := by
  simp [qrepCodeg]

/-- Codegree weight of an ordered, *distinct* pair in the closed upper tail. -/
noncomputable def qrepTailWeight (T : ℝ) (u v : V) : ℝ :=
  if u ≠ v ∧ T ≤ (qrepCodeg G u v : ℝ) then (qrepCodeg G u v : ℝ) else 0

/-- Total codegree mass of the ordered, distinct endpoint pairs of codegree at least `T`. -/
noncomputable def qrepTailMass (T : ℝ) : ℝ := ∑ u, ∑ v, qrepTailWeight G T u v

/-- Quotient repeated join mass is the tail at two, *weighted by codegree*. -/
noncomputable abbrev qrepRepeatedMass : ℝ := qrepTailMass G 2

theorem qrepTailMass_eq_sum_filter (T : ℝ) : qrepTailMass G T =
    ∑ u, ∑ v ∈ Finset.univ.filter (fun v => u ≠ v ∧ T ≤ (qrepCodeg G u v : ℝ)),
      (qrepCodeg G u v : ℝ) := by
  simp only [qrepTailMass, qrepTailWeight, Finset.sum_filter]

/-- The real mass at two is the cast of the corresponding natural path count. -/
theorem qrepRepeatedMass_eq_natCast : qrepRepeatedMass G =
    ((∑ u, ∑ v ∈ Finset.univ.filter (fun v => u ≠ v ∧ 2 ≤ qrepCodeg G u v),
      qrepCodeg G u v : ℕ) : ℝ) := by
  rw [qrepRepeatedMass, qrepTailMass_eq_sum_filter]
  norm_cast

theorem qrepTailWeight_nonneg (T : ℝ) (u v : V) : 0 ≤ qrepTailWeight G T u v := by
  unfold qrepTailWeight
  split <;> positivity

/-- The missing-edge hypothesis is exactly a raw edge-count lower bound, even on empty blocks. -/
theorem qrep_missing_le_iff_edges (A B : Finset V) (eps : ℝ) :
    (∑ u ∈ A, ((B \ G.neighborFinset u).card : ℝ)) ≤ eps * A.card * B.card ↔
      ((A.card : ℝ) * B.card) * (1 - eps) ≤ ∑ u ∈ A, ((G.neighborFinset u ∩ B).card : ℝ) := by
  have h (u : V) : ((B \ G.neighborFinset u).card : ℝ) + (G.neighborFinset u ∩ B).card =
      B.card := by
    rw [Finset.inter_comm]
    exact_mod_cast Finset.card_sdiff_add_card_inter B (G.neighborFinset u)
  have hsum := Finset.sum_congr (s₁ := A) rfl (fun u _ => h u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  constructor <;> intro he <;> linarith only [hsum, he]

/-- Every available middle vertex is either a join or is missed by an endpoint. -/
private theorem qrep_card_le_codeg_add_missing (W : Finset V) (u v : V) :
    W.card ≤ qrepCodeg G u v + (W \ G.neighborFinset u).card +
      (W \ G.neighborFinset v).card := by
  let U := G.neighborFinset u
  let S := G.neighborFinset v
  have h₁ := Finset.card_sdiff_add_card_inter W U
  have h₂ := Finset.card_sdiff_add_card_inter (W ∩ U) S
  have h₃ : ((W ∩ U) \ S).card ≤ (W \ S).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff_left S Finset.inter_subset_left)
  have h₄ : ((W ∩ U) ∩ S).card ≤ (U ∩ S).card :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_right (fun _ h => h))
  change W.card ≤ (U ∩ S).card + (W \ U).card + (W \ S).card
  omega

private theorem qrep_pair_lower (W : Finset V) {T : ℝ} (hT : 0 ≤ T) {u v : V} (huv : u ≠ v) :
    (W.card : ℝ) - T - (W \ G.neighborFinset u).card - (W \ G.neighborFinset v).card ≤
      qrepTailWeight G T u v := by
  have h : (W.card : ℝ) ≤ (qrepCodeg G u v : ℝ) + (W \ G.neighborFinset u).card +
      (W \ G.neighborFinset v).card := by exact_mod_cast qrep_card_le_codeg_add_missing G W u v
  by_cases ht : T ≤ (qrepCodeg G u v : ℝ)
  · rw [qrepTailWeight, if_pos ⟨huv, ht⟩]
    linarith only [h, hT]
  · rw [qrepTailWeight, if_neg (fun h => ht h.2)]
    linarith only [h, lt_of_not_ge ht]

/-- Finite first-moment bound for three sets. The endpoints range over `A × B` and
`W` is any pool of available middle vertices. The tail weight counts full codegrees,
so witnesses outside `W` need not be excluded. -/
theorem qrep_three_set_tail_lower (A B W : Finset V) (hAB : Disjoint A B) {eps T : ℝ}
    (hT : 0 ≤ T)
    (hA : (∑ u ∈ A, ((W \ G.neighborFinset u).card : ℝ)) ≤ eps * A.card * W.card)
    (hB : (∑ v ∈ B, ((W \ G.neighborFinset v).card : ℝ)) ≤ eps * B.card * W.card) :
    ((1 - 2 * eps) * W.card - T) * A.card * B.card ≤
      ∑ u ∈ A, ∑ v ∈ B, qrepTailWeight G T u v := by
  have h := Finset.sum_le_sum (s := A) fun u hu => Finset.sum_le_sum (s := B) fun v hv =>
    qrep_pair_lower G W hT (show u ≠ v from fun e => Finset.disjoint_left.mp hAB hu (e ▸ hv))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  linarith only [h, mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg B.card : 0 ≤ (B.card : ℝ)),
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg A.card : 0 ≤ (A.card : ℝ))]

/-- A disjoint union of near-full target blocks has the same deficiency bound. -/
theorem qrep_missing_biUnion (A : Finset V) (S : Finset I) (C : I → Finset V)
    (hdis : Pairwise fun i j => Disjoint (C i) (C j)) {eps : ℝ}
    (hd : ∀ k ∈ S, (∑ u ∈ A, ((C k \ G.neighborFinset u).card : ℝ)) ≤
      eps * A.card * (C k).card) :
    (∑ u ∈ A, (((S.biUnion C) \ G.neighborFinset u).card : ℝ)) ≤
      eps * A.card * (S.biUnion C).card := by
  have hcard : (S.biUnion C).card = ∑ k ∈ S, (C k).card :=
    Finset.card_biUnion fun _ _ _ _ h => hdis h
  have hdiff (u : V) : S.biUnion C \ G.neighborFinset u =
      S.biUnion (fun k => C k \ G.neighborFinset u) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    grind
  calc
    _ ≤ ∑ u ∈ A, ∑ k ∈ S, ((C k \ G.neighborFinset u).card : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      rw [hdiff]
      exact_mod_cast Finset.card_biUnion_le
    _ = ∑ k ∈ S, ∑ u ∈ A, ((C k \ G.neighborFinset u).card : ℝ) := Finset.sum_comm
    _ ≤ ∑ k ∈ S, eps * A.card * (C k).card := Finset.sum_le_sum hd
    _ = _ := by rw [hcard, Nat.cast_sum, Finset.mul_sum]

/-- Numerical form of the first-moment surplus. With `t ≥ 2`, the low-pair budget
`3s/2` is at most `3st/4`, while near-full blocks provide at least `.98 · .95st`. -/
private theorem qrep_surplus {s eps t w a b : ℝ} (hs : 0 < s) (heps : eps ≤ 1 / 100)
    (ht : 2 ≤ t) (hw : 19 / 20 * s * t ≤ w) (ha : 19 / 20 * s ≤ a)
    (hb : 19 / 20 * s ≤ b) :
    3 / 20 * s ^ 3 * t ≤ ((1 - 2 * eps) * w - 3 / 2 * s) * a * b := by
  have ht0 : 0 ≤ t := by linarith only [ht]
  have hst := mul_nonneg hs.le ht0
  have hw0 : 0 ≤ w := by linarith only [hw, hst]
  have hfull : 98 / 100 * w ≤ (1 - 2 * eps) * w :=
    mul_le_mul_of_nonneg_right (by linarith only [heps]) hw0
  have hmid : 9 / 50 * s * t ≤ (1 - 2 * eps) * w - 3 / 2 * s := by
    linarith only [hfull, hw, mul_le_mul_of_nonneg_left ht hs.le, hst]
  have hm0 : 0 ≤ (1 - 2 * eps) * w - 3 / 2 * s := (by positivity : 0 ≤ 9 / 50 * s * t).trans hmid
  have ha0 : 0 ≤ a := (by positivity : 0 ≤ 19 / 20 * s).trans ha
  calc
    _ ≤ (9 / 50 * s * t) * (19 / 20 * s) * (19 / 20 * s) := by
      linarith only [mul_nonneg (pow_nonneg hs.le 3) ht0]
    _ ≤ _ := by gcongr

variable [Fintype I] [DecidableEq I] (Q : SimpleGraph I) [DecidableRel Q.Adj] (C : I → Finset V)

/-- Local charge: each distinct quotient pair of codegree `t ≥ 2` forces at least
`(3/20) s³ t` units of original high-codegree mass on its own endpoint rectangle. -/
theorem qrep_block_tail_lower (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    {s eps : ℝ} (hs : 0 < s) (hlo : ∀ i, 19 / 20 * s ≤ ((C i).card : ℝ))
    (heps : eps ≤ 1 / 100) (hd : ∀ ⦃i k⦄, Q.Adj i k →
      (∑ u ∈ C i, ((C k \ G.neighborFinset u).card : ℝ)) ≤ eps * (C i).card * (C k).card)
    {i j : I} (hij : i ≠ j) (ht : 2 ≤ qrepCodeg Q i j) :
    3 / 20 * s ^ 3 * (qrepCodeg Q i j : ℝ) ≤
      ∑ u ∈ C i, ∑ v ∈ C j, qrepTailWeight G (3 / 2 * s) u v := by
  let S := Q.neighborFinset i ∩ Q.neighborFinset j
  let W := S.biUnion C
  have hc : W.card = ∑ k ∈ S, (C k).card := Finset.card_biUnion fun _ _ _ _ h => hdis h
  have hw : 19 / 20 * s * (qrepCodeg Q i j : ℝ) ≤ W.card := by
    calc
      _ = ∑ _k ∈ S, 19 / 20 * s := by
        simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_comm _ _
      _ ≤ ∑ k ∈ S, ((C k).card : ℝ) := Finset.sum_le_sum fun k _ => hlo k
      _ = _ := by exact_mod_cast hc.symm
  have hmiss (a : I) (hadj : ∀ k ∈ S, Q.Adj a k) :
      (∑ u ∈ C a, ((W \ G.neighborFinset u).card : ℝ)) ≤ eps * (C a).card * W.card :=
    qrep_missing_biUnion G (C a) S C hdis fun k hk => hd (hadj k hk)
  exact (qrep_surplus hs heps (by exact_mod_cast ht) hw (hlo i) (hlo j)).trans
    (qrep_three_set_tail_lower G (C i) (C j) W (hdis hij) (by positivity)
      (hmiss i fun k hk => (Q.mem_neighborFinset i k).mp (Finset.mem_inter.mp hk).1)
      (hmiss j fun k hk => (Q.mem_neighborFinset j k).mp (Finset.mem_inter.mp hk).2))

omit [DecidableEq I] in
/-- No overcounting even when the clusters cover only part of the vertex set. -/
private theorem qrep_sum_clusters_le (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) : (∑ i, ∑ u ∈ C i, f u) ≤ ∑ u, f u := by
  rw [← Finset.sum_biUnion (f := f) (fun _ _ _ _ h => hdis h)]
  exact Finset.sum_le_univ_sum_of_nonneg hf

omit [DecidableEq I] in
private theorem qrep_sum_blocks_le (hdis : Pairwise fun i j => Disjoint (C i) (C j)) (T : ℝ) :
    (∑ i, ∑ j, ∑ u ∈ C i, ∑ v ∈ C j, qrepTailWeight G T u v) ≤ qrepTailMass G T := by
  calc
    _ = ∑ i, ∑ u ∈ C i, ∑ j, ∑ v ∈ C j, qrepTailWeight G T u v :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ i, ∑ u ∈ C i, ∑ v, qrepTailWeight G T u v :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ =>
        qrep_sum_clusters_le C hdis _ (qrepTailWeight_nonneg G T u)
    _ ≤ _ := qrep_sum_clusters_le C hdis _ fun u =>
      Finset.sum_nonneg fun v _ => qrepTailWeight_nonneg G T u v

/-- **Repeated-join transfer.** For a partial partition into clusters of size at least
`0.95 s`, retain any quotient edges with missing-edge fraction at most `eps ≤ 0.01`.
Then the ordered repeated join mass, times `s³`, is at most `20/3` times the original
ordered codegree mass above the inclusive cutoff `1.5 s`. -/
theorem qrep_repeatedMass_le (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    {s eps : ℝ} (hs : 0 < s) (hlo : ∀ i, 19 / 20 * s ≤ ((C i).card : ℝ))
    (heps : eps ≤ 1 / 100) (hd : ∀ ⦃i k⦄, Q.Adj i k →
      (∑ u ∈ C i, ((C k \ G.neighborFinset u).card : ℝ)) ≤ eps * (C i).card * (C k).card) :
    s ^ 3 * qrepRepeatedMass Q ≤ 20 / 3 * qrepTailMass G (3 / 2 * s) := by
  have hrect (i j : I) : 3 / 20 * s ^ 3 * qrepTailWeight Q 2 i j ≤
      ∑ u ∈ C i, ∑ v ∈ C j, qrepTailWeight G (3 / 2 * s) u v := by
    by_cases h : i ≠ j ∧ (2 : ℝ) ≤ qrepCodeg Q i j
    · rw [qrepTailWeight, if_pos h]
      exact qrep_block_tail_lower G Q C hdis hs hlo heps hd h.1 (by exact_mod_cast h.2)
    · rw [qrepTailWeight, if_neg h, mul_zero]
      exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => qrepTailWeight_nonneg G _ u v
  have h := (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hrect i j).trans (qrep_sum_blocks_le G C hdis _)
  simp only [← Finset.mul_sum] at h
  change 3 / 20 * s ^ 3 * qrepRepeatedMass Q ≤ _ at h
  linarith only [h]

end Erdos713.Compress
