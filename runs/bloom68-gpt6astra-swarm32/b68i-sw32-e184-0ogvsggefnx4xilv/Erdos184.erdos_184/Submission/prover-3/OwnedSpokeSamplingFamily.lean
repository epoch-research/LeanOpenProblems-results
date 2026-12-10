import Submission.OwnedSpokeSampling

/-!
# Finite families of owned-spoke pools

Choose an inexpensive outcome separately for each bin, then assemble these
outcomes by classical choice. Pools may overlap and require no mutual
independence. The main conclusions are pure finite-set existence statements.
Pairwise disjoint owner bins turn a per-owner charge at most one into a total
charge at most the number of vertices.

No degree scales, orientation existence, or global decomposition theorem are
assumed or proved in this module.
-/

open scoped BigOperators

namespace OwnedSpokeSampling

noncomputable section

open scoped Classical in
/-- The deterministic pool bound for a finite set of indices. All parameter
hypotheses are local to that set; values outside it are irrelevant. -/
theorem exists_pools_finset {V I : Type*} [Fintype V] [DecidableEq V]
    (J : Finset I) (A : I → Finset V) (N : V → Finset V)
    (p r W : I → ℝ) (d : V → ℝ)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    (hW : ∀ j ∈ J, 0 ≤ W j) (hd : ∀ u, 0 ≤ d u)
    (hmean : ∀ j ∈ J, ∀ u ∈ A j, 2 * r j ≤ p j * (N u).card) :
    ∃ U : I → Finset V,
      (∑ j ∈ J, (W j * ((U j).card : ℝ) +
        ∑ u ∈ (A j).filter (fun u => ((N u ∩ U j).card : ℝ) < r j), d u)) ≤
      (Fintype.card V : ℝ) * (∑ j ∈ J, W j * p j) +
        ∑ j ∈ J, ∑ u ∈ A j, d u * Real.exp (-(p j * (N u).card) / 8) := by
  have hex : ∀ j : {j // j ∈ J}, ∃ U : Finset V,
      W j * (U.card : ℝ) +
          ∑ u ∈ (A j).filter (fun u => ((N u ∩ U).card : ℝ) < r j), d u ≤
        (Fintype.card V : ℝ) * (W j * p j) +
          ∑ u ∈ A j, d u * Real.exp (-(p j * (N u).card) / 8) := by
    intro j
    exact exists_pool (p j) (hp0 j j.property) (hp1 j j.property) (A j) N
      (r j) (W j) (hW j j.property) d (fun u _ => hd u) (hmean j j.property)
  choose U hU using hex
  let U' : I → Finset V := fun j => if hj : j ∈ J then U ⟨j, hj⟩ else ∅
  refine ⟨U', ?_⟩
  calc
    _ ≤ ∑ j ∈ J, ((Fintype.card V : ℝ) * (W j * p j) +
        ∑ u ∈ A j, d u * Real.exp (-(p j * (N u).card) / 8)) := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [U', dif_pos hj] using hU ⟨j, hj⟩
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

open scoped Classical in
/-- Main finite-type API: the sum of actual pool-size and bad-owner costs is
bounded by the total expected mass and the explicit exponential penalties.
Empty vertex and index types, empty neighbour sets, the endpoint parameters,
and negative or zero real thresholds are all allowed. -/
theorem exists_pools {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (A : I → Finset V) (N : V → Finset V) (p r W : I → ℝ) (d : V → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hW : ∀ j, 0 ≤ W j) (hd : ∀ u, 0 ≤ d u)
    (hmean : ∀ j, ∀ u ∈ A j, 2 * r j ≤ p j * (N u).card) :
    ∃ U : I → Finset V,
      (∑ j, (W j * ((U j).card : ℝ) +
        ∑ u ∈ (A j).filter (fun u => ((N u ∩ U j).card : ℝ) < r j), d u)) ≤
      (Fintype.card V : ℝ) * (∑ j, W j * p j) +
        ∑ j, ∑ u ∈ A j, d u * Real.exp (-(p j * (N u).card) / 8) := by
  exact exists_pools_finset Finset.univ A N p r W d
    (fun j _ => hp0 j) (fun j _ => hp1 j) (fun j _ => hW j) hd
    (fun j _ => hmean j)

/-- Pairwise disjoint owner sets cannot charge a vertex twice. The charge is
allowed to depend on the bin, so no common bound function is required. -/
theorem sum_ownerCharges_le_card {V I : Type*} [Fintype V] [DecidableEq V]
    (J : Finset I) (A : I → Finset V) (b : I → V → ℝ)
    (hdisj : (J : Set I).PairwiseDisjoint A)
    (hb : ∀ j ∈ J, ∀ u ∈ A j, b j u ≤ 1) :
    (∑ j ∈ J, ∑ u ∈ A j, b j u) ≤ (Fintype.card V : ℝ) := by
  classical
  calc
    _ ≤ ∑ j ∈ J, ∑ _u ∈ A j, (1 : ℝ) :=
      Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun u hu => hb j hj u hu))
    _ = ((J.biUnion A).card : ℝ) := by
      rw [Finset.card_biUnion hdisj, Nat.cast_sum]
      simp
    _ ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ _)

open scoped Classical in
/-- Disjoint owner bins and a per-owner exponential charge at most one give
one additional unit of total cost per ambient vertex. -/
theorem exists_pools_finset_disjoint {V I : Type*} [Fintype V] [DecidableEq V]
    (J : Finset I) (A : I → Finset V) (N : V → Finset V)
    (p r W : I → ℝ) (d : V → ℝ)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    (hW : ∀ j ∈ J, 0 ≤ W j) (hd : ∀ u, 0 ≤ d u)
    (hmean : ∀ j ∈ J, ∀ u ∈ A j, 2 * r j ≤ p j * (N u).card)
    (hdisj : (J : Set I).PairwiseDisjoint A)
    (hsmall : ∀ j ∈ J, ∀ u ∈ A j,
      d u * Real.exp (-(p j * (N u).card) / 8) ≤ 1) :
    ∃ U : I → Finset V,
      (∑ j ∈ J, (W j * ((U j).card : ℝ) +
        ∑ u ∈ (A j).filter (fun u => ((N u ∩ U j).card : ℝ) < r j), d u)) ≤
      (Fintype.card V : ℝ) * (1 + ∑ j ∈ J, W j * p j) := by
  obtain ⟨U, hU⟩ := exists_pools_finset J A N p r W d hp0 hp1 hW hd hmean
  refine ⟨U, hU.trans ?_⟩
  calc
    _ ≤ (Fintype.card V : ℝ) * (∑ j ∈ J, W j * p j) + Fintype.card V :=
      add_le_add le_rfl (sum_ownerCharges_le_card J A
        (fun j u => d u * Real.exp (-(p j * (N u).card) / 8)) hdisj hsmall)
    _ = _ := by ring

open scoped Classical in
/-- Finite-type disjoint-bin API. Pools themselves need not be disjoint. -/
theorem exists_pools_disjoint {V I : Type*}
    [Fintype V] [DecidableEq V] [Fintype I]
    (A : I → Finset V) (N : V → Finset V) (p r W : I → ℝ) (d : V → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hW : ∀ j, 0 ≤ W j) (hd : ∀ u, 0 ≤ d u)
    (hmean : ∀ j, ∀ u ∈ A j, 2 * r j ≤ p j * (N u).card)
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hsmall : ∀ j, ∀ u ∈ A j,
      d u * Real.exp (-(p j * (N u).card) / 8) ≤ 1) :
    ∃ U : I → Finset V,
      (∑ j, (W j * ((U j).card : ℝ) +
        ∑ u ∈ (A j).filter (fun u => ((N u ∩ U j).card : ℝ) < r j), d u)) ≤
      (Fintype.card V : ℝ) * (1 + ∑ j, W j * p j) := by
  exact exists_pools_finset_disjoint Finset.univ A N p r W d
    (fun j _ => hp0 j) (fun j _ => hp1 j) (fun j _ => hW j) hd
    (fun j _ => hmean j) (fun _ _ _ _ hij => hdisj hij) (fun j _ => hsmall j)

open scoped Classical in
/-- Finite-index natural-threshold wrapper. The failure predicate is a
comparison in `ℕ`, not merely a casted abstract event. -/
theorem exists_pools_finset_nat {V I : Type*} [Fintype V] [DecidableEq V]
    (J : Finset I) (A : I → Finset V) (N : V → Finset V)
    (p : I → ℝ) (r : I → ℕ) (W : I → ℝ) (d : V → ℝ)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    (hW : ∀ j ∈ J, 0 ≤ W j) (hd : ∀ u, 0 ≤ d u)
    (hmean : ∀ j ∈ J, ∀ u ∈ A j, 2 * (r j : ℝ) ≤ p j * (N u).card) :
    ∃ U : I → Finset V,
      (∑ j ∈ J, (W j * ((U j).card : ℝ) +
        ∑ u ∈ (A j).filter (fun u => (N u ∩ U j).card < r j), d u)) ≤
      (Fintype.card V : ℝ) * (∑ j ∈ J, W j * p j) +
        ∑ j ∈ J, ∑ u ∈ A j, d u * Real.exp (-(p j * (N u).card) / 8) := by
  simpa only [Nat.cast_lt] using
    exists_pools_finset J A N p (fun j => (r j : ℝ)) W d hp0 hp1 hW hd hmean

open scoped Classical in
/-- Natural-threshold version of `exists_pools`. -/
theorem exists_pools_nat {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (A : I → Finset V) (N : V → Finset V)
    (p : I → ℝ) (r : I → ℕ) (W : I → ℝ) (d : V → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hW : ∀ j, 0 ≤ W j) (hd : ∀ u, 0 ≤ d u)
    (hmean : ∀ j, ∀ u ∈ A j, 2 * (r j : ℝ) ≤ p j * (N u).card) :
    ∃ U : I → Finset V,
      (∑ j, (W j * ((U j).card : ℝ) +
        ∑ u ∈ (A j).filter (fun u => (N u ∩ U j).card < r j), d u)) ≤
      (Fintype.card V : ℝ) * (∑ j, W j * p j) +
        ∑ j, ∑ u ∈ A j, d u * Real.exp (-(p j * (N u).card) / 8) := by
  simpa only [Nat.cast_lt] using
    exists_pools A N p (fun j => (r j : ℝ)) W d hp0 hp1 hW hd hmean

open scoped Classical in
/-- Natural-threshold disjoint-bin theorem for a finite set of indices. -/
theorem exists_pools_finset_nat_disjoint {V I : Type*} [Fintype V] [DecidableEq V]
    (J : Finset I) (A : I → Finset V) (N : V → Finset V)
    (p : I → ℝ) (r : I → ℕ) (W : I → ℝ) (d : V → ℝ)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    (hW : ∀ j ∈ J, 0 ≤ W j) (hd : ∀ u, 0 ≤ d u)
    (hmean : ∀ j ∈ J, ∀ u ∈ A j, 2 * (r j : ℝ) ≤ p j * (N u).card)
    (hdisj : (J : Set I).PairwiseDisjoint A)
    (hsmall : ∀ j ∈ J, ∀ u ∈ A j,
      d u * Real.exp (-(p j * (N u).card) / 8) ≤ 1) :
    ∃ U : I → Finset V,
      (∑ j ∈ J, (W j * ((U j).card : ℝ) +
        ∑ u ∈ (A j).filter (fun u => (N u ∩ U j).card < r j), d u)) ≤
      (Fintype.card V : ℝ) * (1 + ∑ j ∈ J, W j * p j) := by
  simpa only [Nat.cast_lt] using
    exists_pools_finset_disjoint J A N p (fun j => (r j : ℝ)) W d
      hp0 hp1 hW hd hmean hdisj hsmall

open scoped Classical in
/-- Natural-threshold finite-type disjoint-bin API. -/
theorem exists_pools_nat_disjoint {V I : Type*}
    [Fintype V] [DecidableEq V] [Fintype I]
    (A : I → Finset V) (N : V → Finset V)
    (p : I → ℝ) (r : I → ℕ) (W : I → ℝ) (d : V → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hW : ∀ j, 0 ≤ W j) (hd : ∀ u, 0 ≤ d u)
    (hmean : ∀ j, ∀ u ∈ A j, 2 * (r j : ℝ) ≤ p j * (N u).card)
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hsmall : ∀ j, ∀ u ∈ A j,
      d u * Real.exp (-(p j * (N u).card) / 8) ≤ 1) :
    ∃ U : I → Finset V,
      (∑ j, (W j * ((U j).card : ℝ) +
        ∑ u ∈ (A j).filter (fun u => (N u ∩ U j).card < r j), d u)) ≤
      (Fintype.card V : ℝ) * (1 + ∑ j, W j * p j) := by
  simpa only [Nat.cast_lt] using
    exists_pools_disjoint A N p (fun j => (r j : ℝ)) W d
      hp0 hp1 hW hd hmean hdisj hsmall

end

end OwnedSpokeSampling
