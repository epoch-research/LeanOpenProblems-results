import Submission.FiniteBounds

/-!
# The perfect-matching boundary

At `n = r * k`, a matching-free `r`-uniform family has at most
`(r * k - 1).choose r` edges. We double count translates under a transitive finite
permutation action, using the partition of `Fin (r * k)` into `k` disjoint `r`-sets.
The clique lower bound then gives the extremal value and the formula from `Spec`.
This file does not import `Spec` or use the general matching conjecture.
-/

namespace Erdos1020

open scoped Pointwise

/-- Double counting translates of a finite subset in a transitive finite action. -/
theorem transitive_card_mul_le {G X : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [Nonempty X] [MulAction G X] [MulAction.IsPretransitive G X]
    (A B : Finset X) (m : ℕ)
    (h : ∀ g : G, (A.filter (fun x ↦ g • x ∈ B)).card ≤ m) :
    A.card * B.card ≤ m * Fintype.card X := by
  classical
  let x₀ : X := Classical.arbitrary X
  let d := (Finset.univ.filter (fun g : G ↦ g • x₀ ∈ B)).card
  have hd (x : X) : (Finset.univ.filter (fun g : G ↦ g • x ∈ B)).card = d := by
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G x₀ x
    apply Finset.card_equiv (Equiv.mulRight t)
    intro g
    simp [mul_smul, ht]
  have hb (g : G) : (Finset.univ.filter (fun x : X ↦ g • x ∈ B)).card = B.card := by
    apply Finset.card_equiv (MulAction.toPerm g)
    simp
  have heq : Fintype.card X * d = Fintype.card G * B.card := by
    exact Finset.card_mul_eq_card_mul (fun x (g : G) ↦ g • x ∈ B)
      (s := Finset.univ) (t := Finset.univ) (fun x _ ↦ hd x) (fun g _ ↦ hb g)
  have hle : A.card * d ≤ Fintype.card G * m := by
    exact Finset.card_mul_le_card_mul (fun x (g : G) ↦ g • x ∈ B)
      (s := A) (t := Finset.univ) (fun x _ ↦ (hd x).ge) (fun g _ ↦ h g)
  have hmul : Fintype.card G * (A.card * B.card) ≤
      Fintype.card G * (m * Fintype.card X) := by
    calc
      _ = (A.card * d) * Fintype.card X := by
        calc
          _ = A.card * (Fintype.card G * B.card) := by ring
          _ = A.card * (Fintype.card X * d) := by rw [heq]
          _ = _ := by ring
      _ ≤ (Fintype.card G * m) * Fintype.card X := Nat.mul_le_mul_right _ hle
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hmul Fintype.card_pos

/-- The `i`th block of a product partition embedded in `Fin n`. -/
private def partitionBlock {n r q : ℕ} (h : r * q ≤ n) (i : Fin q) :
    Set.powersetCard (Fin n) r :=
  Set.powersetCard.ofFinEmb r _
    ⟨fun j ↦ Fin.castLEEmb h (finProdFinEquiv (j, i)),
      fun _ _ he ↦ congrArg Prod.fst
        (finProdFinEquiv.injective ((Fin.castLEEmb h).injective he))⟩

private theorem partitionBlock_disjoint {n r q : ℕ} (h : r * q ≤ n)
    {i j : Fin q} (hij : i ≠ j) :
    Disjoint (partitionBlock h i : Set (Fin n)) (partitionBlock h j : Set _) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  simp only [partitionBlock, Set.powersetCard.coe_ofFinEmb, Set.mem_range] at hx hy
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact hij (congrArg Prod.snd
    (finProdFinEquiv.injective ((Fin.castLEEmb h).injective (ha.trans hb.symm))))

private theorem partitionBlock_injective {n r q : ℕ} (hr : 0 < r)
    (hn : r * q ≤ n) : Function.Injective (partitionBlock hn) := by
  intro i j h
  by_contra hij
  have hd := partitionBlock_disjoint hn hij
  rw [h] at hd
  have hc := Set.powersetCard.ncard_eq (partitionBlock hn j)
  have he : (partitionBlock hn j : Set (Fin n)) = ∅ := disjoint_self.mp hd
  rw [he, Set.ncard_empty] at hc
  omega

/-- Averaging `q` disjoint blocks bounds any matching-free uniform family. -/
theorem uniformFamily_ncard_mul_le_partition {n r k q : ℕ} (hr : 0 < r)
    (hq : 0 < q) (hn : r * q ≤ n)
    {E : Set (Set (Fin n))} (hu : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard * q ≤ (k - 1) * n.choose r := by
  classical
  let X := Set.powersetCard (Fin n) r
  let G := Equiv.Perm (Fin n)
  let : Fintype X := Fintype.ofFinite X
  let : Nonempty X := ⟨partitionBlock hn ⟨0, hq⟩⟩
  let : MulAction.IsPretransitive G X := Set.powersetCard.isPretransitive
  let A : Finset X := Finset.univ.filter (fun x ↦ (x : Set (Fin n)) ∈ E)
  let B : Finset X := Finset.univ.image (partitionBlock hn)
  have hAimage : (fun x : X ↦ (x : Set (Fin n))) '' (A : Set X) = E := by
    ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · intro he
      let x : X := ⟨e.toFinset, by
        change e.toFinset.card = r
        rw [← Set.ncard_eq_toFinset_card']
        exact hu e he⟩
      have hxe : (x : Set (Fin n)) = e := Set.coe_toFinset e
      refine ⟨x, ?_, hxe⟩
      simpa only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hxe] using he
  have hAcard : A.card = E.ncard := by
    rw [← hAimage, Set.ncard_image_of_injective _ SetLike.coe_injective,
      Set.ncard_coe_finset]
  have hBcard : B.card = q := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ (partitionBlock_injective hr hn)]
    exact Fintype.card_fin q
  have hXcard : Fintype.card X = n.choose r := by
    rw [← Nat.card_eq_fintype_card]
    simpa [X] using Set.powersetCard.card (Fin n) r
  have havg := transitive_card_mul_le (G := G) A B (k - 1) (fun g ↦ ?_)
  · simpa [hAcard, hBcard, hXcard] using havg
  let C := A.filter (fun x ↦ g • x ∈ B)
  let M : Set (Set (Fin n)) := (fun x : X ↦ (x : Set (Fin n))) '' (C : Set X)
  have hMC : M.ncard = C.card := by
    dsimp only [M]
    rw [Set.ncard_image_of_injective _ SetLike.coe_injective, Set.ncard_coe_finset]
  have hME : M ⊆ E := by
    rintro e ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hdM : M.PairwiseDisjoint id := by
    rintro e ⟨x, hx, rfl⟩ f ⟨y, hy, rfl⟩ hxy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).2
    have hij : i ≠ j := by
      intro hij
      apply hxy
      apply congrArg (fun z : X ↦ (z : Set (Fin n)))
      apply (MulAction.toPerm g).injective
      change g • x = g • y
      rw [← hi, ← hj, hij]
    apply Set.disjoint_left.mpr
    intro a hax hay
    have hax' : g • a ∈ (g • x : X) := by
      change g • a ∈ ((g • x : X) : Finset (Fin n))
      rw [Set.powersetCard.coe_smul]
      exact Finset.smul_mem_smul_finset hax
    have hay' : g • a ∈ (g • y : X) := by
      change g • a ∈ ((g • y : X) : Finset (Fin n))
      rw [Set.powersetCard.coe_smul]
      exact Finset.smul_mem_smul_finset hay
    rw [← hi] at hax'
    rw [← hj] at hay'
    exact Set.disjoint_left.mp (partitionBlock_disjoint hn hij) hax' hay'
  have hlt : M.ncard < k := by
    by_contra hlt
    obtain ⟨N, hNM, hNk⟩ := Set.exists_subset_card_eq (Nat.le_of_not_gt hlt)
    exact hM ⟨N, hNM.trans hME, hNk, hdM.subset hNM⟩
  change C.card ≤ k - 1
  rw [← hMC]
  omega

/-- The partition-averaging bound applies to the attained extremal maximum. -/
theorem maxCards_mul_le_partition {n r k q : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hq : 0 < q) (hn : r * q ≤ n) :
    maxCards n r k * q ≤ (k - 1) * n.choose r := by
  obtain ⟨H, _, hu, hM, hcard⟩ := exists_maximizer n r hk
  rw [← hcard]
  exact uniformFamily_ncard_mul_le_partition hr hq hn hu hM

/-- Choosing as many disjoint blocks as fit gives the strongest partition bound. -/
theorem maxCards_mul_div_le {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    maxCards n r k * (n / r) ≤ (k - 1) * n.choose r := by
  by_cases hq : 0 < n / r
  · exact maxCards_mul_le_partition hr hk hq (Nat.mul_div_le n r)
  · have hz : n / r = 0 := Nat.eq_zero_of_not_pos hq
    simp only [hz, Nat.mul_zero, Nat.zero_le]

/-- Averaging the perfect product partition gives the boundary density bound. -/
theorem uniformFamily_ncard_mul_le_perfect {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {E : Set (Set (Fin (r * k)))} (hu : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard * k ≤ (k - 1) * (r * k).choose r :=
  uniformFamily_ncard_mul_le_partition hr hk le_rfl hu hM

/-- The binomial identity that turns the averaged bound into the clique bound. -/
theorem perfectBoundary_choose_mul {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    (r * k - 1).choose r * k = (k - 1) * (r * k).choose r := by
  have hpos := Nat.mul_pos hr hk
  have hn : r * k - 1 + 1 = r * k := by omega
  have hsub : r * k - r = r * (k - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h := Nat.choose_mul_succ_eq (r * k - 1) r
  rw [hn, hsub] at h
  apply Nat.eq_of_mul_eq_mul_left hr
  nlinarith only [h]

/-- Sharp upper bound at the perfect-matching boundary `n = r * k`. -/
theorem uniformFamily_ncard_le_perfect {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {E : Set (Set (Fin (r * k)))} (hu : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ (r * k - 1).choose r := by
  have h := uniformFamily_ncard_mul_le_perfect hr hk hu hM
  rw [← perfectBoundary_choose_mul hr hk] at h
  exact Nat.le_of_mul_le_mul_right h hk

/-- The clique construction is optimal at the perfect-matching boundary. -/
theorem maxCards_perfect_eq_choose {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    maxCards (r * k) r k = (r * k - 1).choose r := by
  apply le_antisymm
  · exact maxCards_le_iff_family.mpr (fun _ hu hM ↦ uniformFamily_ncard_le_perfect hr hk hu hM)
  · exact clique_lowerBound hr hk (Nat.sub_le _ _)

/-- The formula in `Spec` holds at `n = r * k`, for every `r ≥ 3` and `k > 0`. -/
theorem maxCards_perfect_eq_formula {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) :
    maxCards (r * k) r k = max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) := by
  apply le_antisymm
  · rw [maxCards_perfect_eq_choose (by omega) hk]
    exact le_max_left _ _
  · exact maxCards_lowerBound hr hk (Nat.sub_le _ _)

end Erdos1020
