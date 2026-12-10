import Submission.MatchingBasics

/-!
# The elementary perfect-boundary matching bound

For positive `r` and `k`, an `r`-uniform family on exactly `r * k` vertices
without a matching of size `k` has at most `(r * k - 1).choose r` edges.

The proof averages a fixed partition into `k` blocks of size `r` over vertex
permutations. Every translated partition has at most `k - 1` edges in the
family, while transitivity makes the average incidence count uniform over
all `r`-element subsets. The averaging lemma below is stated for an arbitrary
finite transitive group action and uses only finite sums, not division.

This proves only the full-boundary case `n = r * k`; it does not assert the
Erdős matching conjecture for larger ambient vertex sets.
-/

namespace EMCBasics

private theorem sum_indicator_eq_ncard {X : Type*} [Fintype X]
    (A : Set X) [DecidablePred (· ∈ A)] :
    (∑ x : X, if x ∈ A then 1 else 0) = A.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
  congr 1
  exact (Set.toFinset_ofPred (fun x ↦ x ∈ A)).symm

/-- Average an indexed family over a finite transitive group action.

If every translate of `b` has at most `c` indices landing in `A`, then
`|A| * |I| ≤ |X| * c`. The map `b` need not be injective: indices are counted
with multiplicity. Empty types are allowed as well. -/
theorem transitive_action_ncard_mul_le
    (G : Type*) {X I : Type*} [Group G] [Fintype G] [Fintype X] [Fintype I]
    [MulAction G X] [MulAction.IsPretransitive G X]
    (A : Set X) (b : I → X) (c : ℕ)
    (hbound : ∀ g : G, {i : I | g • b i ∈ A}.ncard ≤ c) :
    A.ncard * Fintype.card I ≤ Fintype.card X * c := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp [Set.eq_empty_of_isEmpty A]
  | inr h =>
    let w : X → ℕ := fun x ↦ ∑ g : G, if g • x ∈ A then 1 else 0
    -- Translating the starting point just permutes the group elements.
    have hw (x y : X) : w x = w y := by
      obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x y
      simpa only [w, Equiv.coe_mulRight, mul_smul] using
        (Equiv.sum_comp (Equiv.mulRight a)
          (fun g : G ↦ if g • x ∈ A then (1 : ℕ) else 0)).symm
    let x₀ : X := Classical.arbitrary X
    -- Count incidences over all starting points and all group elements.
    have htotal : Fintype.card X * w x₀ = Fintype.card G * A.ncard := by
      calc
        _ = ∑ x : X, w x := by simp_rw [hw _ x₀]; simp
        _ = ∑ g : G, ∑ x : X, if g • x ∈ A then 1 else 0 :=
          Finset.sum_comm
        _ = ∑ _g : G, ∑ x : X, if x ∈ A then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro g _
          exact Equiv.sum_comp (MulAction.toPerm g)
            (fun x : X ↦ if x ∈ A then 1 else 0)
        _ = _ := by rw [sum_indicator_eq_ncard]; simp
    -- Count the same kind of incidences for the given indexed family.
    have hcount : Fintype.card I * w x₀ ≤ Fintype.card G * c := by
      calc
        _ = ∑ i : I, w (b i) := by simp_rw [hw _ x₀]; simp
        _ = ∑ g : G, {i : I | g • b i ∈ A}.ncard := by
          simp only [w]
          rw [Finset.sum_comm]
          congr 1
          funext g
          exact sum_indicator_eq_ncard _
        _ ≤ ∑ _g : G, c := Finset.sum_le_sum (fun g _ ↦ hbound g)
        _ = _ := by simp
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card G) _ Fintype.card_pos
    calc
      Fintype.card G * (A.ncard * Fintype.card I) =
          Fintype.card I * (Fintype.card X * w x₀) := by rw [htotal]; ac_rfl
      _ = Fintype.card X * (Fintype.card I * w x₀) := by ac_rfl
      _ ≤ Fintype.card X * (Fintype.card G * c) := Nat.mul_le_mul_left _ hcount
      _ = Fintype.card G * (Fintype.card X * c) := by ac_rfl

open scoped Pointwise

/-- The `i`th column of `Fin r × Fin k`, transported to `Fin (r * k)`. -/
private def boundaryBlockEmb (r k : ℕ) (i : Fin k) : Fin r ↪ Fin (r * k) where
  toFun a := finProdFinEquiv (a, i)
  inj' _ _ h := (Prod.mk.inj (finProdFinEquiv.injective h)).1

private def boundaryBlock (r k : ℕ) (i : Fin k) : Set.powersetCard (Fin (r * k)) r :=
  Set.powersetCard.ofFinEmb r _ (boundaryBlockEmb r k i)

private theorem boundaryBlock_coe (r k : ℕ) (i : Fin k) :
    (boundaryBlock r k i : Set (Fin (r * k))) =
      Set.range (fun a : Fin r ↦ finProdFinEquiv (a, i)) :=
  Set.powersetCard.coe_ofFinEmb r _ _

private theorem boundaryBlock_disjoint (r k : ℕ) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (boundaryBlock r k i : Set (Fin (r * k))) (boundaryBlock r k j) := by
  rw [boundaryBlock_coe, boundaryBlock_coe]
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, rfl⟩ ⟨b, heq⟩
  exact hij ((Prod.mk.inj (finProdFinEquiv.injective heq)).2.symm)

private theorem boundaryBlock_injective {r k : ℕ} (hr : 0 < r) :
    Function.Injective (fun i : Fin k ↦ (boundaryBlock r k i : Set (Fin (r * k)))) := by
  intro i j h
  change (boundaryBlock r k i : Set (Fin (r * k))) = boundaryBlock r k j at h
  have hmem : finProdFinEquiv (⟨0, hr⟩, i) ∈
      (boundaryBlock r k i : Set (Fin (r * k))) := by
    rw [boundaryBlock_coe]
    exact ⟨⟨0, hr⟩, rfl⟩
  rw [h, boundaryBlock_coe] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact (Prod.mk.inj (finProdFinEquiv.injective ha)).2.symm

private theorem coe_perm_smul {V : Type*} [DecidableEq V] {r : ℕ}
    (g : Equiv.Perm V) (e : Set.powersetCard V r) :
    ((g • e : Set.powersetCard V r) : Set V) = g '' (e : Set V) := by
  change ((↑(g • e) : Finset V) : Set V) = _
  rw [Set.powersetCard.coe_smul, Finset.coe_smul_finset]
  rfl

/-- If all translated blocks were in `H`, their range would be an exact
`k`-element pairwise disjoint subfamily. This argument also covers `k = 1`. -/
private theorem translated_blocks_bound {r k : ℕ} (hr : 0 < r)
    (H : Set (Set (Fin (r * k))))
    (hno : ¬ ∃ M ⊆ H, M.ncard = k ∧ M.PairwiseDisjoint id)
    (g : Equiv.Perm (Fin (r * k))) :
    {i : Fin k | ((g • boundaryBlock r k i : Set.powersetCard (Fin (r * k)) r) :
      Set (Fin (r * k))) ∈ H}.ncard ≤ k - 1 := by
  classical
  let f : Fin k → Set (Fin (r * k)) := fun i ↦ ↑(g • boundaryBlock r k i)
  have hf : Function.Injective f := by
    intro i j hij
    apply boundaryBlock_injective hr
    apply Set.image_injective.mpr g.injective
    simpa only [f, coe_perm_smul] using hij
  have hdisj : (Set.range f).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hne : i ≠ j := fun h ↦ hij (congrArg f h)
    change Disjoint (f i) (f j)
    simp only [f, coe_perm_smul]
    exact Set.disjoint_image_of_injective g.injective (boundaryBlock_disjoint r k hne)
  have hproper : {i : Fin k | f i ∈ H} ≠ Set.univ := by
    intro hall
    apply hno
    refine ⟨Set.range f, ?_, ?_, hdisj⟩
    · rintro _ ⟨i, rfl⟩
      have hi : i ∈ {i : Fin k | f i ∈ H} := by rw [hall]; trivial
      exact hi
    · simpa using Set.ncard_range_of_injective hf
  have hlt := Set.ncard_lt_card hproper
  simp only [Nat.card_fin] at hlt
  exact Nat.le_sub_one_of_lt hlt

/-- The division-free averaging bound at `n = r * k`.
Uniformity is required only for identifying `H` with a subset of the uniform
layer; the translated-block obstruction supplies the factor `k - 1`. -/
theorem perfect_boundary_mul_ncard_le {r k : ℕ} (hr : 0 < r)
    (H : Set (Set (Fin (r * k))))
    (huniform : ∀ e ∈ H, e.ncard = r)
    (hno : ¬ ∃ M ⊆ H, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.ncard * k ≤ (r * k).choose r * (k - 1) := by
  classical
  let A : Set (Set.powersetCard (Fin (r * k)) r) :=
    {e | (e : Set (Fin (r * k))) ∈ H}
  have hA : A.ncard = H.ncard := by
    apply Set.ncard_preimage_of_injective_subset_range
      (f := fun e : Set.powersetCard (Fin (r * k)) r ↦ (e : Set (Fin (r * k))))
      SetLike.coe_injective
    intro e he
    refine ⟨⟨e.toFinset, ?_⟩, ?_⟩
    · simpa only [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card']
        using huniform e he
    · exact Set.coe_toFinset e
  have hcard : Fintype.card (Set.powersetCard (Fin (r * k)) r) = (r * k).choose r := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
  let : MulAction.IsPretransitive (Equiv.Perm (Fin (r * k)))
      (Set.powersetCard (Fin (r * k)) r) := Set.powersetCard.isPretransitive
  have havg := transitive_action_ncard_mul_le (Equiv.Perm (Fin (r * k)))
    A (boundaryBlock r k) (k - 1) (translated_blocks_bound hr H hno)
  simpa only [hA, Fintype.card_fin, hcard] using havg

/-- The binomial identity converting the averaged boundary bound into the
number of `r`-sets on `r * k - 1` vertices. It remains valid when `k = 1`. -/
theorem perfect_boundary_choose_identity {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    (r * k - 1).choose r * k = (r * k).choose r * (k - 1) := by
  have hpos : 0 < r * k := Nat.mul_pos hr hk
  have h := Nat.choose_mul_succ_eq (r * k - 1) r
  rw [Nat.sub_add_cancel hpos] at h
  have hsub : r * k - r = r * (k - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hsub] at h
  apply Nat.eq_of_mul_eq_mul_left hr
  calc
    r * ((r * k - 1).choose r * k) = (r * k - 1).choose r * (r * k) := by ac_rfl
    _ = (r * k).choose r * (r * (k - 1)) := h
    _ = r * ((r * k).choose r * (k - 1)) := by ac_rfl

/-- **The elementary full-boundary case.** An `r`-uniform family on `r * k`
vertices with no `k`-element pairwise disjoint subfamily has at most
`(r * k - 1).choose r` edges, for positive `r` and `k`.

No assertion about the Erdős matching conjecture away from this boundary
is used or made. -/
theorem perfect_boundary_ncard_le {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (H : Set (Set (Fin (r * k))))
    (huniform : ∀ e ∈ H, e.ncard = r)
    (hno : ¬ ∃ M ⊆ H, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.ncard ≤ (r * k - 1).choose r := by
  have h := perfect_boundary_mul_ncard_le hr H huniform hno
  rw [← perfect_boundary_choose_identity hr hk] at h
  exact Nat.le_of_mul_le_mul_right h hk

end EMCBasics
