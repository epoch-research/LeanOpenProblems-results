import Submission.FiniteModel
import Submission.Constructions

/-!
# The perfect-matching boundary of the Erdős matching problem

At `n = r * k`, with `r, k > 0`, every `r`-uniform family containing no
`k` pairwise disjoint edges has at most `(r * k - 1).choose r` edges.
The clique on `r * k - 1` vertices attains this bound.

The upper bound averages the `k` columns of `Fin r × Fin k` over all
permutations of the vertices. Each permuted partition contributes at most
`k - 1` edges of the family. Transitivity on `r`-element subsets gives
`k * F.ncard ≤ (k - 1) * (r * k).choose r`, without counting factorials.

The finite transitive-action averaging lemma is stated for arbitrary
natural-valued weights. This file does not use `Submission.Spec` or assume
any form of the general Erdős matching conjecture.
-/

namespace ErdosMatching

open scoped BigOperators

namespace PerfectBoundary

/-- A bound on every translate of a finite indexed family gives the corresponding
bound on its density in a finite transitive action. -/
theorem transitive_sum_le {G X I : Type*} [Group G] [Fintype G]
    [Fintype X] [Nonempty X] [Fintype I] [MulAction G X]
    [MulAction.IsPretransitive G X] (a : I → X) (w : X → ℕ) {b : ℕ}
    (h : ∀ g : G, ∑ i : I, w (g • a i) ≤ b) :
    Fintype.card I * (∑ x : X, w x) ≤ b * Fintype.card X := by
  classical
  let x₀ : X := Classical.choice inferInstance
  let S : X → ℕ := fun x => ∑ g : G, w (g • x)
  have hS (x : X) : S x = S x₀ := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ x
    rw [← hg]
    dsimp only [S]
    simp_rw [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun g : G => w (g • x₀))
  have htotal : Fintype.card X * S x₀ = Fintype.card G * (∑ x : X, w x) := by
    calc
      Fintype.card X * S x₀ = ∑ x : X, S x := by simp_rw [hS]; simp
      _ = ∑ g : G, ∑ x : X, w (g • x) := Finset.sum_comm
      _ = ∑ _g : G, ∑ x : X, w x := by
        apply Finset.sum_congr rfl
        intro g _
        exact Equiv.sum_comp (MulAction.toPerm g) w
      _ = Fintype.card G * (∑ x : X, w x) := by simp
  have hlimited : Fintype.card I * S x₀ ≤ Fintype.card G * b := by
    calc
      Fintype.card I * S x₀ = ∑ i : I, S (a i) := by simp_rw [hS]; simp
      _ = ∑ g : G, ∑ i : I, w (g • a i) := Finset.sum_comm
      _ ≤ ∑ _g : G, b := Finset.sum_le_sum (fun g _ => h g)
      _ = Fintype.card G * b := by simp
  apply (Nat.mul_le_mul_left_iff (Fintype.card_pos (α := G))).mp
  calc
    Fintype.card G * (Fintype.card I * ∑ x : X, w x) =
        Fintype.card I * (Fintype.card G * ∑ x : X, w x) := by ring
    _ = Fintype.card X * (Fintype.card I * S x₀) := by rw [← htotal]; ring
    _ ≤ Fintype.card X * (Fintype.card G * b) := Nat.mul_le_mul_left _ hlimited
    _ = Fintype.card G * (b * Fintype.card X) := by ring

/-- An embedding of the `i`-th column of an `r` by `k` grid. -/
def columnEmbedding {r k : ℕ} (i : Fin k) : Fin r ↪ Fin (r * k) where
  toFun j := finProdFinEquiv (j, i)
  inj' := by
    intro a b h
    exact congrArg Prod.fst (finProdFinEquiv.injective h)

/-- The `k` grid columns, viewed as `r`-element subsets. -/
def column {r k : ℕ} (i : Fin k) : Set.powersetCard (Fin (r * k)) r :=
  Set.powersetCard.ofFinEmb r _ (columnEmbedding i)

/-- Different grid columns are disjoint. -/
lemma column_disjoint {r k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    Disjoint (column (r := r) i : Set (Fin (r * k))) (column (r := r) j : Set (Fin (r * k))) := by
  rw [column, column, Set.powersetCard.coe_ofFinEmb, Set.powersetCard.coe_ofFinEmb]
  apply Set.disjoint_left.mpr
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  exact hij (congrArg Prod.snd (finProdFinEquiv.injective (ha.trans hb.symm)))

/-- Positive uniformity makes the grid columns distinct. -/
lemma column_injective {r k : ℕ} (hr : 0 < r) :
    Function.Injective (fun i : Fin k => (column (r := r) i : Set (Fin (r * k)))) := by
  intro i j hij
  change (column (r := r) i : Set (Fin (r * k))) = (column (r := r) j : Set (Fin (r * k))) at hij
  by_contra hne
  have hd := column_disjoint (r := r) hne
  rw [hij] at hd
  have hempty : (column (r := r) j : Set (Fin (r * k))) = ∅ := disjoint_self.mp hd
  have hc := Set.powersetCard.ncard_eq (column (r := r) j)
  rw [hempty, Set.ncard_empty] at hc
  omega

/-- The action on a column is its image under the vertex permutation. -/
lemma smul_column_coe {r k : ℕ} (g : Equiv.Perm (Fin (r * k))) (i : Fin k) :
    ((g • column (r := r) i : Set.powersetCard (Fin (r * k)) r) : Set (Fin (r * k))) =
      g '' (column (r := r) i : Set (Fin (r * k))) := by
  change (((g • column (r := r) i : Set.powersetCard (Fin (r * k)) r) :
    Finset (Fin (r * k))) : Set (Fin (r * k))) = _
  rw [Set.powersetCard.coe_smul, Finset.smul_finset_def, Finset.coe_image]
  rfl

/-- The columns of a permuted grid cannot all belong to a matching-free family. -/
lemma permuted_columns_not_all {r k : ℕ} {F : Set (Set (Fin (r * k)))}
    (hr : 0 < r) (hM : MatchingFree F k) (g : Equiv.Perm (Fin (r * k))) :
    ¬ ∀ i : Fin k,
      ((g • column (r := r) i : Set.powersetCard (Fin (r * k)) r) : Set (Fin (r * k))) ∈ F := by
  intro h
  let f : Fin k → Set (Fin (r * k)) := fun i =>
    ((g • column (r := r) i : Set.powersetCard (Fin (r * k)) r) : Set (Fin (r * k)))
  have hf (i : Fin k) : f i = g '' (column (r := r) i : Set (Fin (r * k))) := smul_column_coe g i
  have hinj : Function.Injective f := by
    intro i j hij
    apply column_injective hr
    rw [hf, hf] at hij
    exact Set.image_injective.mpr g.injective hij
  apply hM
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rintro e ⟨i, rfl⟩
    exact h i
  · rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  · apply Set.pairwiseDisjoint_range_iff.mpr
    intro i j hij
    rw [hf, hf, Set.disjoint_image_iff g.injective]
    exact column_disjoint (fun heq => hij (congrArg f heq))

/-- Summing the indicator of a uniform family over all combinations counts its edges. -/
lemma sum_uniform_indicator {n r : ℕ} {F : Set (Set (Fin n))}
    [DecidablePred (· ∈ F)] (hU : Uniform F r) :
    (∑ s : Set.powersetCard (Fin n) r, if (s : Set (Fin n)) ∈ F then 1 else 0) = F.ncard := by
  classical
  let A : Finset (Set.powersetCard (Fin n) r) :=
    Finset.univ.filter (fun s => (s : Set (Fin n)) ∈ F)
  let f : Set.powersetCard (Fin n) r → Set (Fin n) := fun s => (s : Set (Fin n))
  have hinj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    exact Finset.coe_injective h
  have himage : f '' (A : Set (Set.powersetCard (Fin n) r)) = F := by
    ext e
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (Finset.mem_filter.mp hs).2
    · intro he
      let s : Set.powersetCard (Fin n) r := ⟨e.toFinset, by
        rw [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card']
        exact hU e he⟩
      have hs : f s = e := by
        change ((e.toFinset : Finset (Fin n)) : Set (Fin n)) = e
        exact Set.coe_toFinset e
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩, hs⟩
      change f s ∈ F
      rwa [hs]
  calc
    _ = A.card := (Finset.card_filter _ _).symm
    _ = (A : Set (Set.powersetCard (Fin n) r)).ncard := (Set.ncard_coe_finset A).symm
    _ = (f '' (A : Set (Set.powersetCard (Fin n) r))).ncard :=
      (Set.ncard_image_of_injective _ hinj).symm
    _ = F.ncard := congrArg Set.ncard himage

/-- The binomial identity converting the averaged inequality into the sharp bound. -/
lemma choose_boundary_identity {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    k * (r * k - 1).choose r = (k - 1) * (r * k).choose r := by
  have hn : 0 < r * k := Nat.mul_pos hr hk
  have hid := Nat.choose_mul_succ_eq (r * k - 1) r
  rw [Nat.sub_add_cancel (show 1 ≤ r * k from hn)] at hid
  have hsub : r * k - r = r * (k - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hsub] at hid
  apply Nat.mul_left_cancel hr
  calc
    r * (k * (r * k - 1).choose r) = (r * k - 1).choose r * (r * k) := by ring
    _ = (r * k).choose r * (r * (k - 1)) := hid
    _ = r * ((k - 1) * (r * k).choose r) := by ring

end PerfectBoundary

/-- Averaging the partitions of `r * k` vertices into `k` disjoint `r`-sets:
at most `k - 1` blocks of any partition can belong to a matching-free family. -/
theorem Uniform.mul_ncard_le_of_matchingFree_mul {r k : ℕ}
    {F : Set (Set (Fin (r * k)))} (hU : Uniform F r) (hM : MatchingFree F k)
    (hr : 0 < r) (hk : 0 < k) :
    k * F.ncard ≤ (k - 1) * (r * k).choose r := by
  classical
  let : MulAction.IsPretransitive (Equiv.Perm (Fin (r * k)))
      (Set.powersetCard (Fin (r * k)) r) := Set.powersetCard.isPretransitive
  let : Nonempty (Set.powersetCard (Fin (r * k)) r) :=
    ⟨PerfectBoundary.column (r := r) ⟨0, hk⟩⟩
  let w : Set.powersetCard (Fin (r * k)) r → ℕ :=
    fun s => if (s : Set (Fin (r * k))) ∈ F then 1 else 0
  have hrow (g : Equiv.Perm (Fin (r * k))) :
      (∑ i : Fin k, w (g • PerfectBoundary.column (r := r) i)) ≤ k - 1 := by
    obtain ⟨i, hi⟩ := not_forall.mp (PerfectBoundary.permuted_columns_not_all hr hM g)
    have hlt : (∑ j : Fin k, w (g • PerfectBoundary.column (r := r) j)) <
        ∑ _j : Fin k, (1 : ℕ) := by
      apply Finset.sum_lt_sum
      · intro j _
        dsimp only [w]
        split_ifs <;> omega
      · exact ⟨i, Finset.mem_univ i, by simp [w, hi]⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hlt
    omega
  have havg := PerfectBoundary.transitive_sum_le
    (PerfectBoundary.column (r := r) (k := k)) w hrow
  have hsum : (∑ s : Set.powersetCard (Fin (r * k)) r, w s) = F.ncard :=
    PerfectBoundary.sum_uniform_indicator hU
  have hcard : Fintype.card (Set.powersetCard (Fin (r * k)) r) = (r * k).choose r := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
  simpa only [Fintype.card_fin, hsum, hcard] using havg

/-- The sharp upper bound at the perfect-matching boundary, for every positive
uniformity and positive forbidden matching size. -/
theorem Uniform.ncard_le_of_matchingFree_mul {r k : ℕ}
    {F : Set (Set (Fin (r * k)))} (hU : Uniform F r) (hM : MatchingFree F k)
    (hr : 0 < r) (hk : 0 < k) :
    F.ncard ≤ (r * k - 1).choose r := by
  apply (Nat.mul_le_mul_left_iff hk).mp
  rw [PerfectBoundary.choose_boundary_identity hr hk]
  exact hU.mul_ncard_le_of_matchingFree_mul hM hr hk

/-- The same upper bound with the vertex-count equation supplied explicitly. -/
theorem Uniform.ncard_le_of_matchingFree_eq_mul {n r k : ℕ}
    {F : Set (Set (Fin n))} (hU : Uniform F r) (hM : MatchingFree F k)
    (hr : 0 < r) (hk : 0 < k) (hn : n = r * k) :
    F.ncard ≤ (r * k - 1).choose r := by
  subst n
  exact hU.ncard_le_of_matchingFree_mul hM hr hk

/-- A clique on `r * k - 1` vertices is extremal when the ambient vertex count
is `r * k`. Only positivity is required, so this includes `r = 1, 2`
and `k = 1`. -/
theorem maximum_mul {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    maximum (r * k) r k = (r * k - 1).choose r := by
  apply le_antisymm
  · exact maximum_le fun _ hU hM => hU.ncard_le_of_matchingFree_mul hM hr hk
  · exact le_maximum ⟨Constructions.cliqueFamily (r * k) r k,
      Constructions.cliqueFamily_uniform (r * k) r k,
      Constructions.cliqueFamily_matchingFree hr hk (Nat.sub_le _ _),
      Constructions.cliqueFamily_ncard (Nat.sub_le _ _)⟩

end ErdosMatching
