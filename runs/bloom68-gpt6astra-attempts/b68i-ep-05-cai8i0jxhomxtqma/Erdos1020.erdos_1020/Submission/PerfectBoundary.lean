import Submission.Infrastructure
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The perfect-matching boundary of the Erdős matching formula

On `r*k` vertices, averaging the `k` disjoint coordinate blocks over all vertex
permutations bounds a family without a `k`-matching by `choose (r*k-1) r`.
The clique construction attains this bound. This is only the case `n = r*k`,
not the general Erdős matching conjecture. This file does not import the specification.
-/

namespace EMCInfrastructure

open Set

/-- A transitive-action averaging bound, allowing an indexed list of test points.
If at most `c` of the translated test points lie in `A`, then the density of `A`
is at most `c / card ι`. The statement uses natural-number products, not division. -/
theorem transitive_average_bound {G X ι : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [Fintype ι] [MulAction G X] [MulAction.IsPretransitive G X]
    (A : Finset X) (b : ι → X) (c : ℕ)
    (h : ∀ g : G, (Finset.univ.filter (fun i => g • b i ∈ A)).card ≤ c) :
    A.card * Fintype.card ι ≤ c * Fintype.card X := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  let q := (Finset.univ.filter (fun g : G => g • x₀ ∈ A)).card
  have hq (x : X) : (Finset.univ.filter (fun g : G => g • x ∈ A)).card = q := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ x
    apply Finset.card_equiv (Equiv.mulRight g)
    intro t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (t • x ∈ A) ↔ (t * g) • x₀ ∈ A
    rw [mul_smul, hg]
  have htotal : Fintype.card X * q = Fintype.card G * A.card := by
    simpa only [Finset.card_univ] using
      (Finset.card_mul_eq_card_mul (fun (x : X) (g : G) => g • x ∈ A)
        (s := Finset.univ) (t := Finset.univ)
        (fun x _ => hq x) (fun g _ => by
          apply Finset.card_equiv (MulAction.toPerm g)
          intro x
          simp [Finset.bipartiteBelow]))
  have htest : Fintype.card ι * q ≤ Fintype.card G * c := by
    simpa only [Finset.card_univ] using
      (Finset.card_mul_le_card_mul (fun (i : ι) (g : G) => g • b i ∈ A)
        (s := Finset.univ) (t := Finset.univ)
        (fun i _ => (hq (b i)).ge) (fun g _ => h g))
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card G) _ Fintype.card_pos
  calc
    Fintype.card G * (A.card * Fintype.card ι) =
        (Fintype.card X * q) * Fintype.card ι := by rw [htotal]; ac_rfl
    _ = (Fintype.card ι * q) * Fintype.card X := by ac_rfl
    _ ≤ (Fintype.card G * c) * Fintype.card X := Nat.mul_le_mul_right _ htest
    _ = Fintype.card G * (c * Fintype.card X) := by ac_rfl

/-- Averaging a prescribed disjoint family of `k` nonempty `r`-sets over all
permutations. No assumption that the blocks cover the ambient type is needed. -/
theorem family_mul_le_of_disjoint_blocks {α : Type*} [Fintype α] [DecidableEq α]
    {r k : ℕ} (hr : 0 < r) (b : Fin k → Set.powersetCard α r)
    (hd : Pairwise (fun i j => Disjoint (b i : Set α) (b j : Set α)))
    {E : Set (Set α)} (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard * k ≤ (k - 1) * (Fintype.card α).choose r := by
  classical
  let : MulAction.IsPretransitive (Equiv.Perm α) (Set.powersetCard α r) :=
    Set.powersetCard.isPretransitive
  let A : Finset (Set.powersetCard α r) :=
    Finset.univ.filter (fun s => (s : Set α) ∈ E)
  have hA : A.card = E.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    apply Finset.card_bij (fun (s : Set.powersetCard α r) _ => (s : Set α))
    · intro s hs
      simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
        using hs
    · intro s _ t _ hst
      exact SetLike.coe_injective hst
    · intro e he
      have heE : e ∈ E := Set.mem_toFinset.mp he
      let s : Set.powersetCard α r :=
        ⟨e.toFinset, by
          simpa only [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card'] using hu e heE⟩
      have hs : (s : Set α) = e := by
        change (e.toFinset : Set α) = e
        exact Set.coe_toFinset e
      exact ⟨s, by simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, hs] using heE, hs⟩
  have hb : Function.Injective (fun i => (b i : Set α)) := by
    intro i j hij
    by_contra hne
    have hdis : Disjoint (b i : Set α) (b j : Set α) := hd hne
    change (b i : Set α) = (b j : Set α) at hij
    rw [hij] at hdis
    exact (Set.powersetCard.coe_nonempty_iff.mpr hr).ne_empty
      (disjoint_self.mp hdis)
  have hcoe (g : Equiv.Perm α) (s : Set.powersetCard α r) :
      ((g • s : Set.powersetCard α r) : Set α) = (g '' (s : Set α) : Set α) := by
    change (((g • s : Set.powersetCard α r) : Finset α) : Set α) = _
    simp only [Set.powersetCard.coe_smul, Finset.smul_finset_def,
      Equiv.Perm.smul_def, Finset.coe_image, Set.powersetCard.coe_coe]
  have hbound (g : Equiv.Perm α) :
      (Finset.univ.filter (fun i => g • b i ∈ A)).card ≤ k - 1 := by
    have hnot : ¬ ∀ i, g • b i ∈ A := by
      intro hall
      let f : Fin k → Set α := fun i => g '' (b i : Set α)
      have hf : Function.Injective f :=
        (Set.image_injective.mpr g.injective).comp hb
      apply hno ⟨Set.range f, ?_, ?_, ?_⟩
      · rintro e ⟨i, rfl⟩
        have hi := (Finset.mem_filter.mp (hall i)).2
        simpa only [hcoe, f] using hi
      · simpa using Set.ncard_range_of_injective hf
      · rintro e ⟨i, rfl⟩ e' ⟨j, rfl⟩ hne
        apply (Set.disjoint_image_iff g.injective).mpr
        exact hd (fun hij => hne (congrArg f hij))
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    have hlt : (Finset.univ.filter (fun i => g • b i ∈ A)).card <
        (Finset.univ : Finset (Fin k)).card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  have havg := transitive_average_bound (G := Equiv.Perm α) A b (k - 1) hbound
  rw [hA, Fintype.card_fin] at havg
  simpa only [← Nat.card_eq_fintype_card, Set.powersetCard.card] using havg

/-- On `r*k` vertices a uniform family with no `k`-matching has at most
`choose (r*k-1) r` edges. This includes `r = 1` and `k = 1`. -/
theorem family_ncard_le_perfect_boundary {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {E : Set (Set (Fin (r * k)))} (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ (r * k - 1).choose r := by
  classical
  let b : Fin k → Set.powersetCard (Fin (r * k)) r := fun i =>
    Set.powersetCard.ofFinEmb r _
      ⟨fun j => finProdFinEquiv (j, i),
        fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  have hd : Pairwise (fun i j => Disjoint (b i : Set (Fin (r * k))) (b j : Set _)) := by
    intro i j hij
    simp only [b, Set.powersetCard.coe_ofFinEmb]
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha⟩ ⟨a', ha'⟩
    exact hij (congrArg Prod.snd (finProdFinEquiv.injective (ha.trans ha'.symm)))
  have havg := family_mul_le_of_disjoint_blocks hr b hd hu hno
  simp only [Fintype.card_fin] at havg
  have hchoose : (k - 1) * (r * k).choose r = k * (r * k - 1).choose r := by
    have h := Nat.choose_mul_succ_eq (r * k - 1) r
    rw [Nat.sub_add_cancel (Nat.mul_pos hr hk),
      show r * k - r = r * (k - 1) by rw [Nat.mul_sub_left_distrib, Nat.mul_one]] at h
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r * ((k - 1) * (r * k).choose r) = (r * k).choose r * (r * (k - 1)) := by ac_rfl
      _ = (r * k - 1).choose r * (r * k) := h.symm
      _ = r * (k * (r * k - 1).choose r) := by ac_rfl
  rw [hchoose, Nat.mul_comm E.ncard k] at havg
  exact Nat.le_of_mul_le_mul_left havg hk

/-- The exact extremal matching count at the perfect-matching vertex threshold. -/
theorem extremalCount_perfect_boundary {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    extremalCount (r * k) r k = (r * k - 1).choose r := by
  apply le_antisymm
  · apply (extremalCount_le_iff _ _ _ _).mpr
    exact fun _ hu hno => family_ncard_le_perfect_boundary hr hk hu hno
  · exact clique_lower_bound hr hk (Nat.sub_le _ _)

/-- The two-candidate Erdős matching formula when `n = r*k`.
In this boundary case it holds for every positive uniformity, not only `r ≥ 3`. -/
theorem extremalCount_perfect_boundary_formula {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    extremalCount (r * k) r k =
      max ((r * k - 1).choose r)
        ((r * k).choose r - (r * k - k + 1).choose r) := by
  apply le_antisymm
  · rw [extremalCount_perfect_boundary hr hk]
    exact le_max_left _ _
  · apply max_le (clique_lower_bound hr hk (Nat.sub_le _ _))
    apply coverStar_lower_bound hk
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right k hr

end EMCInfrastructure
