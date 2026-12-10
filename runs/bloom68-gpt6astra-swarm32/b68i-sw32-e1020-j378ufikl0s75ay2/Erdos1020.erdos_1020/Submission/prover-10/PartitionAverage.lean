import FormalConjecturesUtil

/-!
# Partition averaging for matching-free set families

The verified transitive-action averaging argument from `Averaging13.lean`,
restricted to the helper chain needed for the sharp endpoint `n = r*k`.
This file is independent of `Submission.Spec`.
-/

namespace Erdos1020Aux.PartitionAverage

open Finset

/-- Double counting translates of a fixed test set under a transitive action. -/
theorem card_mul_card_le_of_transitive_action
    (G X : Type*) [Group G] [Fintype G] [Fintype X] [DecidableEq X] [MulAction G X]
    [MulAction.IsPretransitive G X]
    (A B : Finset X) (q : ℕ)
    (h : ∀ g : G, (B.filter fun x => g • x ∈ A).card ≤ q) :
    A.card * B.card ≤ Fintype.card X * q := by
  classical
  by_cases hX : IsEmpty X
  · letI := hX
    have hA : A = ∅ := by ext x; exact isEmptyElim x
    simp [hA]
  haveI : Nonempty X := not_isEmpty_iff.mp hX
  let x₀ : X := Classical.choice inferInstance
  let d := (Finset.univ.filter fun g : G => g • x₀ ∈ A).card
  have hfiber (x : X) :
      (Finset.univ.filter fun g : G => g • x ∈ A).card = d := by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x₀ x
    unfold d
    refine Finset.card_bijective (fun g : G => g * a) (Equiv.mulRight a).bijective ?_
    intro g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_smul, ha]
  have hbase (g : G) :
      (Finset.univ.filter fun x : X => g • x ∈ A).card = A.card := by
    refine Finset.card_bijective (fun x : X => g • x) (MulAction.toPerm g).bijective ?_
    simp
  have hcount : Fintype.card X * d = Fintype.card G * A.card := by
    simpa only [Finset.card_univ] using
      (Finset.card_mul_eq_card_mul (fun (x : X) (g : G) => g • x ∈ A)
        (s := Finset.univ) (t := Finset.univ)
        (fun x _ => hfiber x) (fun g _ => hbase g))
  have hbound : B.card * d ≤ Fintype.card G * q := by
    simpa only [Finset.card_univ] using
      (Finset.card_mul_le_card_mul (fun (x : X) (g : G) => g • x ∈ A)
        (s := B) (t := Finset.univ)
        (fun x _ => (hfiber x).ge) (fun g _ => h g))
  have hmult := Nat.mul_le_mul_right (Fintype.card X) hbound
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  nlinarith [hcount]

/-- A matching in a family excluding a `k`-matching has at most `k-1` members. -/
theorem matching_card_le {α : Type*} {F M : Set (Set α)} {k : ℕ}
    (hk : 0 < k)
    (hno : ¬ ∃ N ⊆ F, N.ncard = k ∧ N.PairwiseDisjoint id)
    (hMF : M ⊆ F) (hM : M.PairwiseDisjoint id) :
    M.ncard ≤ k - 1 := by
  by_contra h
  have hcard : k ≤ M.ncard := by omega
  obtain ⟨N, hNM, hNcard⟩ := Set.exists_subset_card_eq hcard
  exact hno ⟨N, hNM.trans hMF, hNcard, hM.subset hNM⟩

open scoped Pointwise

/-- Averaging a disjoint test family over vertex permutations. -/
theorem uniform_family_bound {α : Type*} [Fintype α] [DecidableEq α]
    (r k : ℕ) (hk : 0 < k) (F : Set (Set α))
    (huni : ∀ e ∈ F, e.ncard = r)
    (hno : ¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id)
    (B : Finset (Set.powersetCard α r))
    (hB : (B : Set (Set.powersetCard α r)).PairwiseDisjoint
      (fun e => (e : Set α))) :
    F.ncard * B.card ≤ (Fintype.card α).choose r * (k - 1) := by
  classical
  let X := Set.powersetCard α r
  let A : Finset X := Finset.univ.filter fun e => (e : Set α) ∈ F
  have himage : (fun e : X => (e : Set α)) '' (A : Set X) = F := by
    ext e
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2
    · intro he
      have hecard : e.toFinset.card = r := by
        rw [← Set.ncard_eq_toFinset_card']
        exact huni e he
      refine ⟨⟨e.toFinset, hecard⟩, ?_, ?_⟩
      · simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        change (↑e.toFinset : Set α) ∈ F
        simpa only [Set.coe_toFinset] using he
      · change (↑e.toFinset : Set α) = e
        simp
  have hAcard : A.card = F.ncard := by
    rw [← himage, Set.ncard_image_of_injective _ SetLike.coe_injective,
      Set.ncard_coe_finset]
  haveI : MulAction.IsPretransitive (Equiv.Perm α) X :=
    Set.powersetCard.isPretransitive
  have hbound := card_mul_card_le_of_transitive_action
    (Equiv.Perm α) X A B (k - 1) (fun g => ?_)
  · rw [hAcard] at hbound
    convert hbound using 1
    rw [← Nat.card_eq_fintype_card (α := X)]
    exact congrArg (fun z => z * (k - 1))
      (by simpa only [Nat.card_eq_fintype_card] using (Set.powersetCard.card α r).symm)
  let C : Finset X := B.filter fun e => g • e ∈ A
  let M : Set (Set α) := (fun e : X => ((g • e : X) : Set α)) '' (C : Set X)
  have hcoe : Function.Injective (fun e : X => ((g • e : X) : Set α)) :=
    SetLike.coe_injective.comp (MulAction.injective g)
  have hMcard : M.ncard = C.card := by
    simp only [M, Set.ncard_image_of_injective _ hcoe, Set.ncard_coe_finset]
  have hMF : M ⊆ F := by
    rintro e ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
  have hsmul (e : X) : ((g • e : X) : Set α) = g • (e : Set α) := by
    change ((↑(g • e) : Finset α) : Set α) = _
    rw [Set.powersetCard.coe_smul, Finset.coe_smul_finset]
    rfl
  have hM : M.PairwiseDisjoint id := by
    rintro e ⟨a, ha, rfl⟩ f ⟨b, hb, rfl⟩ hab
    change Disjoint ((g • a : X) : Set α) ((g • b : X) : Set α)
    simp only [hsmul, Set.disjoint_smul_set]
    exact hB (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      (fun h => hab (by rw [h]))
  have hm := matching_card_le hk hno hMF hM
  simpa only [hMcard] using hm

/-- A product embedding produces disjoint blocks of equal cardinality. -/
theorem exists_disjoint_blocks_of_embedding {α : Type*} [Fintype α] [DecidableEq α]
    (r t : ℕ) (hr : 0 < r) (e : (Fin t × Fin r) ↪ α) :
    ∃ B : Finset (Set.powersetCard α r), B.card = t ∧
      (B : Set (Set.powersetCard α r)).PairwiseDisjoint (fun b => (b : Set α)) := by
  classical
  let f (i : Fin t) : Fin r ↪ α :=
    ⟨fun j => e (i, j), fun a b hab => (Prod.mk.inj (e.injective hab)).2⟩
  let b (i : Fin t) : Set.powersetCard α r := Set.powersetCard.ofFinEmb r α (f i)
  have hb (i : Fin t) : (b i : Set α) = Set.range (f i) :=
    Set.powersetCard.coe_ofFinEmb r α (f i)
  have hdisj (i j : Fin t) (hij : i ≠ j) : Disjoint (b i : Set α) (b j : Set α) := by
    rw [hb, hb, Set.disjoint_left]
    rintro x ⟨u, hu⟩ ⟨v, hv⟩
    exact hij (Prod.mk.inj (e.injective (hu.trans hv.symm))).1
  have hinj : Function.Injective b := by
    intro i j hij
    let z : Fin r := ⟨0, hr⟩
    have hmem : f i z ∈ (b i : Set α) := by
      rw [hb]
      exact ⟨z, rfl⟩
    rw [hij, hb] at hmem
    obtain ⟨w, hw⟩ := hmem
    exact (Prod.mk.inj (e.injective hw)).1.symm
  refine ⟨Finset.univ.image b, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rintro a ha c hc hac
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
    exact hdisj i j (fun h => hac (by rw [h]))

/-- The averaging bound for any number of disjoint equal-sized blocks. -/
theorem uniform_family_bound_of_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    (r k t : ℕ) (hr : 0 < r) (hk : 0 < k) (hrt : t * r ≤ Fintype.card α)
    (F : Set (Set α)) (huni : ∀ e ∈ F, e.ncard = r)
    (hno : ¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) :
    F.ncard * t ≤ (Fintype.card α).choose r * (k - 1) := by
  classical
  obtain ⟨e : (Fin t × Fin r) ↪ α⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Fin t × Fin r) (β := α) (by simpa using hrt)
  obtain ⟨B, hcard, hdisj⟩ := exists_disjoint_blocks_of_embedding r t hr e
  simpa only [hcard] using uniform_family_bound r k hk F huni hno B hdisj

/-- At `n = r*k`, partition averaging gives the exact clique upper bound. -/
theorem uniform_family_bound_at_mul
    (r k : ℕ) (hr : 0 < r) (hk : 0 < k) (F : Set (Set (Fin (r * k))))
    (huni : ∀ e ∈ F, e.ncard = r)
    (hno : ¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) :
    F.ncard ≤ (r * k - 1).choose r := by
  classical
  have hbound := uniform_family_bound_of_mul_le r k k hr hk
    (by simp [Nat.mul_comm]) F huni hno
  simp only [Fintype.card_fin] at hbound
  have hchoose := Nat.choose_mul_succ_eq (r * k - 1) r
  rw [Nat.sub_add_cancel (Nat.mul_pos hr hk)] at hchoose
  have hmulsub : r * k - r = r * (k - 1) := by
    simp [Nat.mul_sub_left_distrib]
  have hrelation : (r * k - 1).choose r * k = (r * k).choose r * (k - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r * ((r * k - 1).choose r * k) = (r * k - 1).choose r * (r * k) := by ring
      _ = (r * k).choose r * (r * k - r) := hchoose
      _ = r * ((r * k).choose r * (k - 1)) := by rw [hmulsub]; ring
  rw [← hrelation] at hbound
  exact Nat.le_of_mul_le_mul_right hbound hk

end Erdos1020Aux.PartitionAverage
