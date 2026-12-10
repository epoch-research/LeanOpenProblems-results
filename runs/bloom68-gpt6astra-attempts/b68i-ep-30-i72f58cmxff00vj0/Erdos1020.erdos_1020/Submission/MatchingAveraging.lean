import FormalConjecturesUtil

/-! Finite matching averaging, independently of the conjectured bound. -/

namespace Erdos1020.Averaging

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def matchings (r k : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact univ.filter fun M =>
    (∀ e ∈ M, e.card = r) ∧ M.card = k ∧ (M : Set (Finset α)).PairwiseDisjoint id

@[simp]
theorem mem_matchings (r k : ℕ) (M : Finset (Finset α)) :
    M ∈ matchings r k ↔
    (∀ e ∈ M, e.card = r) ∧ M.card = k ∧ (M : Set (Finset α)).PairwiseDisjoint id := by
  classical
  simp [matchings]

theorem equiv_mem_matchings {β : Type*} [Fintype β] [DecidableEq β]
    {r k : ℕ} (σ : α ≃ β) {M : Finset (Finset α)}
    (hM : M ∈ matchings r k) : σ.finsetCongr.finsetCongr M ∈ matchings r k := by
  classical
  obtain ⟨hu, hc, hd⟩ := (mem_matchings r k M).mp hM
  apply (mem_matchings r k _).mpr
  refine ⟨?_, by simpa [Equiv.finsetCongr_apply] using hc, ?_⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    simpa [Equiv.finsetCongr_apply] using hu a ha
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    have hne : a' ≠ b' := fun he => hab (congrArg σ.finsetCongr he)
    exact (Finset.disjoint_map σ.toEmbedding).mpr (hd ha' hb' hne)

/-- Every uniform edge lies in the same number of matchings. -/
theorem card_fiber_eq {r k : ℕ} (a b : Finset α) (ha : a.card = r) (hb : b.card = r) :
    ((matchings r k).filter fun M => a ∈ M).card =
      ((matchings r k).filter fun M => b ∈ M).card := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq a b (ha.trans hb.symm)
  have hσ' : σ.finsetCongr a = b := hσ
  apply Finset.card_bij (fun M _ => σ.finsetCongr.finsetCongr M)
  · intro M hM
    obtain ⟨hM, haM⟩ := Finset.mem_filter.mp hM
    refine Finset.mem_filter.mpr ⟨equiv_mem_matchings σ hM, ?_⟩
    rw [← hσ']
    exact Finset.mem_map.mpr ⟨a, haM, rfl⟩
  · intro M _ N _ h
    exact σ.finsetCongr.finsetCongr.injective h
  · intro N hN
    obtain ⟨hN, hbN⟩ := Finset.mem_filter.mp hN
    refine ⟨σ.symm.finsetCongr.finsetCongr N, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨equiv_mem_matchings σ.symm hN, ?_⟩
      apply Finset.mem_map.mpr
      refine ⟨b, hbN, ?_⟩
      change σ.symm.finsetCongr b = a
      rw [← hσ']
      exact σ.finsetCongr.symm_apply_apply a
    · exact σ.finsetCongr.finsetCongr.apply_symm_apply N

/-- Averaging over all `k`-matchings bounds the density by `(k-1)/k`.
The hypothesis that a `k`-matching exists prevents a vacuous averaging denominator. -/
theorem averaging_bound {r k : ℕ} (hk : 0 < k) (A : Finset (Finset α))
    (hu : ∀ e ∈ A, e.card = r)
    (hm : ∀ M ∈ matchings (α := α) r k, ¬ M ⊆ A)
    (hex : (matchings (α := α) r k).Nonempty) :
    A.card * k ≤ (Fintype.card α).choose r * (k - 1) := by
  classical
  let U : Finset (Finset α) := univ.powersetCard r
  let P : Finset (Finset (Finset α)) := matchings r k
  obtain ⟨M₀, hM₀⟩ := hex
  have hcM₀ : M₀.card = k := ((mem_matchings r k M₀).mp hM₀).2.1
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hcM₀ ▸ hk)
  have hce₀ : e₀.card = r := ((mem_matchings r k M₀).mp hM₀).1 e₀ he₀
  let d := (P.filter fun M => e₀ ∈ M).card
  have hd : 0 < d := Finset.card_pos.mpr ⟨M₀, Finset.mem_filter.mpr ⟨hM₀, he₀⟩⟩
  have hfib (e : Finset α) (he : e.card = r) :
      (P.bipartiteAbove (fun e M => e ∈ M) e).card = d := by
    exact card_fiber_eq e e₀ he hce₀
  have hU : ∀ M ∈ P, U.bipartiteBelow (fun e M => e ∈ M) M = M := by
    intro M hM
    ext e
    simp only [Finset.mem_bipartiteBelow]
    constructor
    · exact fun h => h.2
    · intro he
      refine ⟨?_, he⟩
      simp only [U, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ((mem_matchings r k M).mp hM).1 e he
  have hcount : U.card * d = P.card * k :=
    Finset.card_mul_eq_card_mul (fun e M => e ∈ M)
      (fun e he => hfib e ((Finset.mem_powersetCard.mp he).2))
      (fun M hM => by rw [hU M hM]; exact ((mem_matchings r k M).mp hM).2.1)
  have hA : A.card * d ≤ P.card * (k - 1) := by
    apply Finset.card_mul_le_card_mul (fun e M => e ∈ M)
      (fun e he => (hfib e (hu e he)).ge)
    intro M hM
    have hss : A.bipartiteBelow (fun e M => e ∈ M) M ⊂ M := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun e he => (Finset.mem_filter.mp he).2, ?_⟩
      intro heq
      apply hm M hM
      intro e he
      rw [← heq] at he
      exact (Finset.mem_filter.mp he).1
    have hlt := Finset.card_lt_card hss
    have hcard := ((mem_matchings r k M).mp hM).2.1
    omega
  have hmul : (A.card * k) * d ≤ (U.card * (k - 1)) * d := by
    calc
      (A.card * k) * d = (A.card * d) * k := by ring
      _ ≤ (P.card * (k - 1)) * k := Nat.mul_le_mul_right k hA
      _ = (P.card * k) * (k - 1) := by ring
      _ = (U.card * d) * (k - 1) := by rw [hcount]
      _ = (U.card * (k - 1)) * d := by ring
  have h := Nat.le_of_mul_le_mul_right hmul hd
  simpa [U] using h

/-- The product of an `r`-set and a `k`-set has its evident matching of `k` fibers. -/
theorem matchings_nonempty_mul (r k : ℕ) (hr : 0 < r) :
    (matchings (α := Fin (r * k)) r k).Nonempty := by
  classical
  let block (i : Fin k) : Finset (Fin r × Fin k) :=
    univ.map ⟨fun j => (j, i), fun _ _ h => congrArg Prod.fst h⟩
  have hcard (i : Fin k) : (block i).card = r := by simp [block]
  have hmem (i : Fin k) (x : Fin r × Fin k) : x ∈ block i ↔ x.2 = i := by
    constructor
    · intro hx
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx
      exact (congrArg Prod.snd hj).symm
    · intro hx
      exact Finset.mem_map.mpr ⟨x.1, Finset.mem_univ _, Prod.ext rfl hx.symm⟩
  have hinj : Function.Injective block := by
    intro i j hij
    have h : ((⟨0, hr⟩ : Fin r), i) ∈ block j := by
      rw [← hij]
      exact (hmem i _).mpr rfl
    exact (hmem j _).mp h
  let M : Finset (Finset (Fin r × Fin k)) := univ.image block
  have hM : M ∈ matchings r k := by
    apply (mem_matchings r k M).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hcard i
    · simp [M, Finset.card_image_of_injective _ hinj]
    · intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      have hij : i = j := ((hmem i x).mp hxi).symm.trans ((hmem j x).mp hxj)
      exact hab (congrArg block hij)
  exact ⟨finProdFinEquiv.finsetCongr.finsetCongr M,
    equiv_mem_matchings finProdFinEquiv hM⟩

/-- Set-based version of the averaging inequality, compatible with `Hypergraph.edgeSet`. -/
theorem set_averaging_bound {r k : ℕ} (hk : 0 < k) (E : Set (Set α))
    (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id)
    (hex : (matchings (α := α) r k).Nonempty) :
    E.ncard * k ≤ (Fintype.card α).choose r * (k - 1) := by
  classical
  let A : Finset (Finset α) := univ.filter fun e => (e : Set α) ∈ E
  have hmem (e : Finset α) : e ∈ A ↔ (e : Set α) ∈ E := by simp [A]
  have hc : E.ncard = A.card := by
    have heq : E = (fun e : Finset α => (e : Set α)) '' (A : Set _) := by
      ext e
      constructor
      · intro he
        refine ⟨e.toFinite.toFinset, ?_, by simp⟩
        exact (hmem _).mpr (by simpa using he)
      · rintro ⟨e, he, rfl⟩
        exact (hmem e).mp he
    rw [heq, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  rw [hc]
  apply averaging_bound hk A (fun e he => by simpa using hu (e : Set α) ((hmem e).mp he)) _ hex
  intro M hM hMA
  obtain ⟨_, hcard, hd⟩ := (mem_matchings r k M).mp hM
  apply hm
  refine ⟨(fun e : Finset α => (e : Set α)) '' (M : Set _), ?_, ?_, ?_⟩
  · rintro e ⟨a, ha, rfl⟩
    exact (hmem a).mp (hMA ha)
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hcard]
  · rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩ hab
    apply Finset.disjoint_coe.mpr
    exact hd ha' hb' (fun h => hab (congrArg (fun e : Finset α => (e : Set α)) h))

/-- At exactly `r*k` vertices the partition average is the sharp clique bound. -/
theorem edge_count_exact_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (E : Set (Set (Fin (r * k)))) (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ (r * k - 1).choose r := by
  have h := set_averaging_bound hk E hu hm (matchings_nonempty_mul r k hr)
  simp only [Fintype.card_fin] at h
  have hplus : r * k - 1 + 1 = r * k := Nat.sub_add_cancel (Nat.mul_pos hr hk)
  have hsub : r * k - r = r * (k - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hid := Nat.choose_mul_succ_eq (r * k - 1) r
  rw [hplus, hsub] at hid
  have hid' : (r * k - 1).choose r * k = (r * k).choose r * (k - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r * ((r * k - 1).choose r * k) = (r * k - 1).choose r * (r * k) := by ring
      _ = (r * k).choose r * (r * (k - 1)) := hid
      _ = r * ((r * k).choose r * (k - 1)) := by ring
  rw [← hid'] at h
  exact Nat.le_of_mul_le_mul_right h hk

end Erdos1020.Averaging

