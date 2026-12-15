import FormalConjecturesUtil

/-!
# Finset Hypergraph Bridge, Extremal Constructions, and Base Cases for Erdős Problem 1020

This file bridges the `Hypergraph (Fin n)` formulation of Erdős Problem 1020 with finite set
families `Finset (Finset (Fin n))`, establishes the lower bound via the clique and star
constructions, provides `sSup` helper lemmas, and proves the base cases $k = 1$, $r = 1$, and
$n = rk - 1$.
-/

namespace Erdos1020

/-
## Basic predicates and bridge between `Hypergraph (Fin n)` and `Finset (Finset (Fin n))`
-/

/-- A finite family `F` of subsets of `Fin n` contains a matching of size `k` if it has `k`
pairwise disjoint edges. -/
def HasMatching {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id

/-- A finite family `F` of subsets of `Fin n` is `r`-uniform if every edge has cardinality `r`. -/
def IsUniform {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ e ∈ F, e.card = r

/-- The set of achievable edge counts of `r`-uniform `Hypergraph (Fin n)`s on `Set.univ` with no
matching of size `k`. Notice `sSup (hypergraphEdgeCounts n r k)` matches `Erdos1020.f n r k`. -/
abbrev hypergraphEdgeCounts (n r k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

/-- The set of achievable cardinalities of `r`-uniform families `F : Finset (Finset (Fin n))` with
no matching of size `k`. -/
abbrev finsetEdgeCounts (n r k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ F : Finset (Finset (Fin n)),
    IsUniform F r ∧ ¬ HasMatching F k ∧ F.card = m}

lemma HasMatching.mono {n k : ℕ} {F G : Finset (Finset (Fin n))} (hFG : F ⊆ G)
    (hF : HasMatching F k) : HasMatching G k := by
  rcases hF with ⟨M, hMF, hcard, hdisj⟩
  exact ⟨M, hMF.trans hFG, hcard, hdisj⟩

/-- Exact equivalence between the `Hypergraph (Fin n)` edge-count set and the
`Finset (Finset (Fin n))` cardinality set. -/
theorem hypergraphEdgeCounts_eq_finsetEdgeCounts (n r k : ℕ) :
    hypergraphEdgeCounts n r k = finsetEdgeCounts n r k := by
  ext m
  constructor
  · rintro ⟨H, _, hUnif, hNoMatch, rfl⟩
    classical
    let F : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun e : Finset (Fin n) ↦ (e : Set (Fin n)) ∈ H.edgeSet)
    have hImage : ((fun e : Finset (Fin n) ↦ (e : Set (Fin n))) ''
        (F : Set (Finset (Fin n)))) = H.edgeSet := by
      ext s
      simp only [Set.mem_image, Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact he
      · intro hs
        exact ⟨s.toFinset, by simpa using hs, Set.coe_toFinset s⟩
    refine ⟨F, ?_, ?_, ?_⟩
    · intro e he
      have heH : (e : Set (Fin n)) ∈ H.edgeSet := (Finset.mem_filter.mp he).2
      simpa [Set.ncard_coe_finset] using hUnif (e : Set (Fin n)) heH
    · rintro ⟨M, hMF, hMcard, hMdisj⟩
      apply hNoMatch
      let M' : Set (Set (Fin n)) :=
        (fun e : Finset (Fin n) ↦ (e : Set (Fin n))) '' (M : Set (Finset (Fin n)))
      refine ⟨M', ?_, ?_, ?_⟩
      · rintro _ ⟨e, heM, rfl⟩
        exact (Finset.mem_filter.mp (hMF heM)).2
      · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
        exact hMcard
      · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
        have hne' : e₁ ≠ e₂ := fun h ↦ hne (congrArg _ h)
        exact Finset.disjoint_coe.mpr (hMdisj he₁ he₂ hne')
    · rw [← hImage, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  · rintro ⟨F, hUnif, hNoMatch, rfl⟩
    let E : Set (Set (Fin n)) :=
      (fun e : Finset (Fin n) ↦ (e : Set (Fin n))) '' (F : Set (Finset (Fin n)))
    let H : Hypergraph (Fin n) :=
      { vertexSet := Set.univ
        edgeSet := E
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H, rfl, ?_, ?_, ?_⟩
    · rintro _ ⟨e, heF, rfl⟩
      rw [Set.ncard_coe_finset]
      exact hUnif e heF
    · rintro ⟨M', hM'E, hM'card, hM'disj⟩
      classical
      let M : Finset (Finset (Fin n)) :=
        F.filter (fun e : Finset (Fin n) ↦ (e : Set (Fin n)) ∈ M')
      have hMImage : ((fun e : Finset (Fin n) ↦ (e : Set (Fin n))) ''
          (M : Set (Finset (Fin n)))) = M' := by
        ext s
        simp only [Set.mem_image, Finset.mem_coe, M, Finset.mem_filter]
        constructor
        · rintro ⟨e, ⟨_, heM'⟩, rfl⟩
          exact heM'
        · intro hsM'
          rcases hM'E hsM' with ⟨e, heF, rfl⟩
          exact ⟨e, ⟨heF, hsM'⟩, rfl⟩
      apply hNoMatch
      refine ⟨M, Finset.filter_subset _ F, ?_, ?_⟩
      · have hncard : M'.ncard = M.card := by
          rw [← hMImage, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
        exact hncard.symm.trans hM'card
      · intro e₁ he₁ e₂ he₂ hne
        have he₁' : (e₁ : Set (Fin n)) ∈ M' := (Finset.mem_filter.mp he₁).2
        have he₂' : (e₂ : Set (Fin n)) ∈ M' := (Finset.mem_filter.mp he₂).2
        have hne' : (e₁ : Set (Fin n)) ≠ (e₂ : Set (Fin n)) := Finset.coe_injective.ne hne
        exact Finset.disjoint_coe.mp (hM'disj he₁' he₂' hne')
    · change E.ncard = F.card
      rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

theorem sSup_hypergraphEdgeCounts_eq_sSup_finsetEdgeCounts (n r k : ℕ) :
    sSup (hypergraphEdgeCounts n r k) = sSup (finsetEdgeCounts n r k) := by
  rw [hypergraphEdgeCounts_eq_finsetEdgeCounts]

/-
## Nonemptiness and upper bounds on the edge-count sets
-/

theorem isUniform_empty (n r : ℕ) : IsUniform (∅ : Finset (Finset (Fin n))) r := by
  intro _ he
  exact False.elim (Finset.notMem_empty _ he)

theorem not_hasMatching_empty {n k : ℕ} (hk : 0 < k) :
    ¬ HasMatching (∅ : Finset (Finset (Fin n))) k := by
  rintro ⟨M, hM, hcard, _⟩
  rw [Finset.subset_empty.mp hM, Finset.card_empty] at hcard
  omega

theorem zero_mem_finsetEdgeCounts {n r k : ℕ} (hk : 0 < k) :
    0 ∈ finsetEdgeCounts n r k :=
  ⟨∅, isUniform_empty n r, not_hasMatching_empty hk, Finset.card_empty⟩

theorem finsetEdgeCounts_nonempty {n r k : ℕ} (hk : 0 < k) :
    (finsetEdgeCounts n r k).Nonempty :=
  ⟨0, zero_mem_finsetEdgeCounts hk⟩

theorem hypergraphEdgeCounts_nonempty {n r k : ℕ} (hk : 0 < k) :
    (hypergraphEdgeCounts n r k).Nonempty := by
  rw [hypergraphEdgeCounts_eq_finsetEdgeCounts]
  exact finsetEdgeCounts_nonempty hk

/-- Every `r`-uniform family on `Fin n` is a subset of `Finset.univ.powersetCard r`, hence has
cardinality at most `n.choose r`. -/
theorem IsUniform.subset_powersetCard_univ {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform F r) :
    F ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
  intro e he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hF e he⟩

theorem IsUniform.card_le_choose {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform F r) :
    F.card ≤ n.choose r := by
  calc
    F.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card :=
      Finset.card_le_card hF.subset_powersetCard_univ
    _ = n.choose r := by simp

theorem bddAbove_finsetEdgeCounts (n r k : ℕ) :
    BddAbove (finsetEdgeCounts n r k) := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨F, hUnif, _, rfl⟩
  exact hUnif.card_le_choose

theorem bddAbove_hypergraphEdgeCounts (n r k : ℕ) :
    BddAbove (hypergraphEdgeCounts n r k) := by
  rw [hypergraphEdgeCounts_eq_finsetEdgeCounts]
  exact bddAbove_finsetEdgeCounts n r k

/-
## Extremal lower bound constructions (Clique and Star)
-/

lemma card_filter_val_lt_le (n m : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun x ↦ x.val < m)).card ≤ m := by
  let S := (Finset.univ : Finset (Fin n)).filter (fun x ↦ x.val < m)
  have hSub : S.image Fin.val ⊆ Finset.range m := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hSub
    _ = m := Finset.card_range m

lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun x ↦ x.val < m)).card = m := by
  let S := (Finset.univ : Finset (Fin n)).filter (fun x ↦ x.val < m)
  have hEq : S.image Fin.val = Finset.range m := by
    ext a
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ha
      exact ⟨⟨a, lt_of_lt_of_le ha hm⟩, ha, rfl⟩
  rw [← Finset.card_image_of_injective S Fin.val_injective, hEq, Finset.card_range]

/-- The clique construction `F_clique`: all `r`-element subsets of `{0, ..., r * k - 2}` in
`Fin n`. -/
def cliqueFamily (n r k : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).filter (fun x ↦ x.val < r * k - 1)).powersetCard r

theorem isUniform_cliqueFamily (n r k : ℕ) :
    IsUniform (cliqueFamily n r k) r := by
  intro e he
  exact (Finset.mem_powersetCard.mp he).2

theorem card_cliqueFamily {n r k : ℕ} (hrk : r * k - 1 ≤ n) :
    (cliqueFamily n r k).card = (r * k - 1).choose r := by
  rw [cliqueFamily, Finset.card_powersetCard, card_filter_val_lt hrk]

theorem not_hasMatching_cliqueFamily {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    ¬ HasMatching (cliqueFamily n r k) k := by
  rintro ⟨M, hMF, hMcard, hMdisj⟩
  let S := (Finset.univ : Finset (Fin n)).filter (fun x ↦ x.val < r * k - 1)
  have hSub : M.biUnion id ⊆ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, heM, hxe⟩
    exact (Finset.mem_powersetCard.mp (hMF heM)).1 hxe
  have hCardLe : (M.biUnion id).card ≤ r * k - 1 :=
    (Finset.card_le_card hSub).trans (card_filter_val_lt_le n (r * k - 1))
  have hCardEq : (M.biUnion id).card = k * r := by
    rw [Finset.card_biUnion hMdisj]
    have hUnif : ∀ e ∈ M, (id e).card = r := fun e he ↦
      (Finset.mem_powersetCard.mp (hMF he)).2
    rw [Finset.sum_congr rfl hUnif, Finset.sum_const, hMcard, smul_eq_mul]
  have hpos : 0 < r * k := Nat.mul_pos hr hk
  rw [hCardEq, Nat.mul_comm] at hCardLe
  omega

/-- The star construction `F_star`: all `r`-element subsets of `Fin n` intersecting
`{0, ..., k - 2}`. -/
def starFamily (n r k : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun e ↦ ∃ x ∈ e, x.val < k - 1)

theorem isUniform_starFamily (n r k : ℕ) :
    IsUniform (starFamily n r k) r := by
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

theorem card_starFamily_sub {n r k : ℕ} (hkn : k - 1 ≤ n) :
    (starFamily n r k).card = n.choose r - (n - (k - 1)).choose r := by
  let U := (Finset.univ : Finset (Fin n)).powersetCard r
  let T := (Finset.univ : Finset (Fin n)).filter (fun x : Fin n ↦ ¬ x.val < k - 1)
  have hTcard : T.card = n - (k - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun x : Fin n ↦ x.val < k - 1)
    rw [card_filter_val_lt hkn, Finset.card_fin] at hpart
    change (k - 1) + T.card = n at hpart
    omega
  have hCompl : U.filter (fun e ↦ ¬ ∃ x ∈ e, x.val < k - 1) = T.powersetCard r := by
    ext e
    simp only [U, T, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      not_exists, not_and]
    constructor
    · rintro ⟨hcard, hno⟩
      refine ⟨?_, hcard⟩
      intro x hxe
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hno x hxe⟩
    · rintro ⟨heT, hcard⟩
      refine ⟨hcard, ?_⟩
      intro x hxe
      exact (Finset.mem_filter.mp (heT hxe)).2
  have hSum := Finset.card_filter_add_card_filter_not
    (s := U) (fun e ↦ ∃ x ∈ e, x.val < k - 1)
  change (starFamily n r k).card + (U.filter (fun e ↦ ¬ ∃ x ∈ e, x.val < k - 1)).card = U.card
    at hSum
  rw [hCompl, Finset.card_powersetCard, hTcard] at hSum
  have hUcard : U.card = n.choose r := by simp [U]
  rw [hUcard] at hSum
  omega

theorem card_starFamily {n r k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (starFamily n r k).card = n.choose r - (n - k + 1).choose r := by
  rw [card_starFamily_sub (by omega)]
  have hsub : n - (k - 1) = n - k + 1 := by omega
  rw [hsub]

theorem not_hasMatching_starFamily {n r k : ℕ} (hk : 0 < k) :
    ¬ HasMatching (starFamily n r k) k := by
  rintro ⟨M, hMF, hMcard, hMdisj⟩
  let C := (Finset.univ : Finset (Fin n)).filter (fun x ↦ x.val < k - 1)
  have hDisjInter : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e ↦ e ∩ C) := by
    intro e₁ he₁ e₂ he₂ hne
    exact (hMdisj he₁ he₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hSub : M.biUnion (fun e ↦ e ∩ C) ⊆ C := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, _, hxe⟩
    exact (Finset.mem_inter.mp hxe).2
  have hUpper : (M.biUnion (fun e ↦ e ∩ C)).card ≤ k - 1 :=
    (Finset.card_le_card hSub).trans (card_filter_val_lt_le n (k - 1))
  have hLower : k ≤ (M.biUnion (fun e ↦ e ∩ C)).card := by
    rw [Finset.card_biUnion hDisjInter]
    have hOneLe : ∀ e ∈ M, 1 ≤ (e ∩ C).card := by
      intro e heM
      rcases (Finset.mem_filter.mp (hMF heM)).2 with ⟨x, hxe, hxlt⟩
      exact Finset.Nonempty.card_pos ⟨x, Finset.mem_inter.mpr
        ⟨hxe, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxlt⟩⟩⟩
    calc
      k = ∑ _e ∈ M, 1 := by rw [Finset.sum_const, hMcard, smul_eq_mul, mul_one]
      _ ≤ ∑ e ∈ M, (e ∩ C).card := Finset.sum_le_sum hOneLe
  omega

theorem clique_mem_finsetEdgeCounts {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    (r * k - 1).choose r ∈ finsetEdgeCounts n r k :=
  ⟨cliqueFamily n r k, isUniform_cliqueFamily n r k,
    not_hasMatching_cliqueFamily hr hk, card_cliqueFamily hrk⟩

theorem star_sub_mem_finsetEdgeCounts {n r k : ℕ} (hk : 0 < k) (hkn : k - 1 ≤ n) :
    n.choose r - (n - (k - 1)).choose r ∈ finsetEdgeCounts n r k :=
  ⟨starFamily n r k, isUniform_starFamily n r k,
    not_hasMatching_starFamily hk, card_starFamily_sub hkn⟩

theorem star_mem_finsetEdgeCounts {n r k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ∈ finsetEdgeCounts n r k :=
  ⟨starFamily n r k, isUniform_starFamily n r k,
    not_hasMatching_starFamily hk, card_starFamily hk hkn⟩

/-
## `sSup` lower bound and upper-bound reduction helpers
-/

theorem max_le_sSup_finsetEdgeCounts {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤
      sSup (finsetEdgeCounts n r k) := by
  have hkn : k - 1 ≤ n := by
    have h1 : 1 * k ≤ r * k := Nat.mul_le_mul_right k hr
    omega
  have hStarBound : n.choose r - (n - k + 1).choose r ≤ n.choose r - (n - (k - 1)).choose r :=
    Nat.sub_le_sub_left (Nat.choose_le_choose r (by omega)) _
  exact max_le
    (le_csSup (bddAbove_finsetEdgeCounts n r k) (clique_mem_finsetEdgeCounts hr hk hrk))
    (hStarBound.trans
      (le_csSup (bddAbove_finsetEdgeCounts n r k) (star_sub_mem_finsetEdgeCounts hk hkn)))

theorem max_le_sSup_hypergraphEdgeCounts {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤
      sSup (hypergraphEdgeCounts n r k) := by
  rw [hypergraphEdgeCounts_eq_finsetEdgeCounts]
  exact max_le_sSup_finsetEdgeCounts hr hk hrk

theorem sSup_finsetEdgeCounts_le_of_bound {n r k B : ℕ} (hk : 0 < k)
    (hB : ∀ F : Finset (Finset (Fin n)), IsUniform F r → ¬ HasMatching F k → F.card ≤ B) :
    sSup (finsetEdgeCounts n r k) ≤ B := by
  refine csSup_le (finsetEdgeCounts_nonempty hk) ?_
  rintro m ⟨F, hUnif, hNoMatch, rfl⟩
  exact hB F hUnif hNoMatch

theorem sSup_hypergraphEdgeCounts_le_of_bound {n r k B : ℕ} (hk : 0 < k)
    (hB : ∀ F : Finset (Finset (Fin n)), IsUniform F r → ¬ HasMatching F k → F.card ≤ B) :
    sSup (hypergraphEdgeCounts n r k) ≤ B := by
  rw [hypergraphEdgeCounts_eq_finsetEdgeCounts]
  exact sSup_finsetEdgeCounts_le_of_bound hk hB

theorem sSup_hypergraphEdgeCounts_eq_max_of_bound {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n)
    (hB : ∀ F : Finset (Finset (Fin n)), IsUniform F r → ¬ HasMatching F k →
      F.card ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)) :
    sSup (hypergraphEdgeCounts n r k) =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) :=
  le_antisymm
    (sSup_hypergraphEdgeCounts_le_of_bound hk hB)
    (max_le_sSup_hypergraphEdgeCounts hr hk hrk)

/-
## Base cases: `k = 1`, `r = 1`, and `n = r * k - 1`
-/

/-- Base case `k = 1`: any family with no `1`-matching is empty. -/
theorem eq_empty_of_not_hasMatching_one {n : ℕ} {F : Finset (Finset (Fin n))}
    (hNoMatch : ¬ HasMatching F 1) :
    F = ∅ := by
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
  exact hNoMatch ⟨{e}, Finset.singleton_subset_iff.mpr he, Finset.card_singleton e,
    by simp [Set.pairwiseDisjoint_singleton]⟩

theorem max_formula_eq_zero_of_k_eq_one {n r : ℕ} (hr : 0 < r) :
    max ((r * 1 - 1).choose r) (n.choose r - (n - 1 + 1).choose r) = 0 := by
  have h1 : (r * 1 - 1).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h2 : n.choose r - (n - 1 + 1).choose r = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Nat.choose_eq_zero_of_lt hr]
    · have hsub : n - 1 + 1 = n := by omega
      rw [hsub, Nat.sub_self]
  rw [h1, h2, max_self]

theorem card_le_max_of_k_eq_one {n r : ℕ} (hr : 0 < r) (F : Finset (Finset (Fin n)))
    (hNoMatch : ¬ HasMatching F 1) :
    F.card ≤ max ((r * 1 - 1).choose r) (n.choose r - (n - 1 + 1).choose r) := by
  rw [eq_empty_of_not_hasMatching_one hNoMatch, max_formula_eq_zero_of_k_eq_one hr,
    Finset.card_empty]

/-- Every `1`-uniform family consists of pairwise disjoint edges. -/
theorem IsUniform.pairwiseDisjoint_of_one {n : ℕ} {F : Finset (Finset (Fin n))}
    (hUnif : IsUniform F 1) :
    (F : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro e₁ he₁ e₂ he₂ hne
  rcases Finset.card_eq_one.mp (hUnif e₁ he₁) with ⟨x₁, rfl⟩
  rcases Finset.card_eq_one.mp (hUnif e₂ he₂) with ⟨x₂, rfl⟩
  have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg _ h)
  exact Finset.disjoint_singleton.mpr hxne

/-- Base case `r = 1`: any `1`-uniform family with no `k`-matching (`0 < k`) has size at most
`k - 1`. -/
theorem card_le_pred_of_r_eq_one {n k : ℕ} (hk : 0 < k) {F : Finset (Finset (Fin n))}
    (hUnif : IsUniform F 1) (hNoMatch : ¬ HasMatching F k) :
    F.card ≤ k - 1 := by
  by_contra hlt
  have hle : k ≤ F.card := by omega
  rcases Finset.exists_subset_card_eq hle with ⟨M, hMF, hMcard⟩
  have hMUnif : IsUniform M 1 := fun e he ↦ hUnif e (hMF he)
  exact hNoMatch ⟨M, hMF, hMcard, hMUnif.pairwiseDisjoint_of_one⟩

theorem max_formula_eq_pred_of_r_eq_one {n k : ℕ} (hk : 0 < k) (hkn : k - 1 ≤ n) :
    max ((1 * k - 1).choose 1) (n.choose 1 - (n - k + 1).choose 1) = k - 1 := by
  simp only [one_mul, Nat.choose_one_right]
  omega

theorem card_le_max_of_r_eq_one {n k : ℕ} (hk : 0 < k) (hkn : k - 1 ≤ n)
    {F : Finset (Finset (Fin n))} (hUnif : IsUniform F 1) (hNoMatch : ¬ HasMatching F k) :
    F.card ≤ max ((1 * k - 1).choose 1) (n.choose 1 - (n - k + 1).choose 1) := by
  rw [max_formula_eq_pred_of_r_eq_one hk hkn]
  exact card_le_pred_of_r_eq_one hk hUnif hNoMatch

/-- Base case `n = r * k - 1`: any `r`-uniform family on `Fin n` has size at most
`(r * k - 1).choose r`. -/
theorem max_formula_eq_choose_of_n_eq {n r k : ℕ} (hn : n = r * k - 1) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) = (r * k - 1).choose r := by
  subst hn
  exact max_eq_left (Nat.sub_le _ _)

theorem card_le_max_of_n_eq {n r k : ℕ} (hn : n = r * k - 1)
    {F : Finset (Finset (Fin n))} (hUnif : IsUniform F r) :
    F.card ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  rw [max_formula_eq_choose_of_n_eq hn, ← hn]
  exact hUnif.card_le_choose

end Erdos1020
