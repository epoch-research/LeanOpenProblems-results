import FormalConjecturesUtil
import Submission.HypergraphBridge

/-!
# Extremal-Set-Theory `(i, j)`-Shifting on `Finset (Finset (Fin n))`

This file implements standard extremal-set-theory $(i, j)$-compression / shifting on finite set
families `F : Finset (Finset (Fin n))` for Erdős Problem 1020, proving:

1. Injectivity of `shiftSet i j F` on `F` ($i \ne j$), preserving family cardinality and
   $r$-uniformity.
2. Preservation of the matching-free property: `HasMatching (shiftIJ i j F) k → HasMatching F k`
   for $i \ne j$.
3. Fixed-point characterization of shifted families:
   `IsShifted F ↔ ∀ i j : Fin n, i < j → shiftIJ i j F = F`.
4. Strict decrease of `familyWeight` under any nontrivial $(i, j)$-shift ($i < j$), yielding
   `exists_shifted` by strong induction on `familyWeight F`.
-/

namespace Erdos1020

/-
## Element swap and `(i, j)`-shift definitions
-/

/-- Replace `j` by `i` in `e : Finset (Fin n)`. -/
def swapElem {n : ℕ} (i j : Fin n) (e : Finset (Fin n)) : Finset (Fin n) :=
  (e.erase j) ∪ {i}

/-- Action of `(i, j)`-compression on a single edge `e` relative to a family `F`. -/
def shiftSet {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n)))
    (e : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ e ∧ i ∉ e ∧ (e.erase j ∪ {i}) ∉ F then e.erase j ∪ {i} else e

/-- The `(i, j)`-shifted family obtained by applying `shiftSet i j F` to every edge in `F`. -/
def shiftIJ {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.image (shiftSet i j F)

/-- A family `F` is shifted (left-compressed) if replacing any element `j ∈ e` by a smaller element
`i < j` with `i ∉ e` keeps the edge inside `F`. -/
def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃e : Finset (Fin n)⦄, e ∈ F → ∀ ⦃i j : Fin n⦄, i < j → j ∈ e → i ∉ e → e.erase j ∪ {i} ∈ F

/-- Total coordinate weight $\sum_{e \in F} \sum_{x \in e} x$ of a family `F`. -/
def familyWeight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ e ∈ F, ∑ x ∈ e, x.val

/-
## Elementary properties of `e.erase j ∪ {i}` and `shiftSet`
-/

lemma swapElem_eq {n : ℕ} (i j : Fin n) (e : Finset (Fin n)) :
    swapElem i j e = e.erase j ∪ {i} := rfl

lemma erase_union_singleton_eq_insert {n : ℕ} (i j : Fin n) (e : Finset (Fin n)) :
    e.erase j ∪ {i} = insert i (e.erase j) := by
  ext x
  simp

lemma mem_left_erase_union_singleton {n : ℕ} (i j : Fin n) (e : Finset (Fin n)) :
    i ∈ e.erase j ∪ {i} :=
  Finset.mem_union_right _ (Finset.mem_singleton_self i)

lemma notMem_right_erase_union_singleton {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (e : Finset (Fin n)) :
    j ∉ e.erase j ∪ {i} := by
  simp [hij.symm]

/-- Swapping `j` to `i` and then `i` back to `j` recovers `e` when `i ≠ j`, `j ∈ e`, `i ∉ e`. -/
lemma erase_union_singleton_involutive {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {e : Finset (Fin n)} (hje : j ∈ e) (hie : i ∉ e) :
    (e.erase j ∪ {i}).erase i ∪ {j} = e := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (⟨hne_i, ⟨_, hxe⟩ | rfl⟩ | rfl)
    · exact hxe
    · exact False.elim (hne_i rfl)
    · exact hje
  · intro hxe
    by_cases hxj : x = j
    · exact Or.inr hxj
    · have hxi : x ≠ i := fun h ↦ hie (h ▸ hxe)
      exact Or.inl ⟨hxi, Or.inl ⟨hxj, hxe⟩⟩

lemma card_erase_union_singleton {n : ℕ} {i j : Fin n} {e : Finset (Fin n)}
    (hje : j ∈ e) (hie : i ∉ e) :
    (e.erase j ∪ {i}).card = e.card := by
  rw [erase_union_singleton_eq_insert]
  have hi_erase : i ∉ e.erase j := fun h ↦ hie (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hi_erase, Finset.card_erase_add_one hje]

lemma sum_val_erase_union_singleton_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {e : Finset (Fin n)} (hje : j ∈ e) (hie : i ∉ e) :
    ∑ x ∈ e.erase j ∪ {i}, x.val < ∑ x ∈ e, x.val := by
  rw [erase_union_singleton_eq_insert]
  have hi_erase : i ∉ e.erase j := fun h ↦ hie (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hi_erase]
  have hSumErase := Finset.sum_erase_add (s := e) (f := fun x : Fin n ↦ x.val) hje
  have hij_val : i.val < j.val := hij
  omega

/-
## Injectivity, cardinality preservation, and uniformity preservation
-/

/-- `shiftSet i j F` is injective on `F` whenever `i ≠ j`. -/
theorem shiftSet_injOn {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (F : Finset (Finset (Fin n))) :
    Set.InjOn (shiftSet i j F) (F : Set (Finset (Fin n))) := by
  intro e₁ he₁ e₂ he₂ hEq
  have he₁F : e₁ ∈ F := he₁
  have he₂F : e₂ ∈ F := he₂
  unfold shiftSet at hEq
  split_ifs at hEq with h₁ h₂ h₂
  · have hInv₁ := erase_union_singleton_involutive hij h₁.1 h₁.2.1
    have hInv₂ := erase_union_singleton_involutive hij h₂.1 h₂.2.1
    rw [← hInv₁, hEq, hInv₂]
  · exfalso
    rw [hEq] at h₁
    exact h₁.2.2 he₂F
  · exfalso
    rw [← hEq] at h₂
    exact h₂.2.2 he₁F
  · exact hEq

/-- `(i, j)`-shifting preserves the cardinality of `F` whenever `i ≠ j`. -/
theorem card_shiftIJ {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (F : Finset (Finset (Fin n))) :
    (shiftIJ i j F).card = F.card :=
  Finset.card_image_of_injOn (shiftSet_injOn hij F)

/-- `(i, j)`-shifting preserves `r`-uniformity. -/
theorem IsUniform.shiftIJ {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hUnif : IsUniform F r) (i j : Fin n) :
    IsUniform (Erdos1020.shiftIJ i j F) r := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨e, heF, rfl⟩
  unfold shiftSet
  split_ifs with h
  · rw [card_erase_union_singleton h.1 h.2.1]
    exact hUnif e heF
  · exact hUnif e heF

/-
## Membership structure of `shiftIJ i j F` and matching preservation
-/

/-- Any edge `d ∈ shiftIJ i j F` that was not originally in `F` must contain `i`, omit `j`, and
come from shifting `d.erase i ∪ {j} ∈ F`. -/
theorem mem_shiftIJ_of_notMem {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} {d : Finset (Fin n)}
    (hd : d ∈ shiftIJ i j F) (hdF : d ∉ F) :
    i ∈ d ∧ j ∉ d ∧ d.erase i ∪ {j} ∈ F := by
  rcases Finset.mem_image.mp hd with ⟨e, heF, hEq⟩
  unfold shiftSet at hEq
  split_ifs at hEq with h
  · subst hEq
    refine ⟨mem_left_erase_union_singleton i j e,
      notMem_right_erase_union_singleton hij e, ?_⟩
    rw [erase_union_singleton_involutive hij h.1 h.2.1]
    exact heF
  · subst hEq
    exact False.elim (hdF heF)

/-- Any edge `d ∈ shiftIJ i j F` with `j ∈ d` and `i ∉ d` must satisfy both `d ∈ F` and
`d.erase j ∪ {i} ∈ F`. -/
theorem mem_and_swap_mem_of_mem_shiftIJ {n : ℕ} {i j : Fin n}
    {F : Finset (Finset (Fin n))} {d : Finset (Fin n)}
    (hd : d ∈ shiftIJ i j F) (hjd : j ∈ d) (hid : i ∉ d) :
    d ∈ F ∧ d.erase j ∪ {i} ∈ F := by
  rcases Finset.mem_image.mp hd with ⟨e, heF, hEq⟩
  unfold shiftSet at hEq
  split_ifs at hEq with h
  · exfalso
    rw [← hEq] at hid
    exact hid (mem_left_erase_union_singleton i j e)
  · subst hEq
    refine ⟨heF, ?_⟩
    by_contra hnot
    exact h ⟨hjd, hid, hnot⟩

/-- `(i, j)`-shifting does not create new `k`-matchings: if `shiftIJ i j F` has a matching of size
`k` ($i \ne j$), then `F` already has a matching of size `k`. -/
theorem hasMatching_of_shiftIJ {n k : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} (hMatch : HasMatching (shiftIJ i j F) k) :
    HasMatching F k := by
  rcases hMatch with ⟨M, hMF', hMcard, hMdisj⟩
  by_cases hSubF : M ⊆ F
  · exact ⟨M, hSubF, hMcard, hMdisj⟩
  · rcases Finset.not_subset.mp hSubF with ⟨e₀, he₀M, he₀notF⟩
    obtain ⟨hi₀, hj₀, he₀'F⟩ := mem_shiftIJ_of_notMem hij (hMF' he₀M) he₀notF
    let e₀' := e₀.erase i ∪ {j}
    have hOtherNoI : ∀ e ∈ M.erase e₀, i ∉ e := by
      intro e he
      rcases Finset.mem_erase.mp he with ⟨hne, heM⟩
      exact Finset.disjoint_left.mp (hMdisj he₀M heM hne.symm) hi₀
    have hOtherInF : ∀ e ∈ M.erase e₀, e ∈ F := by
      intro e he
      by_contra henotF
      have heM : e ∈ M := Finset.mem_of_mem_erase he
      have hi_in_e := (mem_shiftIJ_of_notMem hij (hMF' heM) henotF).1
      exact hOtherNoI e he hi_in_e
    by_cases hHasJ : ∃ e₁ ∈ M.erase e₀, j ∈ e₁
    · rcases hHasJ with ⟨e₁, he₁Erase, hj₁⟩
      rcases Finset.mem_erase.mp he₁Erase with ⟨hne₁₀, he₁M⟩
      have hi₁ : i ∉ e₁ := hOtherNoI e₁ he₁Erase
      obtain ⟨_, he₁'F⟩ := mem_and_swap_mem_of_mem_shiftIJ (hMF' he₁M) hj₁ hi₁
      let e₁' := e₁.erase j ∪ {i}
      let R := (M.erase e₀).erase e₁
      let M₂ := insert e₀' (insert e₁' R)
      have hRNoIJ : ∀ e ∈ R, i ∉ e ∧ j ∉ e := by
        intro e heR
        rcases Finset.mem_erase.mp heR with ⟨hne₁, heErase₀⟩
        have heM : e ∈ M := Finset.mem_of_mem_erase heErase₀
        exact ⟨hOtherNoI e heErase₀,
          Finset.disjoint_left.mp (hMdisj he₁M heM hne₁.symm) hj₁⟩
      have he₁'notR : e₁' ∉ R := fun h ↦
        (hRNoIJ e₁' h).1 (mem_left_erase_union_singleton i j e₁)
      have he₀'notR : e₀' ∉ R := fun h ↦
        (hRNoIJ e₀' h).2 (mem_left_erase_union_singleton j i e₀)
      have he₀'ne₁' : e₀' ≠ e₁' := by
        intro hEq
        have hj_in : j ∈ e₁' := hEq ▸ mem_left_erase_union_singleton j i e₀
        exact notMem_right_erase_union_singleton hij e₁ hj_in
      have he₀'notIns : e₀' ∉ insert e₁' R := by
        simp [he₀'ne₁', he₀'notR]
      refine ⟨M₂, ?_, ?_, ?_⟩
      · intro d hd
        simp only [M₂, Finset.mem_insert] at hd
        rcases hd with rfl | rfl | hdR
        · exact he₀'F
        · exact he₁'F
        · exact hOtherInF d (Finset.mem_of_mem_erase hdR)
      · dsimp [M₂]
        rw [Finset.card_insert_of_notMem he₀'notIns,
          Finset.card_insert_of_notMem he₁'notR]
        have hCardR : R.card + 1 = (M.erase e₀).card := Finset.card_erase_add_one he₁Erase
        have hCardErase : (M.erase e₀).card + 1 = M.card := Finset.card_erase_add_one he₀M
        omega
      · have hDisj₀₁ : Disjoint e₀ e₁ := hMdisj he₀M he₁M hne₁₀.symm
        have hDisj₀'₁' : Disjoint e₀' e₁' := by
          rw [Finset.disjoint_left]
          intro x hx₀ hx₁
          simp only [e₀', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx₀
          rcases hx₀ with ⟨hxne_i, hxe₀⟩ | rfl
          · simp only [e₁', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx₁
            rcases hx₁ with ⟨_, hxe₁⟩ | rfl
            · exact Finset.disjoint_left.mp hDisj₀₁ hxe₀ hxe₁
            · exact hxne_i rfl
          · exact notMem_right_erase_union_singleton hij e₁ hx₁
        have he₀'Sub : e₀' ⊆ e₀ ∪ e₁ := by
          intro x hx
          simp only [e₀', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx
          rcases hx with ⟨_, hxe₀⟩ | rfl
          · exact Finset.mem_union_left _ hxe₀
          · exact Finset.mem_union_right _ hj₁
        have he₁'Sub : e₁' ⊆ e₀ ∪ e₁ := by
          intro x hx
          simp only [e₁', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx
          rcases hx with ⟨_, hxe₁⟩ | rfl
          · exact Finset.mem_union_right _ hxe₁
          · exact Finset.mem_union_left _ hi₀
        have hUnionDisjR : ∀ e ∈ R, Disjoint (e₀ ∪ e₁) e := by
          intro e heR
          rcases Finset.mem_erase.mp heR with ⟨hne₁, heErase₀⟩
          rcases Finset.mem_erase.mp heErase₀ with ⟨hne₀, heM⟩
          exact Finset.disjoint_union_left.mpr
            ⟨hMdisj he₀M heM hne₀.symm, hMdisj he₁M heM hne₁.symm⟩
        have hRDisj : (R : Set (Finset (Fin n))).PairwiseDisjoint id :=
          hMdisj.subset (by
            intro e heR
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase heR))
        have hIns1Disj : ((insert e₁' R : Finset (Finset (Fin n))) :
            Set (Finset (Fin n))).PairwiseDisjoint id := by
          rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
          refine ⟨hRDisj, fun e heR _ ↦ ?_⟩
          exact (hUnionDisjR e heR).mono_left he₁'Sub
        dsimp only [M₂]
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hIns1Disj, fun e he _ ↦ ?_⟩
        simp only [Finset.mem_coe, Finset.mem_insert] at he
        rcases he with rfl | heR
        · exact hDisj₀'₁'
        · exact (hUnionDisjR e heR).mono_left he₀'Sub
    · push Not at hHasJ
      let M₁ := insert e₀' (M.erase e₀)
      have he₀'notErase : e₀' ∉ M.erase e₀ := fun h ↦
        hHasJ e₀' h (mem_left_erase_union_singleton j i e₀)
      refine ⟨M₁, ?_, ?_, ?_⟩
      · intro d hd
        simp only [M₁, Finset.mem_insert] at hd
        rcases hd with rfl | hdErase
        · exact he₀'F
        · exact hOtherInF d hdErase
      · dsimp [M₁]
        rw [Finset.card_insert_of_notMem he₀'notErase, Finset.card_erase_add_one he₀M]
        exact hMcard
      · have hEraseDisj : ((M.erase e₀ : Finset (Finset (Fin n))) :
            Set (Finset (Fin n))).PairwiseDisjoint id :=
          hMdisj.subset (Finset.erase_subset e₀ M)
        dsimp only [M₁]
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hEraseDisj, fun e heErase _ ↦ ?_⟩
        rcases Finset.mem_erase.mp heErase with ⟨hne₀, heM⟩
        have hDisj₀ : Disjoint (e₀.erase i) e :=
          (hMdisj he₀M heM hne₀.symm).mono_left (Finset.erase_subset i e₀)
        have hDisjJ : Disjoint ({j} : Finset (Fin n)) e :=
          Finset.disjoint_singleton_left.mpr (hHasJ e heErase)
        exact Finset.disjoint_union_left.mpr ⟨hDisj₀, hDisjJ⟩

/-- Contrapositive form of `hasMatching_of_shiftIJ`: `(i, j)`-shifting preserves `¬ HasMatching`. -/
theorem not_hasMatching_shiftIJ {n k : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} (hNoMatch : ¬ HasMatching F k) :
    ¬ HasMatching (shiftIJ i j F) k :=
  fun hMatch ↦ hNoMatch (hasMatching_of_shiftIJ hij hMatch)

/-
## Characterization of `IsShifted`, weight decrease, and `exists_shifted`
-/

/-- A family `F` is shifted if and only if it is fixed by `shiftIJ i j` for all `i < j`. -/
theorem isShifted_iff {n : ℕ} (F : Finset (Finset (Fin n))) :
    IsShifted F ↔ ∀ i j : Fin n, i < j → shiftIJ i j F = F := by
  constructor
  · intro hS i j hij
    have hPointwise : ∀ e ∈ F, shiftSet i j F e = e := by
      intro e heF
      unfold shiftSet
      split_ifs with h
      · exact False.elim (h.2.2 (hS heF hij h.1 h.2.1))
      · rfl
    calc
      shiftIJ i j F = F.image (shiftSet i j F) := rfl
      _ = F.image id := Finset.image_congr hPointwise
      _ = F := Finset.image_id
  · intro hFix e heF i j hij hje hie
    by_contra hnot
    have hMem : shiftSet i j F e ∈ shiftIJ i j F := Finset.mem_image_of_mem _ heF
    rw [shiftSet, if_pos ⟨hje, hie, hnot⟩, hFix i j hij] at hMem
    exact hnot hMem

/-- Any nontrivial `(i, j)`-shift with `i < j` strictly decreases `familyWeight`. -/
theorem familyWeight_shiftIJ_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {F : Finset (Finset (Fin n))} (hne : shiftIJ i j F ≠ F) :
    familyWeight (shiftIJ i j F) < familyWeight F := by
  have hij_ne : i ≠ j := ne_of_lt hij
  unfold familyWeight
  rw [shiftIJ, Finset.sum_image (shiftSet_injOn hij_ne F)]
  apply Finset.sum_lt_sum
  · intro e _
    unfold shiftSet
    split_ifs with h
    · exact le_of_lt (sum_val_erase_union_singleton_lt hij h.1 h.2.1)
    · exact le_rfl
  · by_contra hAllEq
    push Not at hAllEq
    apply hne
    have hPointwise : ∀ e ∈ F, shiftSet i j F e = e := by
      intro e heF
      have hLe := hAllEq e heF
      unfold shiftSet at hLe ⊢
      split_ifs at hLe ⊢ with h
      · exact False.elim (not_lt_of_ge hLe (sum_val_erase_union_singleton_lt hij h.1 h.2.1))
      · rfl
    calc
      shiftIJ i j F = F.image (shiftSet i j F) := rfl
      _ = F.image id := Finset.image_congr hPointwise
      _ = F := Finset.image_id

theorem familyWeight_shiftIJ_le {n : ℕ} {i j : Fin n} (hij : i < j)
    (F : Finset (Finset (Fin n))) :
    familyWeight (shiftIJ i j F) ≤ familyWeight F := by
  by_cases hEq : shiftIJ i j F = F
  · rw [hEq]
  · exact le_of_lt (familyWeight_shiftIJ_lt hij hEq)

/-- By repeatedly applying `(i, j)`-shifts ($i < j$), every family `F` can be transformed into a
shifted family `F'` of the same cardinality that preserves uniformity and `¬ HasMatching · k` for
all `r` and `k`. -/
theorem exists_shifted {n : ℕ} (F : Finset (Finset (Fin n))) :
    ∃ F' : Finset (Finset (Fin n)),
      IsShifted F' ∧
      F'.card = F.card ∧
      (∀ r : ℕ, IsUniform F r → IsUniform F' r) ∧
      (∀ k : ℕ, ¬ HasMatching F k → ¬ HasMatching F' k) := by
  suffices h : ∀ w : ℕ, ∀ G : Finset (Finset (Fin n)), familyWeight G = w →
      ∃ F' : Finset (Finset (Fin n)),
        IsShifted F' ∧
        F'.card = G.card ∧
        (∀ r : ℕ, IsUniform G r → IsUniform F' r) ∧
        (∀ k : ℕ, ¬ HasMatching G k → ¬ HasMatching F' k) from
    h (familyWeight F) F rfl
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro G hw
    classical
    by_cases hS : IsShifted G
    · exact ⟨G, hS, rfl, fun _ hU ↦ hU, fun _ hM ↦ hM⟩
    · rw [isShifted_iff] at hS
      push Not at hS
      rcases hS with ⟨i, j, hij, hne⟩
      let G₁ := shiftIJ i j G
      have hlt : familyWeight G₁ < w := hw ▸ familyWeight_shiftIJ_lt hij hne
      rcases ih (familyWeight G₁) hlt G₁ rfl with ⟨F', hSF', hCard, hUnif, hNoMatch⟩
      have hij_ne : i ≠ j := ne_of_lt hij
      refine ⟨F', hSF', ?_, ?_, ?_⟩
      · rw [hCard, card_shiftIJ hij_ne G]
      · intro r hUG
        exact hUnif r (hUG.shiftIJ i j)
      · intro k hNMG
        exact hNoMatch k (not_hasMatching_shiftIJ hij_ne hNMG)

/-- Convenience specialization of `exists_shifted` for a fixed uniformity `r` and matching threshold
`k`. -/
theorem exists_shifted_of_uniform {n r k : ℕ} {F : Finset (Finset (Fin n))}
    (hUnif : IsUniform F r) (hNoMatch : ¬ HasMatching F k) :
    ∃ F' : Finset (Finset (Fin n)),
      IsShifted F' ∧ IsUniform F' r ∧ ¬ HasMatching F' k ∧ F'.card = F.card := by
  rcases exists_shifted F with ⟨F', hSF', hCard, hU, hNM⟩
  exact ⟨F', hSF', hU r hUnif, hNM k hNoMatch, hCard⟩

end Erdos1020
