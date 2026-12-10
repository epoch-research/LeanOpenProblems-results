import FormalConjecturesUtil

/-!
# Width averaging

Let `σ e` record the indices of the blocks met by `e`. A `t`-set of block indices `J`
sees `e` exactly when `σ e ⊆ J`. If all supports have size at most `t`, weighting by
`weight s t (σ e).card` makes the total contribution of each `e` over all `J` the same.
`sum_weight` gives the exact identity, and `transfer` cancels its positive factor to turn
local weighted inequalities into a global cardinality inequality.
-/

namespace Erdos1020.Width
open Finset

variable {α β : Type*} {s t : ℕ}

/-- The integral width weight for `t`-subsets of `s` block indices. -/
def weight (s t v : ℕ) : ℕ := s.choose v * (v.factorial * (t - v).factorial)

/-- On the widths that occur, the binomial-ratio expression is exact even in `ℕ`. -/
theorem weight_eq_div {v : ℕ} (hv : v ≤ t) :
    weight s t v = t.factorial * s.choose v / t.choose v := by
  apply Nat.eq_div_of_mul_eq_left (Nat.choose_pos hv).ne'
  calc
    weight s t v * t.choose v = (t.choose v * v.factorial * (t - v).factorial) * s.choose v := by
      unfold weight; ac_rfl
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hv]

/-- The number of `t`-sets of indices seeing a fixed support. -/
theorem card_supersets (S : Finset (Fin s)) (hS : S.card ≤ t) :
    (((univ : Finset (Fin s)).powersetCard t).filter (S ⊆ ·)).card =
      (s - S.card).choose (t - S.card) := by
  rw [card_filter_powersetCard_subset S univ t (subset_univ S) hS, card_univ, Fintype.card_fin]

/-- Multiplying by the number of extensions of the support removes all dependence on width. -/
theorem choose_mul_weight {v : ℕ} (hv : v ≤ t) :
    (s - v).choose (t - v) * weight s t v = s.choose t * t.factorial := by
  calc
    _ = (s.choose v * (s - v).choose (t - v)) * (v.factorial * (t - v).factorial) := by
      unfold weight; ac_rfl
    _ = _ := by
      rw [← Nat.choose_mul hv, mul_assoc, ← mul_assoc (t.choose v),
        Nat.choose_mul_factorial_mul_factorial hv]

/-- The part of a family supported on `J`. No injectivity of `σ` is assumed. -/
def restrict (E : Finset α) (σ : α → Finset (Fin s)) (J : Finset (Fin s)) : Finset α :=
  E.filter fun e ↦ σ e ⊆ J

@[simp] theorem mem_restrict {E : Finset α} {σ : α → Finset (Fin s)} {J : Finset (Fin s)} {e : α} :
    e ∈ restrict E σ J ↔ e ∈ E ∧ σ e ⊆ J := mem_filter

/-- Summing the local weighted sizes over all `t`-sets counts each member of `E` with
multiplicity `s.choose t * t.factorial`. The identity itself does not require `t ≤ s`. -/
theorem sum_weight (E : Finset α) (σ : α → Finset (Fin s)) (hσ : ∀ e ∈ E, (σ e).card ≤ t) :
    (∑ J ∈ (univ : Finset (Fin s)).powersetCard t, ∑ e ∈ restrict E σ J, weight s t (σ e).card) =
      (s.choose t * t.factorial) * E.card := by
  let Js := (univ : Finset (Fin s)).powersetCard t
  calc
    _ = ∑ e ∈ E, ∑ _J ∈ Js.filter (σ e ⊆ ·), weight s t (σ e).card := by
      apply Finset.sum_comm'
      intro J e
      simp only [Js, mem_restrict, mem_filter]; tauto
    _ = ∑ _e ∈ E, s.choose t * t.factorial := by
      refine sum_congr rfl fun e he ↦ ?_
      rw [sum_const, Nat.nsmul_eq_mul, card_supersets (σ e) (hσ e he), choose_mul_weight (hσ e he)]
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]

/-- If each `t`-set gives the indicated weighted comparison, so do the unweighted
cardinalities globally. The families may have different underlying types and support maps. -/
theorem transfer {C D : ℕ} {A : Finset α} {H : Finset β}
    {σ : α → Finset (Fin s)} {τ : β → Finset (Fin s)} (hst : t ≤ s)
    (hA : ∀ e ∈ A, (σ e).card ≤ t) (hH : ∀ e ∈ H, (τ e).card ≤ t)
    (hloc : ∀ J ∈ (univ : Finset (Fin s)).powersetCard t,
      C * (∑ e ∈ restrict A σ J, weight s t (σ e).card) ≤
        D * (∑ e ∈ restrict H τ J, weight s t (τ e).card)) :
    C * A.card ≤ D * H.card := by
  have h := Finset.sum_le_sum hloc
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_weight A σ hA, sum_weight H τ hH,
    mul_left_comm C, mul_left_comm D] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (Nat.choose_pos hst) t.factorial_pos)

section RankThree

private theorem weight_eq_descFactorial (s t v : ℕ) :
    weight s t v = s.descFactorial v * (t - v).factorial := by
  rw [weight, Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl

@[simp] theorem weight_three_zero (s : ℕ) : weight s 3 0 = 6 := by
  simp [weight, Nat.factorial]

@[simp] theorem weight_three_one (s : ℕ) : weight s 3 1 = 2 * s := by
  simp [weight, Nat.factorial, mul_comm]

@[simp] theorem weight_three_two (s : ℕ) : weight s 3 2 = s * (s - 1) := by
  simp [weight_eq_descFactorial, Nat.descFactorial, mul_comm]

@[simp] theorem weight_three_three (s : ℕ) : weight s 3 3 = s * (s - 1) * (s - 2) := by
  simp [weight_eq_descFactorial, Nat.descFactorial, mul_assoc, mul_left_comm, mul_comm]

/-- Rank-three transfer for a separately defined local weight `w`. Only its four values
at widths `0,1,2,3` matter; nothing is required of its values beyond rank three. -/
theorem transfer_three {C D : ℕ} {A : Finset α} {H : Finset β}
    {σ : α → Finset (Fin s)} {τ : β → Finset (Fin s)} {w : ℕ → ℕ} (hs : 3 ≤ s)
    (hA : ∀ e ∈ A, (σ e).card ≤ 3) (hH : ∀ e ∈ H, (τ e).card ≤ 3)
    (hw0 : w 0 = 6) (hw1 : w 1 = 2 * s) (hw2 : w 2 = s * (s - 1))
    (hw3 : w 3 = s * (s - 1) * (s - 2))
    (hloc : ∀ J ∈ (univ : Finset (Fin s)).powersetCard 3,
      C * (∑ e ∈ restrict A σ J, w (σ e).card) ≤ D * (∑ e ∈ restrict H τ J, w (τ e).card)) :
    C * A.card ≤ D * H.card := by
  have hw (v : ℕ) (hv : v ≤ 3) : weight s 3 v = w v := by
    interval_cases v <;> simp [hw0, hw1, hw2, hw3]
  refine transfer hs hA hH fun J hJ ↦ ?_
  calc
    _ = C * (∑ e ∈ restrict A σ J, w (σ e).card) :=
      congrArg (C * ·) (sum_congr rfl fun e he ↦ hw _ (hA e (mem_restrict.mp he).1))
    _ ≤ D * (∑ e ∈ restrict H τ J, w (τ e).card) := hloc J hJ
    _ = _ := congrArg (D * ·) (sum_congr rfl fun e he ↦ (hw _ (hH e (mem_restrict.mp he).1)).symm)

end RankThree

section Blocks
variable [DecidableEq α]

/-- The support of a set of vertices in an indexed system of blocks. Vertices outside all
blocks (for instance in the hole of a frame) add nothing to its width. -/
def blockSupport (B : Fin s → Finset α) (e : Finset α) : Finset (Fin s) :=
  univ.filter fun i ↦ ¬ Disjoint e (B i)

@[simp] theorem mem_blockSupport {B : Fin s → Finset α} {e : Finset α} {i : Fin s} :
    i ∈ blockSupport B e ↔ ∃ x ∈ e, x ∈ B i := by simp [blockSupport, Finset.not_disjoint_iff]

/-- Every met block supplies a different vertex when the blocks are pairwise disjoint. -/
theorem card_blockSupport_le (B : Fin s → Finset α) (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (e : Finset α) : (blockSupport B e).card ≤ e.card := by
  classical
  have hit (i : ↥(blockSupport B e)) : ∃ x : ↥e, x.val ∈ B i.val := by
    obtain ⟨x, hxe, hxi⟩ := mem_blockSupport.mp i.property
    exact ⟨⟨x, hxe⟩, hxi⟩
  choose f hf using hit
  apply card_le_card_of_injective (f := f)
  intro i j hij
  apply Subtype.ext
  by_contra hne
  exact disjoint_left.mp (hB hne) (hij ▸ hf i) (hf j)

/-- For a frame whose blocks partition the complement of `hole`, testing the support is
exactly testing whether the whole edge lies in the local vertex set. -/
theorem blockSupport_subset_iff [Fintype α] {B : Fin s → Finset α} {hole e : Finset α}
    {J : Finset (Fin s)} (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hcover : univ.biUnion B = univ \ hole) :
    blockSupport B e ⊆ J ↔ e ⊆ hole ∪ J.biUnion B := by
  constructor
  · intro h x hx
    by_cases hh : x ∈ hole
    · exact mem_union_left _ hh
    have hU : x ∈ univ.biUnion B := hcover ▸ mem_sdiff.mpr ⟨mem_univ x, hh⟩
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hU
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, h (mem_blockSupport.mpr ⟨x, hx, hi⟩), hi⟩)
  · intro h i hi
    obtain ⟨x, hx, hxi⟩ := mem_blockSupport.mp hi
    rcases mem_union.mp (h hx) with hh | hJ
    · have hU : x ∈ univ.biUnion B := mem_biUnion.mpr ⟨i, mem_univ i, hxi⟩
      exact ((mem_sdiff.mp (hcover ▸ hU)).2 hh).elim
    · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hJ
      have hij : i = j := by
        by_contra hn
        exact disjoint_left.mp (hB hn) hxi hxj
      rwa [hij]

/-- Rewrite the local family in `transfer` as an ordinary vertex restriction. -/
theorem restrict_blockSupport [Fintype α] {B : Fin s → Finset α} {hole : Finset α}
    (hB : Pairwise fun i j ↦ Disjoint (B i) (B j)) (hcover : univ.biUnion B = univ \ hole)
    (E : Finset (Finset α)) (J : Finset (Fin s)) :
    restrict E (blockSupport B) J = E.filter (· ⊆ hole ∪ J.biUnion B) := by
  ext e
  rw [mem_restrict, mem_filter, blockSupport_subset_iff hB hcover]

end Blocks
end Erdos1020.Width
