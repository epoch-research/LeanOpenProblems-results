import Submission.Flag7Blocks

set_option Elab.async false

/-!
# Sparse evaluation of one-hot flag coefficients

A local flag vector contains at most one `1`. The lemmas here replace a
quadratic sum over every pair of flags by a single exact matrix lookup. They
are general and make no assumptions about triangle-freeness.
-/
namespace FiniteFlagAlgebra.Flag7Sparse

open Finset Matrix FiniteFlagAlgebra.Flag7Flags
open scoped BigOperators

/-- An option-valued catalog lookup; an absent descriptor has no active flag. -/
def catalogIndex {α : Type*} [BEq α] {n : ℕ} (cat : List α) (x : α) : Option (Fin n) :=
  if h : cat.idxOf x < n then some ⟨cat.idxOf x, h⟩ else none

/-- A complete duplicate-free catalog identifies its flag index exactly. -/
theorem catalogItem_eq_index {α : Type*} [BEq α] [LawfulBEq α]
    {n : ℕ} (cat : List α) (deflt x : α) (i : Fin n)
    (hlen : cat.length = n) (hnodup : cat.Nodup) :
    catalogItem cat deflt i = x ↔ catalogIndex cat x = some i := by
  have hi : i.val < cat.length := by simpa only [hlen] using i.isLt
  have hitem : catalogItem cat deflt i = cat[i.val] := by
    simp [catalogItem, List.getElem?_eq_getElem hi]
  rw [hitem]
  constructor
  · intro he
    have hidx : cat.idxOf x = i.val := by
      rw [← he]
      exact hnodup.idxOf_getElem i.val hi
    unfold catalogIndex
    rw [hidx]
    simp only [i.isLt, ↓reduceDIte]
  · intro he
    unfold catalogIndex at he
    split at he
    · rename_i h
      have hidx : cat.idxOf x = i.val := congrArg Fin.val (Option.some.inj he)
      have hx := List.getElem_idxOf (show cat.idxOf x < cat.length by simpa [hlen] using h)
      simpa only [hidx] using hx
    · contradiction

/-- The selected entry of a matrix, or zero if either one-hot vector is zero. -/
def optionEntry {A 𝕜 : Type*} [Zero 𝕜] (Q : A → A → 𝕜)
    (a b : Option A) : 𝕜 :=
  match a, b with
  | some i, some j => Q i j
  | _, _ => 0

/-- Exact contraction of an arbitrary matrix against two one-hot vectors. -/
theorem onehot_contraction {A 𝕜 : Type*} [Fintype A] [DecidableEq A]
    [Field 𝕜] (Q : A → A → 𝕜) (a b : Option A) :
    (∑ i, ∑ j, Q i j * (if a = some i then 1 else 0) *
      (if b = some j then 1 else 0)) = optionEntry Q a b := by
  cases a with
  | none => simp [optionEntry]
  | some i =>
    cases b with
    | none => simp [optionEntry]
    | some j =>
      simp only [Option.some.injEq, mul_ite, mul_one, mul_zero, optionEntry]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x hx hxi
        simp [Ne.symm hxi]
      · simp

/-- Reorder three independent finite sums. -/
theorem sum3_rotate {A B C 𝕜 : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid 𝕜] (f : A → B → C → 𝕜) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ c, ∑ a, ∑ b, f a b c := by rw [Finset.sum_comm]

/-- Move the flag-index sums inside the permutation average. -/
theorem matrixFlagCoefficient_as_symmetrized_bilinear
    {I R E P A C 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype R]
    [Fintype E] [Fintype P] [Fintype A]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (pos : (R ⊕ (E ⊕ E)) ⊕ P ≃ I)
    (flags : A → Configuration (R ⊕ E) C → 𝕜) (Q : A → A → 𝕜)
    (D : Configuration I C) :
    matrixFlagCoefficient pos flags Q D = symmetrize (fun H =>
      ∑ i, ∑ j, Q i j * flags i (H.pull (firstFlagIndex pos)) *
        flags j (H.pull (secondFlagIndex pos))) D := by
  unfold matrixFlagCoefficient symmetrize flagProduct
  simp only [Configuration.pull_pull, Finset.mul_sum, Finset.sum_mul]
  rw [sum3_rotate]
  apply Finset.sum_congr rfl
  intro σ hσ
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The active single-extension flag, if any. -/
def singleIndex (typ : ℕ) {n : ℕ} (D : Configuration (Fin 5 ⊕ Fin 1) Unit) : Option (Fin n) :=
  if rootMask D = typ then catalogIndex (singleCatalog 5 typ) (extensionMask D 0) else none

/-- The active double-extension flag, if any. -/
def doubleIndex (typ : ℕ) {n : ℕ} (D : Configuration (Fin 3 ⊕ Fin 2) Unit) : Option (Fin n) :=
  if rootMask D = typ then catalogIndex (doubleCatalog typ) (doubleProfile D) else none

/-- The five-root flags are exactly one-hot under the stated finite catalog
checks, including for configurations with triangles. -/
theorem singleFlag_as_onehot (typ n : ℕ)
    (hlen : (singleCatalog 5 typ).length = n) (hnodup : (singleCatalog 5 typ).Nodup)
    (i : Fin n) (D : Configuration (Fin 5 ⊕ Fin 1) Unit) :
    singleFlag typ i D = if singleIndex typ D = some i then 1 else 0 := by
  by_cases h : rootMask D = typ
  · simp only [singleFlag, singleIndex, h, ↓reduceIte, true_and]
    have hh := catalogItem_eq_index (singleCatalog 5 typ) 0 (extensionMask D 0) i hlen hnodup
    have he : extensionMask D 0 = catalogItem (singleCatalog 5 typ) 0 i ↔
        catalogIndex (singleCatalog 5 typ) (extensionMask D 0) = some i := by
      rw [eq_comm]
      exact hh
    simp only [he]
  · simp [singleFlag, singleIndex, h]

/-- The three-root flags are exactly one-hot under the stated finite catalog
checks, including for configurations with triangles. -/
theorem doubleFlag_as_onehot (typ n : ℕ)
    (hlen : (doubleCatalog typ).length = n) (hnodup : (doubleCatalog typ).Nodup)
    (i : Fin n) (D : Configuration (Fin 3 ⊕ Fin 2) Unit) :
    doubleFlag typ i D = if doubleIndex typ D = some i then 1 else 0 := by
  by_cases h : rootMask D = typ
  · simp only [doubleFlag, doubleIndex, h, ↓reduceIte, true_and]
    have hh := catalogItem_eq_index (doubleCatalog typ) (0, 0, false) (doubleProfile D) i hlen hnodup
    have he : doubleProfile D = catalogItem (doubleCatalog typ) (0, 0, false) i ↔
        catalogIndex (doubleCatalog typ) (doubleProfile D) = some i := by
      rw [eq_comm]
      exact hh
    simp only [he]
  · simp [doubleFlag, doubleIndex, h]

end FiniteFlagAlgebra.Flag7Sparse
