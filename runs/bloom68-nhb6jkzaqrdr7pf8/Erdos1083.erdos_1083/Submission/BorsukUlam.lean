/-
Copyright (c) 2026 Erdős 1083 Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Borsuk-Ulam and Discrete/Polynomial Ham Sandwich Theorems

This file proves the Borsuk-Ulam theorem and deduces the Discrete and Polynomial Ham Sandwich
theorems used for polynomial sign-cell partitioning.

## Main Results
1. `card_filter_fixed_mod_two`: Involution parity lemma on `Finset`.
2. `card_isAlt_facets_mod_two`: Mod-2 facet parity for alternating simplices without complementary
   edges.
-/

open Finset
open scoped BigOperators

namespace Erdos1083

/-
## Section 1: Involution Parity and Alternating Simplex Facet Parity
-/

/-- If `f` is an involution on a finite set `s`, the number of fixed points of `f` in `s` has the
same parity as `#s`. -/
lemma card_filter_fixed_mod_two {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) :
    #(s.filter (fun x ↦ f x = x)) % 2 = #s % 2 := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : ∃ x ∈ s, f x ≠ x
    · rcases h with ⟨x, hx, hfx_ne⟩
      have hfx_mem : f x ∈ s := hmem x hx
      have hfx_erase : f x ∈ s.erase x := mem_erase.mpr ⟨hfx_ne, hfx_mem⟩
      let s' := (s.erase x).erase (f x)
      have hs'_sub : s' ⊂ s := by
        refine ssubset_of_subset_of_ne ((erase_subset _ _).trans (erase_subset _ _)) ?_
        intro heq
        have : x ∈ s' := heq ▸ hx
        simp [s'] at this
      have hs'_mem : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 : y ≠ f x := (mem_erase.mp hy).1
        have hy2 : y ≠ x := (mem_erase.mp (mem_erase.mp hy).2).1
        have hy_s : y ∈ s := (erase_subset _ _ ((erase_subset _ _) hy))
        rw [mem_erase, mem_erase]
        refine ⟨?_, ?_, hmem y hy_s⟩
        · intro hfy
          have := hinv y hy_s
          rw [hfy, hinv x hx] at this
          exact hy2 this.symm
        · intro hfy
          have := hinv y hy_s
          rw [hfy] at this
          exact hy1 this.symm
      have hs'_inv : ∀ y ∈ s', f (f y) = y := fun y hy ↦
        hinv y (erase_subset _ _ (erase_subset _ _ hy))
      have hcard_s : #s = #s' + 2 := by
        have h1 : #(s.erase x) = #s' + 1 := (card_erase_add_one hfx_erase).symm
        have h2 : #s = #(s.erase x) + 1 := (card_erase_add_one hx).symm
        omega
      have hfilt_eq : s.filter (fun y ↦ f y = y) = s'.filter (fun y ↦ f y = y) := by
        ext y
        simp only [mem_filter, s', mem_erase]
        constructor
        · rintro ⟨hy_s, hfy⟩
          refine ⟨⟨?_, ?_, hy_s⟩, hfy⟩
          · rintro rfl; exact hfx_ne (hfy.symm.trans (hinv x hx))
          · rintro rfl; exact hfx_ne hfy
        · rintro ⟨⟨_, _, hy_s⟩, hfy⟩
          exact ⟨hy_s, hfy⟩
      rw [hfilt_eq, ih s' hs'_sub hs'_mem hs'_inv, hcard_s, Nat.add_mod_right]
    · push Not at h
      have hfilt : s.filter (fun x ↦ f x = x) = s := filter_true_of_mem h
      rw [hfilt]

/-- Alternating bit pattern starting with `b : Bool`. -/
def altBit (b : Bool) (s : ℕ) : Bool :=
  xor b (Nat.bodd s)

@[simp]
lemma altBit_zero (b : Bool) : altBit b 0 = b := by
  simp [altBit]

@[simp]
lemma altBit_succ (b : Bool) (s : ℕ) : altBit b (s + 1) = !altBit b s := by
  simp only [altBit, Nat.bodd_succ]
  cases b <;> cases Nat.bodd s <;> rfl

@[simp]
lemma altBit_not (b : Bool) (s : ℕ) : altBit (!b) s = !altBit b s := by
  simp only [altBit]
  cases b <;> cases Nat.bodd s <;> rfl

lemma altBit_true_ne_false (s : ℕ) : altBit true s ≠ altBit false s := by
  simp only [altBit]
  cases Nat.bodd s <;> decide

lemma eq_altBit_false_of_ne_true {b : Bool} {s : ℕ} (h : b ≠ altBit true s) :
    b = altBit false s := by
  have hnot := altBit_not true s
  cases b <;> cases h1 : altBit true s <;> cases h2 : altBit false s <;> simp_all

lemma succAbove_altBit_iff {m : ℕ} (δ : Fin (m + 1) → Bool) (j : Fin (m + 1)) :
    (∀ s : Fin m, δ (j.succAbove s) = altBit true s.1) ↔
      (∀ i : Fin (m + 1), i < j → δ i = altBit true i.1) ∧
      (∀ i : Fin (m + 1), j < i → δ i = altBit false i.1) := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi_lt : i.1 < j.1 := hi
      let s : Fin m := ⟨i.1, by omega⟩
      have hs : j.succAbove s = i := by
        rw [Fin.succAbove_of_castSucc_lt j s (by exact hi_lt)]
        ext; rfl
      simpa [hs, s] using h s
    · have hi_gt : j.1 < i.1 := hi
      obtain ⟨k, hk⟩ : ∃ k : ℕ, i.1 = k + 1 := ⟨i.1 - 1, by omega⟩
      let s : Fin m := ⟨k, by omega⟩
      have hs : j.succAbove s = i := by
        rw [Fin.succAbove_of_le_castSucc j s (by change j.1 ≤ k; omega)]
        ext; exact hk.symm
      have h1 := h s
      rw [hs] at h1
      simp only [s] at h1
      rw [h1, hk, altBit_succ, ← altBit_not]
      rfl
  · rintro ⟨hlt, hgt⟩ s
    by_cases hs : s.castSucc < j
    · have h1 : j.succAbove s = s.castSucc := Fin.succAbove_of_castSucc_lt j s hs
      rw [h1]
      exact hlt s.castSucc hs
    · have h1 : j.succAbove s = s.succ := Fin.succAbove_of_le_castSucc j s (not_lt.mp hs)
      have h2 : j < s.succ := by
        rw [Fin.lt_def] at hs ⊢
        simp only [Fin.val_castSucc, Fin.val_succ] at hs ⊢
        omega
      rw [h1, hgt s.succ h2, Fin.val_succ, altBit_succ, ← altBit_not]
      rfl

/-- Involution pairing adjacent indices `j` and `j ± 1` where `δ ∘ j.succAbove = altBit true`. -/
def bitInv {m : ℕ} (δ : Fin (m + 1) → Bool) (j : Fin (m + 1)) : Fin (m + 1) :=
  if δ j = altBit true j.1 then
    if h : j.1 + 1 < m + 1 then ⟨j.1 + 1, h⟩ else j
  else
    if h : 0 < j.1 then ⟨j.1 - 1, by omega⟩ else j

lemma bitInv_mem_and_inv {m : ℕ} (δ : Fin (m + 1) → Bool) {j : Fin (m + 1)}
    (hj : ∀ s : Fin m, δ (j.succAbove s) = altBit true s.1) :
    (∀ s : Fin m, δ ((bitInv δ j).succAbove s) = altBit true s.1) ∧
      bitInv δ (bitInv δ j) = j := by
  rw [succAbove_altBit_iff] at hj ⊢
  rcases hj with ⟨hlt, hgt⟩
  by_cases h1 : δ j = altBit true j.1
  · by_cases h2 : j.1 + 1 < m + 1
    · have hinv_eq : bitInv δ j = ⟨j.1 + 1, h2⟩ := by simp [bitInv, h1, h2]
      rw [hinv_eq]
      set j' : Fin (m + 1) := ⟨j.1 + 1, h2⟩
      have hj'_gt : j < j' := by rw [Fin.lt_def]; simp [j']
      have hδj' : δ j' = altBit false j'.1 := hgt j' hj'_gt
      have hnot : δ j' ≠ altBit true j'.1 := by
        rw [hδj']
        exact (altBit_true_ne_false j'.1).symm
      have hpos : 0 < j'.1 := by simp [j']
      refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ hgt i (hj'_gt.trans hi)⟩, ?_⟩
      · have hi_val : i.1 < j.1 + 1 := hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi_val) with heq | hlt'
        · have hij : i = j := Fin.ext heq
          subst hij; exact h1
        · exact hlt i hlt'
      · simp only [bitInv, hnot, ↓reduceIte, hpos, j']
        ext; simp
    · have hinv_eq : bitInv δ j = j := by simp [bitInv, h1, h2]
      rw [hinv_eq]
      exact ⟨⟨hlt, hgt⟩, hinv_eq⟩
  · by_cases h3 : 0 < j.1
    · have hinv_eq : bitInv δ j = ⟨j.1 - 1, by omega⟩ := by simp [bitInv, h1, h3]
      rw [hinv_eq]
      set j' : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
      have hj'_lt : j' < j := by change j.1 - 1 < j.1; omega
      have hδj' : δ j' = altBit true j'.1 := hlt j' hj'_lt
      have hlt_m : j'.1 + 1 < m + 1 := by simp [j']; omega
      have hδj_false : δ j = altBit false j.1 := eq_altBit_false_of_ne_true h1
      refine ⟨⟨fun i hi ↦ hlt i (hi.trans hj'_lt), fun i hi ↦ ?_⟩, ?_⟩
      · have hi_val : j.1 - 1 < i.1 := hi
        rcases eq_or_lt_of_le (by omega : j.1 ≤ i.1) with heq | hgt'
        · have hij : i = j := Fin.ext heq.symm
          subst hij; exact hδj_false
        · exact hgt i hgt'
      · simp only [bitInv, hδj', ↓reduceIte, hlt_m, j']
        ext; simp; omega
    · have hinv_eq : bitInv δ j = j := by simp [bitInv, h1, h3]
      rw [hinv_eq]
      exact ⟨⟨hlt, hgt⟩, hinv_eq⟩

lemma bitInv_eq_self_iff {m : ℕ} (δ : Fin (m + 1) → Bool) {j : Fin (m + 1)}
    (hj : ∀ s : Fin m, δ (j.succAbove s) = altBit true s.1) :
    bitInv δ j = j ↔
      (j = Fin.last m ∧ ∀ i : Fin (m + 1), δ i = altBit true i.1) ∨
      (j = 0 ∧ ∀ i : Fin (m + 1), δ i = altBit false i.1) := by
  rw [succAbove_altBit_iff] at hj
  rcases hj with ⟨hlt, hgt⟩
  by_cases h1 : δ j = altBit true j.1
  · by_cases h2 : j.1 + 1 < m + 1
    · have hinv_eq : bitInv δ j = ⟨j.1 + 1, h2⟩ := by simp [bitInv, h1, h2]
      rw [hinv_eq]
      constructor
      · intro heq
        have := congr_arg Fin.val heq
        simp at this
      · rintro (⟨rfl, _⟩ | ⟨rfl, hfalse⟩)
        · simp at h2
        · exfalso; exact altBit_true_ne_false 0 (h1.symm.trans (hfalse 0))
    · have hinv_eq : bitInv δ j = j := by simp [bitInv, h1, h2]
      rw [hinv_eq]
      have hj_last : j = Fin.last m := by ext; simp; omega
      subst hj_last
      have hall : ∀ i : Fin (m + 1), δ i = altBit true i.1 := by
        intro i
        rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt'
        · exact h1
        · exact hlt i hlt'
      simp [hall]
  · by_cases h3 : 0 < j.1
    · have hinv_eq : bitInv δ j = ⟨j.1 - 1, by omega⟩ := by simp [bitInv, h1, h3]
      rw [hinv_eq]
      constructor
      · intro heq
        have := congr_arg Fin.val heq
        simp at this
        omega
      · rintro (⟨rfl, htrue⟩ | ⟨rfl, _⟩)
        · exfalso; exact h1 (htrue (Fin.last m))
        · simp at h3
    · have hinv_eq : bitInv δ j = j := by simp [bitInv, h1, h3]
      rw [hinv_eq]
      have hj_zero : j = 0 := by ext; simp only [Fin.val_zero]; omega
      subst hj_zero
      have hδ0_false : δ 0 = altBit false 0 := eq_altBit_false_of_ne_true h1
      have hall : ∀ i : Fin (m + 1), δ i = altBit false i.1 := by
        intro i
        rcases eq_or_lt_of_le (Nat.zero_le i.1) with heq | hgt'
        · have hi0 : i = 0 := Fin.ext heq.symm
          subst hi0; exact hδ0_false
        · exact hgt i hgt'
      simp [hall]

lemma card_succAbove_altBit_mod_two {m : ℕ} (δ : Fin (m + 1) → Bool) :
    #(univ.filter (fun j : Fin (m + 1) ↦ ∀ s : Fin m, δ (j.succAbove s) = altBit true s.1)) % 2 =
      if (∀ i : Fin (m + 1), δ i = altBit true i.1) ∨ (∀ i : Fin (m + 1), δ i = altBit false i.1)
      then 1 else 0 := by
  let S := univ.filter (fun j : Fin (m + 1) ↦ ∀ s : Fin m, δ (j.succAbove s) = altBit true s.1)
  have hmem : ∀ j ∈ S, bitInv δ j ∈ S := by
    intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨mem_univ _, (bitInv_mem_and_inv δ hj.2).1⟩
  have hinv : ∀ j ∈ S, bitInv δ (bitInv δ j) = j := by
    intro j hj
    rw [mem_filter] at hj
    exact (bitInv_mem_and_inv δ hj.2).2
  rw [← card_filter_fixed_mod_two S (bitInv δ) hmem hinv]
  by_cases htrue : ∀ i : Fin (m + 1), δ i = altBit true i.1
  · have hfalse : ¬ ∀ i : Fin (m + 1), δ i = altBit false i.1 := by
      intro hf
      exact altBit_true_ne_false 0 ((htrue 0).symm.trans (hf 0))
    have hfilt : S.filter (fun j ↦ bitInv δ j = j) = {Fin.last m} := by
      ext j
      simp only [S, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hj, hfix⟩
        rcases (bitInv_eq_self_iff δ hj).mp hfix with ⟨rfl, _⟩ | ⟨_, hf⟩
        · rfl
        · exact absurd hf hfalse
      · rintro rfl
        have hj : ∀ s : Fin m, δ ((Fin.last m).succAbove s) = altBit true s.1 := by
          intro s
          rw [Fin.succAbove_last, htrue s.castSucc, Fin.val_castSucc]
        exact ⟨hj, (bitInv_eq_self_iff δ hj).mpr (Or.inl ⟨rfl, htrue⟩)⟩
    rw [hfilt, if_pos (Or.inl htrue)]
    rfl
  · by_cases hfalse : ∀ i : Fin (m + 1), δ i = altBit false i.1
    · have hfilt : S.filter (fun j ↦ bitInv δ j = j) = {0} := by
        ext j
        simp only [S, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨hj, hfix⟩
          rcases (bitInv_eq_self_iff δ hj).mp hfix with ⟨_, ht⟩ | ⟨rfl, _⟩
          · exact absurd ht htrue
          · rfl
        · rintro rfl
          have hj : ∀ s : Fin m, δ ((0 : Fin (m + 1)).succAbove s) = altBit true s.1 := by
            intro s
            rw [Fin.succAbove_zero, hfalse s.succ, Fin.val_succ, altBit_succ, ← altBit_not]
            rfl
          exact ⟨hj, (bitInv_eq_self_iff δ hj).mpr (Or.inr ⟨rfl, hfalse⟩)⟩
      rw [hfilt, if_pos (Or.inr hfalse)]
      rfl
    · have hfilt : S.filter (fun j ↦ bitInv δ j = j) = ∅ := by
        ext j
        simp only [S, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hj hfix
        rcases (bitInv_eq_self_iff δ hj).mp hfix with ⟨_, ht⟩ | ⟨_, hf⟩
        · exact htrue ht
        · exact hfalse hf
      have hor : ¬ ((∀ i : Fin (m + 1), δ i = altBit true i.1) ∨
          (∀ i : Fin (m + 1), δ i = altBit false i.1)) := by tauto
      rw [hfilt, if_neg hor]
      rfl

/-- A tuple of `m` vertices `v : Fin m → V` is `b`-alternating if its colors can be sorted in
strictly increasing order with signs alternating starting at `b`. -/
def isAlt {V : Type*} {m k : ℕ} (c : V → Fin k) (sgn : V → Bool) (b : Bool) (v : Fin m → V) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), StrictMono (fun s : Fin m ↦ c (v (σ s))) ∧
    ∀ s : Fin m, sgn (v (σ s)) = altBit b s.1

lemma isAlt_congr {V₁ V₂ : Type*} {m k : ℕ} (c₁ : V₁ → Fin k) (sgn₁ : V₁ → Bool)
    (c₂ : V₂ → Fin k) (sgn₂ : V₂ → Bool) (b : Bool) (v₁ : Fin m → V₁) (v₂ : Fin m → V₂)
    (hc : ∀ s, c₁ (v₁ s) = c₂ (v₂ s)) (hsgn : ∀ s, sgn₁ (v₁ s) = sgn₂ (v₂ s)) :
    isAlt c₁ sgn₁ b v₁ ↔ isAlt c₂ sgn₂ b v₂ := by
  simp only [isAlt, hc, hsgn]

lemma isAlt_comp_perm {V : Type*} {m k : ℕ} (c : V → Fin k) (sgn : V → Bool) (b : Bool)
    (v : Fin m → V) (τ : Equiv.Perm (Fin m)) :
    isAlt c sgn b (v ∘ τ) ↔ isAlt c sgn b v := by
  constructor
  · rintro ⟨σ, hmono, hsgn⟩
    exact ⟨σ.trans τ, hmono, hsgn⟩
  · rintro ⟨σ, hmono, hsgn⟩
    exact ⟨σ.trans τ.symm, by simpa using hmono, by simpa using hsgn⟩

lemma not_isAlt_of_color_eq {V : Type*} {m k : ℕ} (c : V → Fin k) (sgn : V → Bool) (b : Bool)
    (v : Fin m → V) {i j : Fin m} (hij : i ≠ j) (hc : c (v i) = c (v j)) :
    ¬ isAlt c sgn b v := by
  rintro ⟨σ, hmono, _⟩
  have hinj : Function.Injective (fun s : Fin m ↦ c (v (σ s))) := hmono.injective
  have heq : σ.symm i = σ.symm j := by
    apply hinj
    simp [hc]
  exact hij (σ.symm.injective heq)

lemma not_isAlt_top_dim {V : Type*} {k : ℕ} (c : V → Fin k) (sgn : V → Bool) (b : Bool)
    (v : Fin (k + 1) → V) :
    ¬ isAlt c sgn b v := by
  rintro ⟨σ, hmono, _⟩
  have hle := Fintype.card_le_of_injective (fun s : Fin (k + 1) ↦ c (v (σ s))) hmono.injective
  simp only [Fintype.card_fin] at hle
  omega

lemma isAlt_iff_of_strictMono {V : Type*} {m k : ℕ} (c : V → Fin k) (sgn : V → Bool) (b : Bool)
    (v : Fin m → V) (σ : Equiv.Perm (Fin m)) (hmono : StrictMono (fun s : Fin m ↦ c (v (σ s)))) :
    isAlt c sgn b v ↔ ∀ s : Fin m, sgn (v (σ s)) = altBit b s.1 := by
  constructor
  · rintro ⟨τ, hmono_τ, hsgn_τ⟩
    have heq : (c ∘ v) ∘ ⇑τ = (c ∘ v) ∘ ⇑σ :=
      Tuple.unique_monotone hmono_τ.monotone hmono.monotone
    intro s
    have hs : c (v (τ s)) = c (v (σ s)) := congr_fun heq s
    have hs' : c (v (σ (σ.symm (τ s)))) = c (v (σ s)) := by simpa using hs
    have h1 : σ.symm (τ s) = s := hmono.injective hs'
    have h2 : τ s = σ s := by simpa using congr_arg σ h1
    rw [← h2]
    exact hsgn_τ s
  · intro hsgn
    exact ⟨σ, hmono, hsgn⟩

noncomputable def permOfRangeEq {m : ℕ} (f g : Fin m → Fin (m + 1))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hrange : Set.range g = Set.range f) : Equiv.Perm (Fin m) :=
  (Equiv.ofInjective g hg).trans ((Equiv.setCongr hrange).trans (Equiv.ofInjective f hf).symm)

lemma comp_permOfRangeEq {m : ℕ} (f g : Fin m → Fin (m + 1))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hrange : Set.range g = Set.range f) :
    f ∘ ⇑(permOfRangeEq f g hf hg hrange) = g :=
  funext fun _ ↦ Equiv.apply_ofInjective_symm hf _

lemma range_perm_comp_succAbove {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    Set.range (⇑σ ∘ j.succAbove) = Set.range (σ j).succAbove := by
  rw [Set.range_comp, Fin.range_succAbove, Fin.range_succAbove]
  ext x
  simp [σ.symm_apply_eq]

lemma isAlt_succAbove_perm_iff {V : Type*} {m k : ℕ} (c : V → Fin k) (sgn : V → Bool) (b : Bool)
    (v : Fin (m + 1) → V) (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    isAlt c sgn b (v ∘ (σ j).succAbove) ↔ isAlt c sgn b (v ∘ ⇑σ ∘ j.succAbove) := by
  let f := (σ j).succAbove
  let g := ⇑σ ∘ j.succAbove
  have hf : Function.Injective f := Fin.succAbove_right_injective
  have hg : Function.Injective g := σ.injective.comp Fin.succAbove_right_injective
  have hrange : Set.range g = Set.range f := range_perm_comp_succAbove σ j
  let π := permOfRangeEq f g hf hg hrange
  have hcomp : f ∘ ⇑π = g := comp_permOfRangeEq f g hf hg hrange
  rw [← isAlt_comp_perm c sgn b (v ∘ f) π]
  have hassoc : (v ∘ f) ∘ ⇑π = v ∘ g := by change v ∘ (f ∘ ⇑π) = v ∘ g; rw [hcomp]
  rw [hassoc]

lemma isAlt_succAbove_swap_iff {V : Type*} {m k : ℕ} (c : V → Fin k) (sgn : V → Bool) (b : Bool)
    (v : Fin (m + 1) → V) {i₀ j₀ : Fin (m + 1)}
    (hc : c (v i₀) = c (v j₀)) (hsgn : sgn (v i₀) = sgn (v j₀)) :
    isAlt c sgn b (v ∘ i₀.succAbove) ↔ isAlt c sgn b (v ∘ j₀.succAbove) := by
  have h1 := isAlt_succAbove_perm_iff c sgn b v (Equiv.swap i₀ j₀) i₀
  rw [Equiv.swap_apply_left] at h1
  rw [h1]
  refine isAlt_congr c sgn c sgn b _ _ (fun s ↦ ?_) (fun s ↦ ?_)
  · simp only [Function.comp_apply]
    by_cases h2 : i₀.succAbove s = i₀
    · rw [h2, Equiv.swap_apply_left, hc]
    · by_cases h3 : i₀.succAbove s = j₀
      · rw [h3, Equiv.swap_apply_right, hc]
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
  · simp only [Function.comp_apply]
    by_cases h2 : i₀.succAbove s = i₀
    · rw [h2, Equiv.swap_apply_left, hsgn]
    · by_cases h3 : i₀.succAbove s = j₀
      · rw [h3, Equiv.swap_apply_right, hsgn]
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]

open Classical in
/-- **Simplex Facet Parity Lemma**:
For any `(m + 1)`-vertex simplex `v : Fin (m + 1) → V` without complementary edges, the number of
`true`-alternating `m`-vertex facets of `v` is odd (`% 2 = 1`) if and only if `v` itself is
`true`-alternating or `false`-alternating of order `m + 1`. -/
theorem card_isAlt_facets_mod_two {V : Type*} {m k : ℕ} (c : V → Fin k) (sgn : V → Bool)
    (v : Fin (m + 1) → V) (hnocomp : ∀ i j, c (v i) = c (v j) → sgn (v i) = sgn (v j)) :
    #(univ.filter (fun r : Fin (m + 1) ↦ isAlt c sgn true (v ∘ r.succAbove))) % 2 =
      if isAlt c sgn true v ∨ isAlt c sgn false v then 1 else 0 := by
  by_cases hinj : Function.Injective (c ∘ v)
  · let σ := Tuple.sort (c ∘ v)
    have hmono : StrictMono (fun s : Fin (m + 1) ↦ c (v (σ s))) :=
      (Tuple.monotone_sort (c ∘ v)).strictMono_of_injective (hinj.comp σ.injective)
    let δ : Fin (m + 1) → Bool := fun i ↦ sgn (v (σ i))
    have hbij : #(univ.filter (fun j : Fin (m + 1) ↦ ∀ s : Fin m, δ (j.succAbove s) = altBit true s.1)) =
        #(univ.filter (fun r : Fin (m + 1) ↦ isAlt c sgn true (v ∘ r.succAbove))) := by
      refine card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h) (fun r hr ↦ ?_)
      · rw [mem_filter] at hj ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [isAlt_succAbove_perm_iff]
        have hmono_j : StrictMono (fun s : Fin m ↦ c ((v ∘ ⇑σ ∘ j.succAbove) (Equiv.refl (Fin m) s))) :=
          hmono.comp (Fin.strictMono_succAbove j)
        exact (isAlt_iff_of_strictMono c sgn true (v ∘ ⇑σ ∘ j.succAbove) (Equiv.refl (Fin m)) hmono_j).mpr hj.2
      · rw [mem_filter] at hr
        refine ⟨σ.symm r, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.apply_symm_apply r⟩
        have hr' : isAlt c sgn true (v ∘ (σ (σ.symm r)).succAbove) := by
          simpa [σ.apply_symm_apply r] using hr.2
        rw [isAlt_succAbove_perm_iff] at hr'
        have hmono_j : StrictMono (fun s : Fin m ↦ c ((v ∘ ⇑σ ∘ (σ.symm r).succAbove) (Equiv.refl (Fin m) s))) :=
          hmono.comp (Fin.strictMono_succAbove (σ.symm r))
        exact (isAlt_iff_of_strictMono c sgn true (v ∘ ⇑σ ∘ (σ.symm r).succAbove) (Equiv.refl (Fin m)) hmono_j).mp hr'
    rw [← hbij, card_succAbove_altBit_mod_two δ]
    have hiff_true : (∀ i : Fin (m + 1), δ i = altBit true i.1) ↔ isAlt c sgn true v :=
      (isAlt_iff_of_strictMono c sgn true v σ hmono).symm
    have hiff_false : (∀ i : Fin (m + 1), δ i = altBit false i.1) ↔ isAlt c sgn false v :=
      (isAlt_iff_of_strictMono c sgn false v σ hmono).symm
    simp only [hiff_true, hiff_false]
  · simp only [Function.Injective] at hinj
    push Not at hinj
    rcases hinj with ⟨i₀, j₀, hcij, hij⟩
    have hcij' : c (v i₀) = c (v j₀) := hcij
    have hsgnij : sgn (v i₀) = sgn (v j₀) := hnocomp i₀ j₀ hcij'
    have hnot_true : ¬ isAlt c sgn true v := not_isAlt_of_color_eq c sgn true v hij hcij'
    have hnot_false : ¬ isAlt c sgn false v := not_isAlt_of_color_eq c sgn false v hij hcij'
    rw [if_neg (by tauto)]
    have hother : ∀ r : Fin (m + 1), r ≠ i₀ → r ≠ j₀ → ¬ isAlt c sgn true (v ∘ r.succAbove) := by
      intro r hri hrj
      have hi_mem : i₀ ∈ Set.range r.succAbove := by rw [Fin.range_succAbove]; exact hri.symm
      have hj_mem : j₀ ∈ Set.range r.succAbove := by rw [Fin.range_succAbove]; exact hrj.symm
      rcases hi_mem with ⟨si, hsi⟩
      rcases hj_mem with ⟨sj, hsj⟩
      have hsij : si ≠ sj := by
        intro heq; subst heq; exact hij (hsi.symm.trans hsj)
      refine not_isAlt_of_color_eq c sgn true (v ∘ r.succAbove) hsij ?_
      simp [Function.comp_apply, hsi, hsj, hcij']
    by_cases hi₀ : isAlt c sgn true (v ∘ i₀.succAbove)
    · have hj₀ : isAlt c sgn true (v ∘ j₀.succAbove) :=
        (isAlt_succAbove_swap_iff c sgn true v hcij' hsgnij).mp hi₀
      have hfilt : univ.filter (fun r : Fin (m + 1) ↦ isAlt c sgn true (v ∘ r.succAbove)) = {i₀, j₀} := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hr
          by_contra hnot
          push Not at hnot
          exact hother r hnot.1 hnot.2 hr
        · rintro (rfl | rfl)
          · exact hi₀
          · exact hj₀
      rw [hfilt, card_pair hij]
    · have hj₀ : ¬ isAlt c sgn true (v ∘ j₀.succAbove) := by
        rwa [← isAlt_succAbove_swap_iff c sgn true v hcij' hsgnij]
      have hfilt : univ.filter (fun r : Fin (m + 1) ↦ isAlt c sgn true (v ∘ r.succAbove)) = ∅ := by
        ext r
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hr
        by_cases h1 : r = i₀
        · subst h1; exact hi₀ hr
        · by_cases h2 : r = j₀
          · subst h2; exact hj₀ hr
          · exact hother r h1 h2 hr
      rw [hfilt, card_empty]

/-
## Section 2: Kuhn Triangulation and Boundary Parity Induction
-/

/-- Cyclic shift `r ↦ r - 1 mod (m + 1)` on `Fin (m + 1)`. -/
def cycRight (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun r := if h : r.1 = 0 then Fin.last m else ⟨r.1 - 1, by omega⟩
  invFun r := if h : r.1 = m then 0 else ⟨r.1 + 1, by omega⟩
  left_inv r := by
    ext
    dsimp only
    by_cases h0 : r.1 = 0
    · simp [h0]
    · have h1 : r.1 - 1 ≠ m := by omega
      simp [h0, h1]
      omega
  right_inv r := by
    ext
    dsimp only
    by_cases hm : r.1 = m <;> simp [hm]

@[simp]
lemma cycRight_zero (m : ℕ) : cycRight m 0 = Fin.last m := by
  simp [cycRight]

lemma cycRight_of_ne_zero {m : ℕ} {r : Fin (m + 1)} (hr : r.1 ≠ 0) :
    cycRight m r = ⟨r.1 - 1, by omega⟩ := by
  change (if h : r.1 = 0 then Fin.last m else ⟨r.1 - 1, by omega⟩) = _
  rw [dif_neg hr]

@[simp]
lemma cycRight_symm_last (m : ℕ) : (cycRight m).symm (Fin.last m) = 0 := by
  simp [cycRight]

lemma cycRight_symm_of_ne_last {m : ℕ} {r : Fin (m + 1)} (hr : r.1 ≠ m) :
    (cycRight m).symm r = ⟨r.1 + 1, by omega⟩ := by
  change (if h : r.1 = m then (0 : Fin (m + 1)) else ⟨r.1 + 1, by omega⟩) = _
  rw [dif_neg hr]

/-- Lift a permutation of `Fin m` to `Fin (m + 1)` fixing `Fin.last m`. -/
def liftPermBot {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.viaFintypeEmbedding τ Fin.castSuccEmb

/-- Lift a permutation of `Fin m` to `Fin (m + 1)` sending `0` to `Fin.last m`. -/
def liftPermTop {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  (cycRight m).trans (liftPermBot τ)

@[simp]
lemma liftPermBot_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPermBot τ i.castSucc = (τ i).castSucc :=
  Equiv.Perm.viaFintypeEmbedding_apply_image τ Fin.castSuccEmb i

@[simp]
lemma liftPermBot_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    liftPermBot τ (Fin.last m) = Fin.last m := by
  refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ Fin.castSuccEmb ?_
  rintro ⟨i, hi⟩
  exact Fin.ne_of_lt i.castSucc_lt_last hi

@[simp]
lemma liftPermBot_symm_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    (liftPermBot τ).symm i.castSucc = (τ.symm i).castSucc := by
  apply (liftPermBot τ).injective
  simp

@[simp]
lemma liftPermBot_symm_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    (liftPermBot τ).symm (Fin.last m) = Fin.last m := by
  apply (liftPermBot τ).injective
  simp

@[simp]
lemma liftPermTop_zero {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    liftPermTop τ 0 = Fin.last m := by
  simp [liftPermTop]

@[simp]
lemma liftPermTop_succ {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPermTop τ i.succ = (τ i).castSucc := by
  have h : cycRight m i.succ = i.castSucc := by
    rw [cycRight_of_ne_zero (by simp)]
    ext
    simp
  simp [liftPermTop, h]

@[simp]
lemma liftPermTop_symm_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    (liftPermTop τ).symm i.castSucc = (τ.symm i).succ := by
  apply (liftPermTop τ).injective
  simp

@[simp]
lemma liftPermTop_symm_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    (liftPermTop τ).symm (Fin.last m) = 0 := by
  apply (liftPermTop τ).injective
  simp

/-- Restrict a permutation of `Fin (m + 1)` fixing `Fin.last m` to `Fin m`. -/
def unliftPermBot {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h : π (Fin.last m) = Fin.last m) :
    Equiv.Perm (Fin m) where
  toFun j := (π j.castSucc).castPred
    (fun heq ↦ (Fin.ne_of_lt j.castSucc_lt_last) (π.injective (heq.trans h.symm)))
  invFun j := (π.symm j.castSucc).castPred
    (fun heq ↦ (Fin.ne_of_lt j.castSucc_lt_last) (by simpa [h] using congr_arg π heq))
  left_inv j := by simp
  right_inv j := by simp

lemma liftPermBot_unliftPermBot {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (h : π (Fin.last m) = Fin.last m) :
    liftPermBot (unliftPermBot π h) = π := by
  ext x
  refine Fin.lastCases ?_ (fun j ↦ ?_) x <;> simp [h, unliftPermBot]

lemma liftPermBot_injective {m : ℕ} : Function.Injective (@liftPermBot m) := by
  intro τ₁ τ₂ h
  ext1 j
  simpa using congr_arg (fun π ↦ π j.castSucc) h

lemma liftPermTop_injective {m : ℕ} : Function.Injective (@liftPermTop m) := by
  intro τ₁ τ₂ h
  apply liftPermBot_injective
  ext1 x
  simpa [liftPermTop] using congr_arg (fun π ↦ π ((cycRight m).symm x)) h

/-- A Kuhn `m`-simplex in `{0, ..., L}^m` consists of a base grid cell `b : Fin m → Fin L`
and a step permutation `π : Equiv.Perm (Fin m)`. -/
abbrev KuhnSimplex (m L : ℕ) := (Fin m → Fin L) × Equiv.Perm (Fin m)

/-- The `r`-th vertex (`r : Fin (m + 1)`) of a Kuhn `m`-simplex `S`. -/
def kuhnVert {m L : ℕ} (S : KuhnSimplex m L) (r : Fin (m + 1)) (i : Fin m) : ℕ :=
  (S.1 i).1 + if (S.2.symm i).1 < r.1 then 1 else 0

lemma kuhnVert_le {m L : ℕ} (S : KuhnSimplex m L) (r : Fin (m + 1)) (i : Fin m) :
    kuhnVert S r i ≤ L := by
  dsimp [kuhnVert]
  have := (S.1 i).2
  split_ifs <;> omega

/-- The `(m - 1)`-facet obtained by omitting vertex `p.2` of Kuhn simplex `p.1`. -/
def facetVert {m L : ℕ} (p : KuhnSimplex m L × Fin (m + 1)) : Fin m → Fin m → ℕ :=
  kuhnVert p.1 ∘ p.2.succAbove

/-- Involution pairing interior facets of the Kuhn triangulation of `{0, ..., L}^(m+1)` and fixing
boundary facets on `∂({0, ..., L}^(m+1))`. -/
def facetInv {m L : ℕ} [NeZero L] (p : KuhnSimplex (m + 1) L × Fin (m + 2)) :
    KuhnSimplex (m + 1) L × Fin (m + 2) :=
  let b := p.1.1
  let π := p.1.2
  let r := p.2
  if h0 : r.1 = 0 then
    let i₀ := π 0
    if hb : (b i₀).1 + 1 < L then
      ((Function.update b i₀ ⟨(b i₀).1 + 1, hb⟩, (cycRight m).symm.trans π), Fin.last (m + 1))
    else
      p
  else if hm : r.1 = m + 1 then
    let i₁ := π (Fin.last m)
    if hb : 0 < (b i₁).1 then
      ((Function.update b i₁ ⟨(b i₁).1 - 1, by omega⟩, (cycRight m).trans π), 0)
    else
      p
  else
    let a : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
    let b_next : Fin (m + 1) := ⟨r.1, by omega⟩
    ((b, (Equiv.swap a b_next).trans π), r)

lemma facetVert_facetInv {m L : ℕ} [NeZero L] (p : KuhnSimplex (m + 1) L × Fin (m + 2)) :
    facetVert (facetInv p) = facetVert p := by
  rcases p with ⟨⟨b, π⟩, r⟩
  ext s i
  by_cases h0 : r.1 = 0
  · have hr0 : r = 0 := Fin.ext h0
    subst hr0
    by_cases hb : (b (π 0)).1 + 1 < L
    · have hinv : facetInv ((b, π), 0) =
        ((Function.update b (π 0) ⟨(b (π 0)).1 + 1, hb⟩, (cycRight m).symm.trans π), Fin.last (m + 1)) := by
        simp [facetInv, hb]
      rw [hinv]
      simp only [facetVert, Function.comp_apply, kuhnVert, Fin.succAbove_last, Fin.succAbove_zero,
        Equiv.symm_trans_apply, Equiv.symm_symm, Fin.val_castSucc, Fin.val_succ]
      by_cases hi : i = π 0
      · subst hi
        simp only [Function.update_self, Equiv.symm_apply_apply, cycRight_zero, Fin.val_last, Fin.val_zero]
        have hs1 : ¬ (m < s.1) := by omega
        have hs2 : 0 < s.1 + 1 := by omega
        simp [hs1, hs2]
      · have hne : π.symm i ≠ 0 := fun h ↦ hi (by simpa using congr_arg π h)
        have hne_val : (π.symm i).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp only [Function.update_of_ne hi, cycRight_of_ne_zero hne_val]
        have hiff : ((π.symm i).1 - 1 < s.1) ↔ ((π.symm i).1 < s.1 + 1) := by omega
        by_cases hcond : (π.symm i).1 < s.1 + 1
        · rw [if_pos (hiff.mpr hcond), if_pos hcond]
        · rw [if_neg (mt hiff.mp hcond), if_neg hcond]
    · have hinv : facetInv ((b, π), 0) = ((b, π), 0) := by simp [facetInv, hb]
      rw [hinv]
  · by_cases hm : r.1 = m + 1
    · have hrm : r = Fin.last (m + 1) := Fin.ext hm
      subst hrm
      by_cases hb : 0 < (b (π (Fin.last m))).1
      · have hinv : facetInv ((b, π), Fin.last (m + 1)) =
          ((Function.update b (π (Fin.last m)) ⟨(b (π (Fin.last m))).1 - 1, by omega⟩,
            (cycRight m).trans π), 0) := by
          simp [facetInv, hb]
        rw [hinv]
        simp only [facetVert, Function.comp_apply, kuhnVert, Fin.succAbove_zero, Fin.succAbove_last,
          Equiv.symm_trans_apply, Fin.val_succ, Fin.val_castSucc]
        by_cases hi : i = π (Fin.last m)
        · subst hi
          simp only [Function.update_self, Equiv.symm_apply_apply, cycRight_symm_last, Fin.val_zero, Fin.val_last]
          have hs1 : 0 < s.1 + 1 := by omega
          have hs2 : ¬ (m < s.1) := by omega
          simp [hs1, hs2]
          omega
        · have hne : π.symm i ≠ Fin.last m := fun h ↦ hi (by simpa using congr_arg π h)
          have hne_val : (π.symm i).1 ≠ m := fun h ↦ hne (Fin.ext h)
          simp only [Function.update_of_ne hi, cycRight_symm_of_ne_last hne_val]
          have hiff : ((π.symm i).1 + 1 < s.1 + 1) ↔ ((π.symm i).1 < s.1) := by omega
          by_cases hcond : (π.symm i).1 < s.1
          · rw [if_pos (hiff.mpr hcond), if_pos hcond]
          · rw [if_neg (mt hiff.mp hcond), if_neg hcond]
      · have hinv : facetInv ((b, π), Fin.last (m + 1)) = ((b, π), Fin.last (m + 1)) := by
          simp [facetInv, hb]
        rw [hinv]
    · set a : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
      set b_next : Fin (m + 1) := ⟨r.1, by omega⟩
      have hinv : facetInv ((b, π), r) = ((b, (Equiv.swap a b_next).trans π), r) := by
        simp [facetInv, h0, hm, a, b_next]
      rw [hinv]
      dsimp only [facetVert, Function.comp_apply, kuhnVert]
      simp only [Equiv.symm_trans_apply, Equiv.symm_swap]
      have hiff : ((Equiv.swap a b_next (π.symm i)).1 < (r.succAbove s).1) ↔
          ((π.symm i).1 < (r.succAbove s).1) := by
        have hrs_ne : (r.succAbove s).1 ≠ r.1 := by
          have := Fin.succAbove_ne r s
          omega
        by_cases h1 : π.symm i = a
        · rw [h1, Equiv.swap_apply_left]
          simp only [a, b_next]
          omega
        · by_cases h2 : π.symm i = b_next
          · rw [h2, Equiv.swap_apply_right]
            simp only [a, b_next]
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [hiff]

lemma facetInv_facetInv {m L : ℕ} [NeZero L] (p : KuhnSimplex (m + 1) L × Fin (m + 2)) :
    facetInv (facetInv p) = p := by
  rcases p with ⟨⟨b, π⟩, r⟩
  by_cases h0 : r.1 = 0
  · by_cases hb : (b (π 0)).1 + 1 < L
    · have h1 : facetInv ((b, π), r) =
        ((Function.update b (π 0) ⟨(b (π 0)).1 + 1, hb⟩, (cycRight m).symm.trans π), Fin.last (m + 1)) := by
        simp [facetInv, h0, hb]
      rw [h1]
      have hcyc : ((cycRight m).symm.trans π) (Fin.last m) = π 0 := by simp
      have hpos : 0 < (Function.update b (π 0) ⟨(b (π 0)).1 + 1, hb⟩ (((cycRight m).symm.trans π) (Fin.last m))).1 := by
        rw [hcyc, Function.update_self]
        exact Nat.succ_pos _
      dsimp only [facetInv]
      rw [dif_neg (by simp), dif_pos (by simp), dif_pos hpos]
      ext1
      · ext1
        · simp [hcyc]
        · ext x; simp
      · exact (Fin.ext h0).symm
    · have h1 : facetInv ((b, π), r) = ((b, π), r) := by simp [facetInv, h0, hb]
      rw [h1, h1]
  · by_cases hm : r.1 = m + 1
    · by_cases hb : 0 < (b (π (Fin.last m))).1
      · have h1 : facetInv ((b, π), r) =
          ((Function.update b (π (Fin.last m)) ⟨(b (π (Fin.last m))).1 - 1, by omega⟩,
            (cycRight m).trans π), 0) := by
          simp [facetInv, hm, hb]
        rw [h1]
        have hcyc : ((cycRight m).trans π) 0 = π (Fin.last m) := by simp
        have hlt : (Function.update b (π (Fin.last m)) ⟨(b (π (Fin.last m))).1 - 1, by omega⟩
            (((cycRight m).trans π) 0)).1 + 1 < L := by
          rw [hcyc, Function.update_self]
          dsimp only
          have := (b (π (Fin.last m))).2
          omega
        dsimp only [facetInv]
        have hzero : (0 : Fin (m + 2)).1 = 0 := rfl
        rw [dif_pos hzero, dif_pos hlt]
        ext1
        · ext1
          · simp only [hcyc, Function.update_idem]
            ext j
            by_cases hj : j = π (Fin.last m)
            · subst hj; simp; omega
            · simp [hj]
          · ext x; simp
        · exact (Fin.ext hm).symm
      · have h1 : facetInv ((b, π), r) = ((b, π), r) := by simp [facetInv, hm, hb]
        rw [h1, h1]
    · set a : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
      set b_next : Fin (m + 1) := ⟨r.1, by omega⟩
      have h1 : facetInv ((b, π), r) = ((b, (Equiv.swap a b_next).trans π), r) := by
        simp [facetInv, h0, hm, a, b_next]
      rw [h1]
      dsimp only [facetInv]
      rw [dif_neg h0, dif_neg hm]
      ext1
      · ext1
        · rfl
        · ext x; simp [a, b_next]
      · rfl

lemma facetInv_eq_self_iff {m L : ℕ} [NeZero L] (p : KuhnSimplex (m + 1) L × Fin (m + 2)) :
    facetInv p = p ↔
      (p.2 = 0 ∧ (p.1.1 (p.1.2 0)).1 = L - 1) ∨
      (p.2 = Fin.last (m + 1) ∧ (p.1.1 (p.1.2 (Fin.last m))).1 = 0) := by
  rcases p with ⟨⟨b, π⟩, r⟩
  have hL : 0 < L := NeZero.pos L
  by_cases h0 : r.1 = 0
  · have hr0 : r = 0 := Fin.ext h0
    subst hr0
    by_cases hb : (b (π 0)).1 + 1 < L
    · have hne : facetInv ((b, π), 0) ≠ ((b, π), 0) := by
        intro heq
        have := congr_arg Prod.snd heq
        simp [facetInv, hb] at this
      have hnot : ¬ (((0 : Fin (m + 2)) = 0 ∧ (b (π 0)).1 = L - 1) ∨
          ((0 : Fin (m + 2)) = Fin.last (m + 1) ∧ (b (π (Fin.last m))).1 = 0)) := by
        rintro (⟨_, h1⟩ | ⟨h2, _⟩)
        · omega
        · have := congr_arg Fin.val h2
          simp at this
      exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h hnot⟩
    · have heq : facetInv ((b, π), 0) = ((b, π), 0) := by simp [facetInv, hb]
      have hval : (b (π 0)).1 = L - 1 := by
        have := (b (π 0)).2
        omega
      exact ⟨fun _ ↦ Or.inl ⟨rfl, hval⟩, fun _ ↦ heq⟩
  · by_cases hm : r.1 = m + 1
    · have hrm : r = Fin.last (m + 1) := Fin.ext hm
      subst hrm
      by_cases hb : 0 < (b (π (Fin.last m))).1
      · have hne : facetInv ((b, π), Fin.last (m + 1)) ≠ ((b, π), Fin.last (m + 1)) := by
          intro heq
          have := congr_arg Prod.snd heq
          simp [facetInv, hb] at this
        have hnot : ¬ ((Fin.last (m + 1) = (0 : Fin (m + 2)) ∧ (b (π 0)).1 = L - 1) ∨
            (Fin.last (m + 1) = Fin.last (m + 1) ∧ (b (π (Fin.last m))).1 = 0)) := by
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · have := congr_arg Fin.val h1
            simp at this
          · omega
        exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h hnot⟩
      · have heq : facetInv ((b, π), Fin.last (m + 1)) = ((b, π), Fin.last (m + 1)) := by
          simp [facetInv, hb]
        have hval : (b (π (Fin.last m))).1 = 0 := by omega
        exact ⟨fun _ ↦ Or.inr ⟨rfl, hval⟩, fun _ ↦ heq⟩
    · set a : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
      set b_next : Fin (m + 1) := ⟨r.1, by omega⟩
      have hne : facetInv ((b, π), r) ≠ ((b, π), r) := by
        intro heq
        have hperm := congr_arg (fun q ↦ q.1.2 a) heq
        simp only [facetInv, h0, hm, ↓reduceDIte, Equiv.trans_apply] at hperm
        have hswap : Equiv.swap ⟨r.1 - 1, by omega⟩ ⟨r.1, by omega⟩ a = b_next := by
          change Equiv.swap a b_next a = b_next
          exact Equiv.swap_apply_left a b_next
        rw [hswap] at hperm
        have hab : b_next = a := π.injective hperm
        have : r.1 = r.1 - 1 := congr_arg Fin.val hab
        omega
      have hr0 : r ≠ 0 := fun h ↦ h0 (congr_arg Fin.val h)
      have hrm : r ≠ Fin.last (m + 1) := fun h ↦ hm (congr_arg Fin.val h)
      simp [hne, hr0, hrm]

lemma not_isAlt_facet_zero_of_ne_last {m L k : ℕ} [NeZero L]
    (c : (Fin (m + 1) → ℕ) → Fin k) (sgn : (Fin (m + 1) → ℕ) → Bool)
    (hside : ∀ v w : Fin (m + 1) → ℕ,
      (∃ j : Fin m, v j.castSucc = 0 ∨ v j.castSucc = L) →
      (∀ j : Fin m, v j.castSucc = w j.castSucc) → c v = c w)
    (S : KuhnSimplex (m + 1) L) (hb : (S.1 (S.2 0)).1 = L - 1) (hne : S.2 0 ≠ Fin.last m) :
    ¬ isAlt c sgn true (facetVert (S, 0)) := by
  obtain ⟨j₀, hj₀⟩ := Fin.exists_castSucc_eq.mpr hne
  let r_last := S.2.symm (Fin.last m)
  have hr_ne : r_last ≠ 0 := fun h ↦ hne (by simpa [r_last] using congr_arg S.2 h.symm)
  have hr_pos : 0 < r_last.1 := Nat.pos_of_ne_zero (fun h ↦ hr_ne (Fin.ext h))
  let s₁ : Fin (m + 1) := ⟨r_last.1 - 1, by omega⟩
  let s₂ : Fin (m + 1) := ⟨r_last.1, by omega⟩
  have hs_ne : s₁ ≠ s₂ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp [s₁, s₂] at hval
    omega
  refine not_isAlt_of_color_eq c sgn true (facetVert (S, 0)) hs_ne ?_
  refine hside (facetVert (S, 0) s₁) (facetVert (S, 0) s₂) ⟨j₀, Or.inr ?_⟩ (fun j ↦ ?_)
  · dsimp only [facetVert, Function.comp_apply, kuhnVert]
    rw [Fin.succAbove_zero, hj₀, Equiv.symm_apply_apply]
    have h0 : (0 : Fin (m + 1)).1 < s₁.succ.1 := by simp
    rw [if_pos h0, hb]
    have := NeZero.pos L
    omega
  · dsimp only [facetVert, Function.comp_apply, kuhnVert]
    rw [Fin.succAbove_zero]
    have hj_ne : S.2.symm j.castSucc ≠ r_last := by
      intro h
      have := S.2.symm.injective h
      exact (Fin.ne_of_lt j.castSucc_lt_last) this
    have hj_val : (S.2.symm j.castSucc).1 ≠ r_last.1 := fun h ↦ hj_ne (Fin.ext h)
    have hiff : ((S.2.symm j.castSucc).1 < s₁.succ.1) ↔ ((S.2.symm j.castSucc).1 < s₂.succ.1) := by
      simp only [Fin.val_succ, s₁, s₂]
      omega
    simp only [hiff]

lemma not_isAlt_facet_last_of_ne_last {m L k : ℕ}
    (c : (Fin (m + 1) → ℕ) → Fin k) (sgn : (Fin (m + 1) → ℕ) → Bool)
    (hside : ∀ v w : Fin (m + 1) → ℕ,
      (∃ j : Fin m, v j.castSucc = 0 ∨ v j.castSucc = L) →
      (∀ j : Fin m, v j.castSucc = w j.castSucc) → c v = c w)
    (S : KuhnSimplex (m + 1) L) (hb : (S.1 (S.2 (Fin.last m))).1 = 0)
    (hne : S.2 (Fin.last m) ≠ Fin.last m) :
    ¬ isAlt c sgn true (facetVert (S, Fin.last (m + 1))) := by
  obtain ⟨j₁, hj₁⟩ := Fin.exists_castSucc_eq.mpr hne
  let r_last := S.2.symm (Fin.last m)
  have hr_ne : r_last ≠ Fin.last m := fun h ↦ hne (by simpa [r_last] using congr_arg S.2 h.symm)
  have hr_lt : r_last.1 < m := by
    have := r_last.2
    have : r_last.1 ≠ m := fun h ↦ hr_ne (Fin.ext h)
    omega
  let s₁ : Fin (m + 1) := ⟨r_last.1, by omega⟩
  let s₂ : Fin (m + 1) := ⟨r_last.1 + 1, by omega⟩
  have hs_ne : s₁ ≠ s₂ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp [s₁, s₂] at hval
    omega
  refine not_isAlt_of_color_eq c sgn true (facetVert (S, Fin.last (m + 1))) hs_ne ?_
  refine hside (facetVert (S, Fin.last (m + 1)) s₁) (facetVert (S, Fin.last (m + 1)) s₂)
    ⟨j₁, Or.inl ?_⟩ (fun j ↦ ?_)
  · dsimp only [facetVert, Function.comp_apply, kuhnVert]
    rw [Fin.succAbove_last, hj₁, Equiv.symm_apply_apply]
    have hm : ¬ ((Fin.last m).1 < s₁.castSucc.1) := by simp [s₁]; omega
    rw [if_neg hm, hb]
  · dsimp only [facetVert, Function.comp_apply, kuhnVert]
    rw [Fin.succAbove_last]
    have hj_ne : S.2.symm j.castSucc ≠ r_last := by
      intro h
      have := S.2.symm.injective h
      exact (Fin.ne_of_lt j.castSucc_lt_last) this
    have hj_val : (S.2.symm j.castSucc).1 ≠ r_last.1 := fun h ↦ hj_ne (Fin.ext h)
    have hiff : ((S.2.symm j.castSucc).1 < s₁.castSucc.1) ↔
        ((S.2.symm j.castSucc).1 < s₂.castSucc.1) := by
      simp only [Fin.val_castSucc, s₁, s₂]
      omega
    simp only [hiff]

/-- Embed an `m`-dimensional Kuhn simplex `T` into the top face `w_m = L` of `{0, ..., L}^(m+1)`. -/
def embedTop {m L : ℕ} [NeZero L] (T : KuhnSimplex m L) : KuhnSimplex (m + 1) L × Fin (m + 2) :=
  ((Fin.snoc T.1 ⟨L - 1, Nat.sub_lt (NeZero.pos L) zero_lt_one⟩, liftPermTop T.2), 0)

/-- Embed an `m`-dimensional Kuhn simplex `T` into the bottom face `w_m = 0` of `{0, ..., L}^(m+1)`. -/
def embedBot {m L : ℕ} [NeZero L] (T : KuhnSimplex m L) : KuhnSimplex (m + 1) L × Fin (m + 2) :=
  ((Fin.snoc T.1 ⟨0, NeZero.pos L⟩, liftPermBot T.2), Fin.last (m + 1))

lemma embedTop_injective {m L : ℕ} [NeZero L] : Function.Injective (@embedTop m L _) := by
  rintro ⟨b₁, τ₁⟩ ⟨b₂, τ₂⟩ h
  have h1 := congr_arg (fun p ↦ p.1.1) h
  have h2 := congr_arg (fun p ↦ p.1.2) h
  ext1
  · ext1 j
    simpa [embedTop] using congr_fun h1 j.castSucc
  · exact liftPermTop_injective h2

lemma embedBot_injective {m L : ℕ} [NeZero L] : Function.Injective (@embedBot m L _) := by
  rintro ⟨b₁, τ₁⟩ ⟨b₂, τ₂⟩ h
  have h1 := congr_arg (fun p ↦ p.1.1) h
  have h2 := congr_arg (fun p ↦ p.1.2) h
  ext1
  · ext1 j
    simpa [embedBot] using congr_fun h1 j.castSucc
  · exact liftPermBot_injective h2

lemma facetVert_embedTop {m L : ℕ} [NeZero L] (T : KuhnSimplex m L) (s : Fin (m + 1)) :
    facetVert (embedTop T) s = Fin.snoc (kuhnVert T s) L := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [facetVert, embedTop, Function.comp_apply, kuhnVert, Fin.snoc_last,
      Fin.succAbove_zero, liftPermTop_symm_last, Fin.val_zero, Fin.val_succ]
    have h0 : 0 < s.1 + 1 := Nat.succ_pos _
    rw [if_pos h0]
    have := NeZero.pos L
    omega
  · simp only [facetVert, embedTop, Function.comp_apply, kuhnVert, Fin.snoc_castSucc,
      Fin.succAbove_zero, liftPermTop_symm_castSucc, Fin.val_succ, add_lt_add_iff_right]

lemma facetVert_embedBot {m L : ℕ} [NeZero L] (T : KuhnSimplex m L) (s : Fin (m + 1)) :
    facetVert (embedBot T) s = Fin.snoc (kuhnVert T s) 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [facetVert, embedBot, Function.comp_apply, kuhnVert, Fin.snoc_last,
      Fin.succAbove_last, liftPermBot_symm_last, Fin.val_last, Fin.val_castSucc]
    have hm : ¬ (m < s.1) := by omega
    simp [hm]
  · simp only [facetVert, embedBot, Function.comp_apply, kuhnVert, Fin.snoc_castSucc,
      Fin.succAbove_last, liftPermBot_symm_castSucc, Fin.val_castSucc]

open Classical in
/-- **Kuhn Triangulation Top/Bottom Boundary Parity Theorem**:
When `c` is independent of the last coordinate on all side faces `v j = 0 ∨ v j = L` (`j < m`),
all side-face boundary facets have duplicate colors and vanish, so the mod-2 parity of alternating
`(m + 1)`-simplices equals the sum of the `true`-alternating `m`-simplices on the top face `w_m = L`
and bottom face `w_m = 0`. -/
theorem card_isAlt_kuhn_mod_two {m L k : ℕ} [NeZero L]
    (c : (Fin (m + 1) → ℕ) → Fin k) (sgn : (Fin (m + 1) → ℕ) → Bool)
    (hnocomp : ∀ S : KuhnSimplex (m + 1) L, ∀ i j : Fin (m + 2),
      c (kuhnVert S i) = c (kuhnVert S j) → sgn (kuhnVert S i) = sgn (kuhnVert S j))
    (hside : ∀ v w : Fin (m + 1) → ℕ,
      (∃ j : Fin m, v j.castSucc = 0 ∨ v j.castSucc = L) →
      (∀ j : Fin m, v j.castSucc = w j.castSucc) → c v = c w) :
    #(univ.filter (fun S : KuhnSimplex (m + 1) L ↦
      isAlt c sgn true (kuhnVert S) ∨ isAlt c sgn false (kuhnVert S))) % 2 =
    (#(univ.filter (fun T : KuhnSimplex m L ↦
      isAlt (fun u ↦ c (Fin.snoc u L)) (fun u ↦ sgn (Fin.snoc u L)) true (kuhnVert T))) +
     #(univ.filter (fun T : KuhnSimplex m L ↦
      isAlt (fun u ↦ c (Fin.snoc u 0)) (fun u ↦ sgn (Fin.snoc u 0)) true (kuhnVert T)))) % 2 := by
  let F := univ.filter (fun p : KuhnSimplex (m + 1) L × Fin (m + 2) ↦ isAlt c sgn true (facetVert p))
  have hsum : #F % 2 = #(univ.filter (fun S : KuhnSimplex (m + 1) L ↦
      isAlt c sgn true (kuhnVert S) ∨ isAlt c sgn false (kuhnVert S))) % 2 := by
    have hcard_F : #F = ∑ S : KuhnSimplex (m + 1) L,
        #(univ.filter (fun r : Fin (m + 2) ↦ isAlt c sgn true (kuhnVert S ∘ r.succAbove))) := by
      change #(univ.filter (fun p : KuhnSimplex (m + 1) L × Fin (m + 2) ↦
        isAlt c sgn true (facetVert p))) = _
      simp only [card_filter]
      exact Fintype.sum_prod_type (fun p : KuhnSimplex (m + 1) L × Fin (m + 2) ↦
        if isAlt c sgn true (facetVert p) then 1 else 0)
    rw [hcard_F, sum_nat_mod]
    have hcongr : ∑ S : KuhnSimplex (m + 1) L,
        #(univ.filter (fun r : Fin (m + 2) ↦ isAlt c sgn true (kuhnVert S ∘ r.succAbove))) % 2 =
      ∑ S : KuhnSimplex (m + 1) L,
        if isAlt c sgn true (kuhnVert S) ∨ isAlt c sgn false (kuhnVert S) then 1 else 0 := by
      refine sum_congr rfl (fun S _ ↦ ?_)
      exact card_isAlt_facets_mod_two c sgn (kuhnVert S) (hnocomp S)
    rw [hcongr, ← card_filter]
  rw [← hsum]
  have hmem : ∀ p ∈ F, facetInv p ∈ F := by
    intro p hp
    rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [facetVert_facetInv]
    exact hp.2
  have hinv : ∀ p ∈ F, facetInv (facetInv p) = p := fun p _ ↦ facetInv_facetInv p
  rw [← card_filter_fixed_mod_two F facetInv hmem hinv]
  let A_top := univ.filter (fun T : KuhnSimplex m L ↦
    isAlt (fun u ↦ c (Fin.snoc u L)) (fun u ↦ sgn (Fin.snoc u L)) true (kuhnVert T))
  let A_bot := univ.filter (fun T : KuhnSimplex m L ↦
    isAlt (fun u ↦ c (Fin.snoc u 0)) (fun u ↦ sgn (Fin.snoc u 0)) true (kuhnVert T))
  have hdisj : Disjoint (A_top.image embedTop) (A_bot.image embedBot) := by
    rw [disjoint_iff_ne]
    rintro _ hp₁ _ hp₂ heq
    rcases mem_image.mp hp₁ with ⟨T₁, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨T₂, _, rfl⟩
    have := congr_arg (fun p ↦ p.2.1) heq
    simp [embedTop, embedBot] at this
  have hfix_eq : F.filter (fun p ↦ facetInv p = p) = A_top.image embedTop ∪ A_bot.image embedBot := by
    ext p
    simp only [F, A_top, A_bot, mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro ⟨halt, hfix⟩
      rcases p with ⟨⟨b, π⟩, r⟩
      rcases (facetInv_eq_self_iff ((b, π), r)).mp hfix with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · have hπ0 : π 0 = Fin.last m := by
          by_contra hne
          exact not_isAlt_facet_zero_of_ne_last c sgn hside (b, π) hb hne halt
        have hlast : ((cycRight m).symm.trans π) (Fin.last m) = Fin.last m := by
          simp [hπ0]
        let τ := unliftPermBot ((cycRight m).symm.trans π) hlast
        let b' : Fin m → Fin L := fun j ↦ b j.castSucc
        have hemb : embedTop (b', τ) = ((b, π), 0) := by
          ext1
          · ext1
            · ext1 i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp only [embedTop, Fin.snoc_last]
                ext
                dsimp
                rw [← hπ0, hb]
              · simp [embedTop, b']
            · dsimp only [embedTop, liftPermTop]
              rw [liftPermBot_unliftPermBot]
              ext x; simp
          · rfl
        left
        refine ⟨(b', τ), ?_, hemb⟩
        have halt' : isAlt c sgn true (facetVert (embedTop (b', τ))) := hemb.symm ▸ halt
        have hfn : facetVert (embedTop (b', τ)) = fun s ↦ Fin.snoc (kuhnVert (b', τ) s) L :=
          funext (facetVert_embedTop (b', τ))
        rw [hfn] at halt'
        exact halt'
      · have hπm : π (Fin.last m) = Fin.last m := by
          by_contra hne
          exact not_isAlt_facet_last_of_ne_last c sgn hside (b, π) hb hne halt
        let τ := unliftPermBot π hπm
        let b' : Fin m → Fin L := fun j ↦ b j.castSucc
        have hemb : embedBot (b', τ) = ((b, π), Fin.last (m + 1)) := by
          ext1
          · ext1
            · ext1 i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp only [embedBot, Fin.snoc_last]
                ext
                dsimp
                rw [← hπm, hb]
              · simp [embedBot, b']
            · dsimp only [embedBot]
              rw [liftPermBot_unliftPermBot]
          · rfl
        right
        refine ⟨(b', τ), ?_, hemb⟩
        have halt' : isAlt c sgn true (facetVert (embedBot (b', τ))) := hemb.symm ▸ halt
        have hfn : facetVert (embedBot (b', τ)) = fun s ↦ Fin.snoc (kuhnVert (b', τ) s) 0 :=
          funext (facetVert_embedBot (b', τ))
        rw [hfn] at halt'
        exact halt'
    · rintro (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
      · refine ⟨?_, ?_⟩
        · rw [funext (facetVert_embedTop T)]
          exact hT
        · rw [facetInv_eq_self_iff]
          left
          simp [embedTop]
      · refine ⟨?_, ?_⟩
        · rw [funext (facetVert_embedBot T)]
          exact hT
        · rw [facetInv_eq_self_iff]
          right
          simp [embedBot]
  rw [hfix_eq, card_union_of_disjoint hdisj,
    card_image_of_injective _ embedTop_injective,
    card_image_of_injective _ embedBot_injective]

/-- Antipodal involution on `KuhnSimplex m L` sending `kuhnVert T r` to
`fun j ↦ L - kuhnVert T (Fin.rev r) j`. -/
def antiSimplex {m L : ℕ} (T : KuhnSimplex m L) : KuhnSimplex m L :=
  (fun j ↦ ⟨L - 1 - (T.1 j).1, by have := (T.1 j).2; omega⟩,
   Fin.revPerm.trans T.2)

lemma antiSimplex_antiSimplex {m L : ℕ} (T : KuhnSimplex m L) :
    antiSimplex (antiSimplex T) = T := by
  rcases T with ⟨b, τ⟩
  ext1
  · ext1 j
    ext
    dsimp [antiSimplex]
    have := (b j).2
    omega
  · ext r
    simp [antiSimplex]

lemma kuhnVert_antiSimplex {m L : ℕ} (T : KuhnSimplex m L) (r : Fin (m + 1)) (j : Fin m) :
    kuhnVert (antiSimplex T) r.rev j = L - kuhnVert T r j := by
  rcases T with ⟨b, τ⟩
  dsimp only [kuhnVert, antiSimplex]
  simp only [Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
  have hbj := (b j).2
  have hτ := (τ.symm j).2
  have hr := r.2
  by_cases hlt : (τ.symm j).1 < r.1
  · have hnot : ¬ (m - ((τ.symm j).1 + 1) < m + 1 - (r.1 + 1)) := by omega
    rw [if_neg hnot, if_pos hlt]
    omega
  · have hpos : m - ((τ.symm j).1 + 1) < m + 1 - (r.1 + 1) := by omega
    rw [if_pos hpos, if_neg hlt]
    omega

lemma not_isAlt_true_and_false {V : Type*} {m k : ℕ} (c : V → Fin k) (sgn : V → Bool)
    (v : Fin (m + 1) → V) :
    ¬ (isAlt c sgn true v ∧ isAlt c sgn false v) := by
  rintro ⟨⟨σ, hmono, htrue⟩, hfalse⟩
  have hfalse' := (isAlt_iff_of_strictMono c sgn false v σ hmono).mp hfalse
  exact altBit_true_ne_false 0 ((htrue 0).symm.trans (hfalse' 0))

lemma isAlt_antiSimplex_iff {m L k : ℕ}
    (c : (Fin (m + 1) → ℕ) → Fin k) (sgn : (Fin (m + 1) → ℕ) → Bool)
    (hantip : ∀ u : Fin m → ℕ, (∀ j, u j ≤ L) →
      c (Fin.snoc u 0) = c (Fin.snoc (fun j ↦ L - u j) L) ∧
      sgn (Fin.snoc u 0) = !sgn (Fin.snoc (fun j ↦ L - u j) L))
    (T : KuhnSimplex m L) :
    isAlt (fun u ↦ c (Fin.snoc u 0)) (fun u ↦ sgn (Fin.snoc u 0)) true (kuhnVert (antiSimplex T)) ↔
    isAlt (fun u ↦ c (Fin.snoc u L)) (fun u ↦ sgn (Fin.snoc u L)) false (kuhnVert T) := by
  rw [← isAlt_comp_perm _ _ true (kuhnVert (antiSimplex T)) Fin.revPerm]
  have hle : ∀ r j, kuhnVert T r j ≤ L := kuhnVert_le T
  have hvert : ∀ r, kuhnVert (antiSimplex T) (Fin.revPerm r) = fun j ↦ L - kuhnVert T r j := by
    intro r
    ext j
    exact kuhnVert_antiSimplex T r j
  have hc : ∀ r, c (Fin.snoc (kuhnVert (antiSimplex T) (Fin.revPerm r)) 0) =
      c (Fin.snoc (kuhnVert T r) L) := by
    intro r
    rw [hvert r]
    have h1 := (hantip (fun j ↦ L - kuhnVert T r j) (fun j ↦ Nat.sub_le L _)).1
    have h2 : (fun j ↦ L - (L - kuhnVert T r j)) = kuhnVert T r := by
      ext j
      have := hle r j
      omega
    rw [h1, h2]
  have hsgn : ∀ r, sgn (Fin.snoc (kuhnVert (antiSimplex T) (Fin.revPerm r)) 0) =
      !sgn (Fin.snoc (kuhnVert T r) L) := by
    intro r
    rw [hvert r]
    have h1 := (hantip (fun j ↦ L - kuhnVert T r j) (fun j ↦ Nat.sub_le L _)).2
    have h2 : (fun j ↦ L - (L - kuhnVert T r j)) = kuhnVert T r := by
      ext j
      have := hle r j
      omega
    rw [h1, h2]
  simp only [isAlt, Function.comp_apply, hc, hsgn]
  refine exists_congr (fun σ ↦ and_congr_right (fun _ ↦ forall_congr' (fun s ↦ ?_)))
  have hnot := altBit_not false s.1
  simp only [Bool.not_false] at hnot
  rw [hnot]
  cases sgn (Fin.snoc (kuhnVert T (σ s)) L) <;> cases altBit false s.1 <;> decide

open Classical in
lemma card_isAlt_bot_eq_false_top {m L k : ℕ}
    (c : (Fin (m + 1) → ℕ) → Fin k) (sgn : (Fin (m + 1) → ℕ) → Bool)
    (hantip : ∀ u : Fin m → ℕ, (∀ j, u j ≤ L) →
      c (Fin.snoc u 0) = c (Fin.snoc (fun j ↦ L - u j) L) ∧
      sgn (Fin.snoc u 0) = !sgn (Fin.snoc (fun j ↦ L - u j) L)) :
    #(univ.filter (fun T : KuhnSimplex m L ↦
      isAlt (fun u ↦ c (Fin.snoc u 0)) (fun u ↦ sgn (Fin.snoc u 0)) true (kuhnVert T))) =
    #(univ.filter (fun T : KuhnSimplex m L ↦
      isAlt (fun u ↦ c (Fin.snoc u L)) (fun u ↦ sgn (Fin.snoc u L)) false (kuhnVert T))) := by
  refine card_bij (fun T _ ↦ antiSimplex T) (fun T hT ↦ ?_) (fun T₁ _ T₂ _ h ↦ ?_) (fun T hT ↦ ?_)
  · rw [mem_filter] at hT ⊢
    refine ⟨mem_univ _, ?_⟩
    have h1 := hT.2
    rw [← antiSimplex_antiSimplex T, isAlt_antiSimplex_iff c sgn hantip (antiSimplex T)] at h1
    exact h1
  · exact Function.LeftInverse.injective antiSimplex_antiSimplex h
  · rw [mem_filter] at hT
    refine ⟨antiSimplex T, mem_filter.mpr ⟨mem_univ _, ?_⟩, antiSimplex_antiSimplex T⟩
    exact (isAlt_antiSimplex_iff c sgn hantip T).mpr hT.2

open Classical in
lemma card_isAlt_true_add_false {m L k : ℕ}
    (c : (Fin m → ℕ) → Fin k) (sgn : (Fin m → ℕ) → Bool) :
    #(univ.filter (fun T : KuhnSimplex m L ↦ isAlt c sgn true (kuhnVert T))) +
    #(univ.filter (fun T : KuhnSimplex m L ↦ isAlt c sgn false (kuhnVert T))) =
    #(univ.filter (fun T : KuhnSimplex m L ↦
      isAlt c sgn true (kuhnVert T) ∨ isAlt c sgn false (kuhnVert T))) := by
  rw [filter_or, card_union_of_disjoint]
  rw [disjoint_filter]
  intro T _ htrue hfalse
  exact not_isAlt_true_and_false c sgn (kuhnVert T) ⟨htrue, hfalse⟩

open Classical in
theorem card_isAlt_kuhn_step_mod_two {m L k : ℕ} [NeZero L]
    (c : (Fin (m + 1) → ℕ) → Fin k) (sgn : (Fin (m + 1) → ℕ) → Bool)
    (hnocomp : ∀ S : KuhnSimplex (m + 1) L, ∀ i j : Fin (m + 2),
      c (kuhnVert S i) = c (kuhnVert S j) → sgn (kuhnVert S i) = sgn (kuhnVert S j))
    (hside : ∀ v w : Fin (m + 1) → ℕ,
      (∃ j : Fin m, v j.castSucc = 0 ∨ v j.castSucc = L) →
      (∀ j : Fin m, v j.castSucc = w j.castSucc) → c v = c w)
    (hantip : ∀ u : Fin m → ℕ, (∀ j, u j ≤ L) →
      c (Fin.snoc u 0) = c (Fin.snoc (fun j ↦ L - u j) L) ∧
      sgn (Fin.snoc u 0) = !sgn (Fin.snoc (fun j ↦ L - u j) L)) :
    #(univ.filter (fun S : KuhnSimplex (m + 1) L ↦
      isAlt c sgn true (kuhnVert S) ∨ isAlt c sgn false (kuhnVert S))) % 2 =
    #(univ.filter (fun T : KuhnSimplex m L ↦
      isAlt (fun u ↦ c (Fin.snoc u L)) (fun u ↦ sgn (Fin.snoc u L)) true (kuhnVert T) ∨
      isAlt (fun u ↦ c (Fin.snoc u L)) (fun u ↦ sgn (Fin.snoc u L)) false (kuhnVert T))) % 2 := by
  rw [card_isAlt_kuhn_mod_two c sgn hnocomp hside,
    card_isAlt_bot_eq_false_top c sgn hantip,
    card_isAlt_true_add_false]

open Classical in
lemma card_isAlt_kuhn_zero {L k : ℕ}
    (c : (Fin 0 → ℕ) → Fin k) (sgn : (Fin 0 → ℕ) → Bool) :
    #(univ.filter (fun T : KuhnSimplex 0 L ↦
      isAlt c sgn true (kuhnVert T) ∨ isAlt c sgn false (kuhnVert T))) = 1 := by
  have hall : ∀ T ∈ (univ : Finset (KuhnSimplex 0 L)),
      isAlt c sgn true (kuhnVert T) ∨ isAlt c sgn false (kuhnVert T) := by
    intro T _
    have hmono : StrictMono (fun s : Fin 1 ↦ c (kuhnVert T (Equiv.refl (Fin 1) s))) :=
      Subsingleton.strictMono _
    cases h0 : sgn (kuhnVert T 0)
    · right
      refine ⟨Equiv.refl (Fin 1), hmono, fun s ↦ ?_⟩
      rw [Fin.eq_zero s]
      simpa using h0
    · left
      refine ⟨Equiv.refl (Fin 1), hmono, fun s ↦ ?_⟩
      rw [Fin.eq_zero s]
      simpa using h0
  rw [filter_true_of_mem hall]
  simp [KuhnSimplex]

/-
## Section 3: Borsuk-Ulam Theorem via Universal Side-Collapsed Cube Map
-/

/-- Universal side-collapsed recursive map from `ℝ^m` to `ℝ^(m+1) \ {0}`. -/
noncomputable def phiCube : ∀ m : ℕ, (Fin m → ℝ) → (Fin (m + 1) → ℝ)
  | 0, _ => fun _ ↦ 1
  | m + 1, z =>
    let x : Fin m → ℝ := z ∘ Fin.castSucc
    let t : ℝ := z (Fin.last m)
    Fin.snoc
      (fun i ↦ (1 + t) / 2 * phiCube m x i - (1 - t) / 2 * phiCube m (-x) i)
      (∏ j : Fin (m + 1), (1 - |z j|))

@[simp]
lemma phiCube_zero (z : Fin 0 → ℝ) : phiCube 0 z = fun _ ↦ 1 := rfl

lemma phiCube_succ (m : ℕ) (z : Fin (m + 1) → ℝ) :
    phiCube (m + 1) z =
      Fin.snoc
        (fun i ↦ (1 + z (Fin.last m)) / 2 * phiCube m (z ∘ Fin.castSucc) i -
          (1 - z (Fin.last m)) / 2 * phiCube m (-(z ∘ Fin.castSucc)) i)
        (∏ j : Fin (m + 1), (1 - |z j|)) := rfl

lemma continuous_phiCube (m : ℕ) : Continuous (phiCube m) := by
  induction m with
  | zero =>
    change Continuous (fun _ : Fin 0 → ℝ ↦ (fun _ : Fin 1 ↦ (1 : ℝ)))
    exact continuous_const
  | succ m ih =>
    rw [continuous_pi_iff]
    intro i
    simp_rw [phiCube_succ]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_finsetProd _ fun j _ ↦
        continuous_const.sub (continuous_abs.comp (continuous_apply j))
    · simp only [Fin.snoc_castSucc]
      have hx : Continuous (fun z : Fin (m + 1) → ℝ ↦ z ∘ Fin.castSucc) :=
        continuous_pi fun j ↦ continuous_apply j.castSucc
      have ht : Continuous (fun z : Fin (m + 1) → ℝ ↦ z (Fin.last m)) :=
        continuous_apply (Fin.last m)
      have h1 : Continuous (fun z : Fin (m + 1) → ℝ ↦ phiCube m (z ∘ Fin.castSucc) i₀) :=
        (continuous_apply i₀).comp (ih.comp hx)
      have h2 : Continuous (fun z : Fin (m + 1) → ℝ ↦ phiCube m (-(z ∘ Fin.castSucc)) i₀) :=
        (continuous_apply i₀).comp (ih.comp hx.neg)
      exact (((continuous_const.add ht).div_const 2).mul h1).sub
        (((continuous_const.sub ht).div_const 2).mul h2)

lemma phiCube_snoc_one (m : ℕ) (x : Fin m → ℝ) :
    phiCube (m + 1) (Fin.snoc x 1) = Fin.snoc (phiCube m x) 0 := by
  rw [phiCube_succ]
  have hx : (Fin.snoc x (1 : ℝ)) ∘ Fin.castSucc = x := by ext j; simp
  ext i
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · simp only [Fin.snoc_last]
    refine prod_eq_zero (mem_univ (Fin.last m)) ?_
    simp
  · simp only [Fin.snoc_castSucc, Fin.snoc_last, hx]
    ring

lemma phiCube_snoc_neg_one (m : ℕ) (x : Fin m → ℝ) :
    phiCube (m + 1) (Fin.snoc x (-1)) = -Fin.snoc (phiCube m (-x)) 0 := by
  rw [phiCube_succ]
  have hx : (Fin.snoc x (-1 : ℝ)) ∘ Fin.castSucc = x := by ext j; simp
  ext i
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · simp only [Fin.snoc_last, Pi.neg_apply, neg_zero]
    refine prod_eq_zero (mem_univ (Fin.last m)) ?_
    simp
  · simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, hx]
    ring

lemma phiCube_neg_of_exists_abs_eq_one :
    ∀ (m : ℕ) (z : Fin m → ℝ), (∃ j : Fin m, |z j| = 1) → phiCube m (-z) = -phiCube m z
  | 0, _, ⟨j, _⟩ => Fin.elim0 j
  | m + 1, z, ⟨j, hj⟩ => by
    rw [phiCube_succ, phiCube_succ]
    have hprod : ∏ k : Fin (m + 1), (1 - |z k|) = 0 :=
      prod_eq_zero (mem_univ j) (by linarith)
    ext i
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · simp [Fin.snoc_last, hprod]
    · simp only [Fin.snoc_castSucc, Pi.neg_apply]
      have hx_neg : (-z) ∘ Fin.castSucc = -(z ∘ Fin.castSucc) := rfl
      rw [hx_neg, neg_neg]
      revert hj
      refine Fin.lastCases (fun hj ↦ ?_) (fun j₀ hj ↦ ?_) j
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hj with ht | ht
        · rw [ht]; ring
        · rw [ht]; ring
      · have hih := congr_fun (phiCube_neg_of_exists_abs_eq_one m (z ∘ Fin.castSucc) ⟨j₀, hj⟩) i₀
        simp only [Pi.neg_apply] at hih
        rw [hih]
        ring

lemma phiCube_snoc_of_exists_abs_eq_one (m : ℕ) (x : Fin m → ℝ) (t : ℝ)
    (hx : ∃ j : Fin m, |x j| = 1) :
    phiCube (m + 1) (Fin.snoc x t) = Fin.snoc (phiCube m x) 0 := by
  rcases hx with ⟨j₀, hj₀⟩
  rw [phiCube_succ]
  have hx' : (Fin.snoc x t) ∘ Fin.castSucc = x := by ext j; simp
  ext i
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · simp only [Fin.snoc_last]
    refine prod_eq_zero (mem_univ j₀.castSucc) ?_
    simp [hj₀]
  · simp only [Fin.snoc_castSucc, Fin.snoc_last, hx']
    have hih := congr_fun (phiCube_neg_of_exists_abs_eq_one m x ⟨j₀, hj₀⟩) i₀
    simp only [Pi.neg_apply] at hih
    rw [hih]
    ring

lemma phiCube_ne_zero : ∀ (m : ℕ) (z : Fin m → ℝ), phiCube m z ≠ 0
  | 0, z => by
    intro h
    have : (1 : ℝ) = 0 := congr_fun h 0
    norm_num at this
  | m + 1, z => by
    intro h
    have hlast : phiCube (m + 1) z (Fin.last (m + 1)) = 0 := congr_fun h (Fin.last (m + 1))
    rw [phiCube_succ, Fin.snoc_last, prod_eq_zero_iff] at hlast
    rcases hlast with ⟨j, _, hj⟩
    have hj' : |z j| = 1 := by linarith
    have hsnoc : z = Fin.snoc (z ∘ Fin.castSucc) (z (Fin.last m)) := (Fin.snoc_init_self z).symm
    revert hj'
    refine Fin.lastCases (fun hj' ↦ ?_) (fun j₀ hj' ↦ ?_) j
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hj' with ht | ht
      · rw [hsnoc, ht, phiCube_snoc_one] at h
        refine phiCube_ne_zero m (z ∘ Fin.castSucc) ?_
        ext i₀
        simpa using congr_fun h i₀.castSucc
      · rw [hsnoc, ht, phiCube_snoc_neg_one] at h
        refine phiCube_ne_zero m (-(z ∘ Fin.castSucc)) ?_
        ext i₀
        have := congr_fun h i₀.castSucc
        simp only [Pi.neg_apply, Fin.snoc_castSucc, Pi.zero_apply, neg_eq_zero] at this
        exact this
    · rw [hsnoc, phiCube_snoc_of_exists_abs_eq_one m (z ∘ Fin.castSucc) (z (Fin.last m)) ⟨j₀, hj'⟩] at h
      refine phiCube_ne_zero m (z ∘ Fin.castSucc) ?_
      ext i₀
      simpa using congr_fun h i₀.castSucc

lemma maxCoordNonempty {k : ℕ} [NeZero k] (w : Fin k → ℝ) :
    (univ.filter (fun i : Fin k ↦ ∀ j : Fin k, |w j| ≤ |w i|)).Nonempty := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i : Fin k ↦ |w i|) univ_nonempty
  exact ⟨i, mem_filter.mpr ⟨mem_univ i, fun j ↦ hi j (mem_univ j)⟩⟩

/-- Smallest coordinate index `i : Fin k` maximizing `|w i|`. -/
noncomputable def colorOfVec {k : ℕ} [NeZero k] (w : Fin k → ℝ) : Fin k :=
  (univ.filter (fun i : Fin k ↦ ∀ j : Fin k, |w j| ≤ |w i|)).min' (maxCoordNonempty w)

/-- Sign bit of the dominant coordinate `w (colorOfVec w)`. -/
noncomputable def signOfVec {k : ℕ} [NeZero k] (w : Fin k → ℝ) : Bool :=
  decide (0 < w (colorOfVec w))

lemma norm_le_abs_colorOfVec {k : ℕ} [NeZero k] (w : Fin k → ℝ) :
    ‖w‖ ≤ |w (colorOfVec w)| := by
  have hmem := min'_mem (univ.filter (fun i : Fin k ↦ ∀ j : Fin k, |w j| ≤ |w i|))
    (maxCoordNonempty w)
  rw [mem_filter] at hmem
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro j
  exact hmem.2 j

lemma abs_colorOfVec_eq_norm {k : ℕ} [NeZero k] (w : Fin k → ℝ) :
    |w (colorOfVec w)| = ‖w‖ :=
  le_antisymm (norm_le_pi_norm w (colorOfVec w)) (norm_le_abs_colorOfVec w)

@[simp]
lemma colorOfVec_neg {k : ℕ} [NeZero k] (w : Fin k → ℝ) :
    colorOfVec (-w) = colorOfVec w := by
  simp only [colorOfVec, Pi.neg_apply, abs_neg]

lemma signOfVec_neg {k : ℕ} [NeZero k] {w : Fin k → ℝ} (hw : w ≠ 0) :
    signOfVec (-w) = !signOfVec w := by
  simp only [signOfVec, colorOfVec_neg, Pi.neg_apply]
  have hpos : 0 < |w (colorOfVec w)| := by
    rw [abs_colorOfVec_eq_norm]
    exact norm_pos_iff.mpr hw
  have hne : w (colorOfVec w) ≠ 0 := abs_pos.mp hpos
  rcases lt_trichotomy 0 (w (colorOfVec w)) with hlt | heq | hgt
  · have hnot : ¬ (0 < -w (colorOfVec w)) := by linarith
    simp [hlt, hnot]
  · exact absurd heq.symm hne
  · have hpos' : 0 < -w (colorOfVec w) := by linarith
    have hnot : ¬ (0 < w (colorOfVec w)) := by linarith
    simp [hpos', hnot]

lemma signOfVec_eq_of_colorOfVec_eq {k : ℕ} [NeZero k] {w₁ w₂ : Fin k → ℝ} {ε : ℝ}
    (hw₁ : ε ≤ ‖w₁‖) (hw₂ : ε ≤ ‖w₂‖) (hdist : ‖w₁ - w₂‖ < ε)
    (hc : colorOfVec w₁ = colorOfVec w₂) :
    signOfVec w₁ = signOfVec w₂ := by
  simp only [signOfVec, hc]
  set i := colorOfVec w₂
  have h1 : ε ≤ |w₁ i| := by rw [← hc, abs_colorOfVec_eq_norm]; exact hw₁
  have h2 : ε ≤ |w₂ i| := by rw [abs_colorOfVec_eq_norm]; exact hw₂
  have hd : |w₁ i - w₂ i| < ε := (norm_le_pi_norm (w₁ - w₂) i).trans_lt hdist
  rw [abs_lt] at hd
  have hiff : (0 < w₁ i) ↔ (0 < w₂ i) := by
    rcases le_or_gt 0 (w₁ i) with hpos1 | hneg1 <;> rcases le_or_gt 0 (w₂ i) with hpos2 | hneg2
    · rw [abs_of_nonneg hpos1] at h1
      rw [abs_of_nonneg hpos2] at h2
      constructor <;> intro _ <;> linarith
    · rw [abs_of_nonneg hpos1] at h1
      rw [abs_of_neg hneg2] at h2
      linarith
    · rw [abs_of_neg hneg1] at h1
      rw [abs_of_nonneg hpos2] at h2
      linarith
    · constructor <;> intro h <;> linarith
  simp [hiff]

/-- Map a grid point `u : Fin m → ℕ` in `{0, ..., L}^m` to `[-1, 1]^m`. -/
noncomputable def gridPt {m : ℕ} (L : ℕ) (u : Fin m → ℕ) : Fin m → ℝ :=
  fun j ↦ -1 + 2 * (u j : ℝ) / (L : ℝ)

lemma gridPt_snoc_L {m L : ℕ} [NeZero L] (u : Fin m → ℕ) :
    gridPt L (Fin.snoc u L) = Fin.snoc (gridPt L u) 1 := by
  ext i
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [gridPt, hL]
    ring
  · simp [gridPt]

lemma gridPt_snoc_zero {m L : ℕ} (u : Fin m → ℕ) :
    gridPt L (Fin.snoc u 0) = Fin.snoc (gridPt L u) (-1) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [gridPt]
  · simp [gridPt]

lemma gridPt_sub {m L : ℕ} [NeZero L] (u : Fin m → ℕ) (hu : ∀ j, u j ≤ L) :
    gridPt L (fun j ↦ L - u j) = -gridPt L u := by
  ext j
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  dsimp [gridPt]
  rw [Nat.cast_sub (hu j)]
  field_simp
  ring

lemma gridPt_mem_Icc {m L : ℕ} [NeZero L] (u : Fin m → ℕ) (hu : ∀ j, u j ≤ L) (j : Fin m) :
    gridPt L u j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have huj : (u j : ℝ) ≤ L := Nat.cast_le.mpr (hu j)
  have hu0 : (0 : ℝ) ≤ u j := Nat.cast_nonneg _
  dsimp [gridPt]
  constructor
  · have : 0 ≤ 2 * (u j : ℝ) / (L : ℝ) := div_nonneg (by linarith) hL.le
    linarith
  · have : 2 * (u j : ℝ) / (L : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hL]
      linarith
    linarith

lemma norm_gridPt_kuhnVert_sub_le {m L : ℕ} [NeZero L]
    (S : KuhnSimplex m L) (r₁ r₂ : Fin (m + 1)) :
    ‖gridPt L (kuhnVert S r₁) - gridPt L (kuhnVert S r₂)‖ ≤ 2 / (L : ℝ) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  simp only [Pi.sub_apply, gridPt, Real.norm_eq_abs]
  have hdiff : |(kuhnVert S r₁ j : ℝ) - (kuhnVert S r₂ j : ℝ)| ≤ 1 := by
    dsimp [kuhnVert]
    split_ifs <;> push_cast <;> norm_num
  have heq : (-1 + 2 * (kuhnVert S r₁ j : ℝ) / (L : ℝ)) -
      (-1 + 2 * (kuhnVert S r₂ j : ℝ) / (L : ℝ)) =
      2 * ((kuhnVert S r₁ j : ℝ) - (kuhnVert S r₂ j : ℝ)) / (L : ℝ) := by ring
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hL]
  exact div_le_div_of_nonneg_right (by linarith) hL.le

open Classical in
theorem card_isAlt_odd_phiCube_mod_two :
    ∀ (m : ℕ) {L k : ℕ} [NeZero L] [NeZero k]
    (g : (Fin (m + 1) → ℝ) → (Fin k → ℝ))
    (_hg_odd : ∀ y, g (-y) = -g y)
    (_hnz : ∀ u : Fin m → ℕ, (∀ j, u j ≤ L) → g (phiCube m (gridPt L u)) ≠ 0)
    (_hnocomp : ∀ S : KuhnSimplex m L, ∀ r₁ r₂ : Fin (m + 1),
      colorOfVec (g (phiCube m (gridPt L (kuhnVert S r₁)))) =
        colorOfVec (g (phiCube m (gridPt L (kuhnVert S r₂)))) →
      signOfVec (g (phiCube m (gridPt L (kuhnVert S r₁)))) =
        signOfVec (g (phiCube m (gridPt L (kuhnVert S r₂))))),
    #(univ.filter (fun S : KuhnSimplex m L ↦
      isAlt (fun u ↦ colorOfVec (g (phiCube m (gridPt L u))))
        (fun u ↦ signOfVec (g (phiCube m (gridPt L u)))) true (kuhnVert S) ∨
      isAlt (fun u ↦ colorOfVec (g (phiCube m (gridPt L u))))
        (fun u ↦ signOfVec (g (phiCube m (gridPt L u)))) false (kuhnVert S))) % 2 = 1
  | 0, L, k, _, _, g, _, _, _ => by
    rw [card_isAlt_kuhn_zero]
  | m + 1, L, k, _, _, g, hg_odd, hnz, hnocomp => by
    let c := fun u : Fin (m + 1) → ℕ ↦ colorOfVec (g (phiCube (m + 1) (gridPt L u)))
    let sgn := fun u : Fin (m + 1) → ℕ ↦ signOfVec (g (phiCube (m + 1) (gridPt L u)))
    have hside : ∀ v w : Fin (m + 1) → ℕ,
        (∃ j : Fin m, v j.castSucc = 0 ∨ v j.castSucc = L) →
        (∀ j : Fin m, v j.castSucc = w j.castSucc) → c v = c w := by
      intro v w ⟨j, hj⟩ hvw
      have hxv_eq : (gridPt L v) ∘ Fin.castSucc = (gridPt L w) ∘ Fin.castSucc := by
        ext i
        simp [gridPt, hvw i]
      have hj_abs : |((gridPt L v) ∘ Fin.castSucc) j| = 1 := by
        have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
        rcases hj with hj0 | hjL
        · simp [gridPt, hj0]
        · simp [gridPt, hjL, hL]
          norm_num
      have hphi_v : phiCube (m + 1) (gridPt L v) =
          Fin.snoc (phiCube m ((gridPt L v) ∘ Fin.castSucc)) 0 := by
        have hsnoc : gridPt L v = Fin.snoc ((gridPt L v) ∘ Fin.castSucc) (gridPt L v (Fin.last m)) :=
          (Fin.snoc_init_self _).symm
        conv_lhs => rw [hsnoc]
        exact phiCube_snoc_of_exists_abs_eq_one m _ _ ⟨j, hj_abs⟩
      have hphi_w : phiCube (m + 1) (gridPt L w) =
          Fin.snoc (phiCube m ((gridPt L v) ∘ Fin.castSucc)) 0 := by
        have hsnoc : gridPt L w = Fin.snoc ((gridPt L w) ∘ Fin.castSucc) (gridPt L w (Fin.last m)) :=
          (Fin.snoc_init_self _).symm
        conv_lhs => rw [hsnoc, ← hxv_eq]
        exact phiCube_snoc_of_exists_abs_eq_one m _ _ ⟨j, hj_abs⟩
      dsimp only [c]
      rw [hphi_v, hphi_w]
    have hantip : ∀ u : Fin m → ℕ, (∀ j, u j ≤ L) →
        c (Fin.snoc u 0) = c (Fin.snoc (fun j ↦ L - u j) L) ∧
        sgn (Fin.snoc u 0) = !sgn (Fin.snoc (fun j ↦ L - u j) L) := by
      intro u hu
      have h0 : phiCube (m + 1) (gridPt L (Fin.snoc u 0)) =
          -phiCube (m + 1) (gridPt L (Fin.snoc (fun j ↦ L - u j) L)) := by
        rw [gridPt_snoc_zero, gridPt_snoc_L, gridPt_sub u hu,
          phiCube_snoc_neg_one, phiCube_snoc_one]
      have hg0 : g (phiCube (m + 1) (gridPt L (Fin.snoc u 0))) =
          -g (phiCube (m + 1) (gridPt L (Fin.snoc (fun j ↦ L - u j) L))) := by
        rw [h0, hg_odd]
      have hne0 : g (phiCube (m + 1) (gridPt L (Fin.snoc (fun j ↦ L - u j) L))) ≠ 0 := by
        refine hnz _ (fun i ↦ ?_)
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      dsimp only [c, sgn]
      rw [hg0, colorOfVec_neg, signOfVec_neg hne0]
      exact ⟨rfl, rfl⟩
    rw [card_isAlt_kuhn_step_mod_two c sgn hnocomp hside hantip]
    let g' : (Fin (m + 1) → ℝ) → (Fin k → ℝ) := fun y ↦ g (Fin.snoc y 0)
    have htop_eq : ∀ u : Fin m → ℕ,
        g (phiCube (m + 1) (gridPt L (Fin.snoc u L))) = g' (phiCube m (gridPt L u)) := by
      intro u
      rw [gridPt_snoc_L, phiCube_snoc_one]
    have htop_c : (fun u : Fin m → ℕ ↦ c (Fin.snoc u L)) =
        (fun u : Fin m → ℕ ↦ colorOfVec (g' (phiCube m (gridPt L u)))) := by
      ext u; dsimp only [c]; rw [htop_eq]
    have htop_sgn : (fun u : Fin m → ℕ ↦ sgn (Fin.snoc u L)) =
        (fun u : Fin m → ℕ ↦ signOfVec (g' (phiCube m (gridPt L u)))) := by
      ext u; dsimp only [sgn]; rw [htop_eq]
    rw [htop_c, htop_sgn]
    refine card_isAlt_odd_phiCube_mod_two m g' (fun y ↦ ?_) (fun u hu ↦ ?_) (fun T s₁ s₂ hc ↦ ?_)
    · dsimp only [g']
      have hsnoc_neg : (Fin.snoc (-y) (0 : ℝ) : Fin (m + 2) → ℝ) = -Fin.snoc y 0 := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rw [hsnoc_neg, hg_odd]
    · rw [← htop_eq u]
      refine hnz (Fin.snoc u L) (fun i ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp [hu j]
    · rw [← htop_eq (kuhnVert T s₁), ← htop_eq (kuhnVert T s₂)] at hc ⊢
      rw [← facetVert_embedTop T s₁, ← facetVert_embedTop T s₂] at hc ⊢
      exact hnocomp (embedTop T).1 ((embedTop T).2.succAbove s₁) ((embedTop T).2.succAbove s₂) hc

open Classical in
/-- **Borsuk-Ulam Theorem**:
Every continuous odd map `g : ℝ^(k+1) → ℝ^k` vanishes at some non-zero vector `y ≠ 0`. -/
theorem exists_ne_zero_and_eq_zero_of_odd {k : ℕ}
    (g : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) (hg_cont : Continuous g)
    (hg_odd : ∀ y : Fin (k + 1) → ℝ, g (-y) = -g y) :
    ∃ y : Fin (k + 1) → ℝ, y ≠ 0 ∧ g y = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨phiCube 0 0, phiCube_ne_zero 0 0, ?_⟩
    ext i
    exact Fin.elim0 i
  · have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    by_contra! hnz_all
    let G : (Fin k → ℝ) → (Fin k → ℝ) := fun z ↦ g (phiCube k z)
    have hG_cont : Continuous G := hg_cont.comp (continuous_phiCube k)
    have hG_nz : ∀ z : Fin k → ℝ, G z ≠ 0 := fun z ↦ hnz_all (phiCube k z) (phiCube_ne_zero k z)
    let K : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1)
    have hK_compact : IsCompact K := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
    have hK_nonempty : K.Nonempty := ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      hK_compact.exists_isMinOn hK_nonempty (continuous_norm.comp hG_cont).continuousOn
    let ε : ℝ := ‖G z₀‖
    have hε_pos : 0 < ε := norm_pos_iff.mpr (hG_nz z₀)
    have hG_unif : UniformContinuousOn G K :=
      hK_compact.uniformContinuousOn_of_continuous hG_cont.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hG_unif ε hε_pos
    obtain ⟨L, hL_gt⟩ := exists_nat_gt (max 1 (2 / δ))
    have hL_one : (1 : ℝ) < L := (le_max_left _ _).trans_lt hL_gt
    have hL_pos : 0 < L := by exact_mod_cast zero_lt_one.trans hL_one
    have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
    have hL_real_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
    have h2L_lt : 2 / (L : ℝ) < δ := by
      have h1 : 2 / δ < (L : ℝ) := (le_max_right _ _).trans_lt hL_gt
      rw [div_lt_iff₀ hL_real_pos]
      rw [div_lt_iff₀ hδ_pos] at h1
      linarith
    have hodd := card_isAlt_odd_phiCube_mod_two k g hg_odd
      (fun u _ ↦ hG_nz (gridPt L u))
      (fun S r₁ r₂ hc ↦ by
        have hz₁ : gridPt L (kuhnVert S r₁) ∈ K :=
          fun j _ ↦ gridPt_mem_Icc (kuhnVert S r₁) (kuhnVert_le S r₁) j
        have hz₂ : gridPt L (kuhnVert S r₂) ∈ K :=
          fun j _ ↦ gridPt_mem_Icc (kuhnVert S r₂) (kuhnVert_le S r₂) j
        have hdist_z : dist (gridPt L (kuhnVert S r₁)) (gridPt L (kuhnVert S r₂)) < δ := by
          rw [dist_eq_norm]
          exact (norm_gridPt_kuhnVert_sub_le S r₁ r₂).trans_lt h2L_lt
        have hdist_G : ‖G (gridPt L (kuhnVert S r₁)) - G (gridPt L (kuhnVert S r₂))‖ < ε := by
          rw [← dist_eq_norm]
          exact hδ _ hz₁ _ hz₂ hdist_z
        exact signOfVec_eq_of_colorOfVec_eq (hz₀_min hz₁) (hz₀_min hz₂) hdist_G hc)
    have hemp : univ.filter (fun S : KuhnSimplex k L ↦
        isAlt (fun u ↦ colorOfVec (g (phiCube k (gridPt L u))))
          (fun u ↦ signOfVec (g (phiCube k (gridPt L u)))) true (kuhnVert S) ∨
        isAlt (fun u ↦ colorOfVec (g (phiCube k (gridPt L u))))
          (fun u ↦ signOfVec (g (phiCube k (gridPt L u)))) false (kuhnVert S)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _
      rintro (ht | hf)
      · exact not_isAlt_top_dim _ _ true (kuhnVert S) ht
      · exact not_isAlt_top_dim _ _ false (kuhnVert S) hf
    rw [hemp, card_empty] at hodd
    norm_num at hodd

/-
## Section 4: Discrete and Polynomial Ham Sandwich Theorems
-/

/-- Positive half-space test function for the zero-limit reduction of Ham Sandwich to Borsuk-Ulam. -/
noncomputable def hamPsi {α : Type*} {m : ℕ} (φ : Fin m → α → ℝ) (S : Finset α)
    (c : Fin m → ℝ) : ℝ :=
  ∑ I ∈ S.powerset.filter (fun I ↦ #S < 2 * #I),
    ∏ x ∈ I, max 0 (∑ i : Fin m, c i * φ i x)

lemma continuous_hamPsi {α : Type*} {m : ℕ} (φ : Fin m → α → ℝ) (S : Finset α) :
    Continuous (hamPsi φ S) := by
  unfold hamPsi
  refine continuous_finsetSum _ (fun I _ ↦ ?_)
  refine continuous_finsetProd _ (fun x _ ↦ ?_)
  refine continuous_const.max ?_
  exact continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).mul continuous_const)

lemma hamPsi_nonneg {α : Type*} {m : ℕ} (φ : Fin m → α → ℝ) (S : Finset α) (c : Fin m → ℝ) :
    0 ≤ hamPsi φ S c :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ le_max_left 0 _

lemma hamPsi_pos_iff {α : Type*} [DecidableEq α] {m : ℕ} (φ : Fin m → α → ℝ) (S : Finset α)
    (c : Fin m → ℝ) :
    0 < hamPsi φ S c ↔ #S < 2 * #(S.filter (fun x ↦ 0 < ∑ i : Fin m, c i * φ i x)) := by
  let P := S.filter (fun x ↦ 0 < ∑ i : Fin m, c i * φ i x)
  constructor
  · intro hpos
    by_contra! hle
    change 2 * #P ≤ #S at hle
    have hzero : hamPsi φ S c = 0 := by
      refine sum_eq_zero (fun I hI ↦ ?_)
      rw [mem_filter, mem_powerset] at hI
      have hnot_sub : ¬ I ⊆ P := by
        intro hsub
        have := card_le_card hsub
        omega
      obtain ⟨x, hxI, hxP⟩ := not_subset.mp hnot_sub
      rw [mem_filter] at hxP
      have hx_le : ∑ i : Fin m, c i * φ i x ≤ 0 := not_lt.mp (fun h ↦ hxP ⟨hI.1 hxI, h⟩)
      refine prod_eq_zero hxI ?_
      exact max_eq_left hx_le
    linarith
  · intro hlt
    have hP_mem : P ∈ S.powerset.filter (fun I ↦ #S < 2 * #I) :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ S), hlt⟩
    have hP_pos : 0 < ∏ x ∈ P, max (0 : ℝ) (∑ i : Fin m, c i * φ i x) := by
      refine prod_pos (fun x hx ↦ ?_)
      rw [mem_filter] at hx
      exact lt_max_of_lt_right hx.2
    have hle : ∏ x ∈ P, max (0 : ℝ) (∑ i : Fin m, c i * φ i x) ≤ hamPsi φ S c :=
      single_le_sum (f := fun I ↦ ∏ x ∈ I, max (0 : ℝ) (∑ i : Fin m, c i * φ i x))
        (fun I _ ↦ prod_nonneg fun _ _ ↦ le_max_left (0 : ℝ) _) hP_mem
    linarith

/-- **General Linear-Combination Ham Sandwich Theorem**:
Given any `k + 1` functions `φ₀, ..., φ_k : α → ℝ` and any `k` finite sets `V₀, ..., V_{k-1} ⊆ α`,
there exists a non-zero coefficient vector `c : Fin (k + 1) → ℝ` (`c ≠ 0`) such that the linear
combination `∑ i, c i * φ i x` simultaneously bisects every `V j`. -/
theorem exists_ham_sandwich_linear_comb {α : Type*} [DecidableEq α] {k : ℕ}
    (φ : Fin (k + 1) → α → ℝ) (V : Fin k → Finset α) :
    ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧ ∀ j : Fin k,
      2 * #((V j).filter (fun x ↦ 0 < ∑ i : Fin (k + 1), c i * φ i x)) ≤ #(V j) ∧
      2 * #((V j).filter (fun x ↦ ∑ i : Fin (k + 1), c i * φ i x < 0)) ≤ #(V j) := by
  let g : (Fin (k + 1) → ℝ) → (Fin k → ℝ) :=
    fun c j ↦ hamPsi φ (V j) c - hamPsi φ (V j) (-c)
  have hg_cont : Continuous g :=
    continuous_pi fun j ↦
      (continuous_hamPsi φ (V j)).sub ((continuous_hamPsi φ (V j)).comp continuous_neg)
  have hg_odd : ∀ c : Fin (k + 1) → ℝ, g (-c) = -g c := by
    intro c
    ext j
    simp [g]
  obtain ⟨c, hc_ne, hgc⟩ := exists_ne_zero_and_eq_zero_of_odd g hg_cont hg_odd
  refine ⟨c, hc_ne, fun j ↦ ?_⟩
  have hgj : hamPsi φ (V j) c = hamPsi φ (V j) (-c) := sub_eq_zero.mp (congr_fun hgc j)
  let P_pos := (V j).filter (fun x ↦ 0 < ∑ i : Fin (k + 1), c i * φ i x)
  let P_neg := (V j).filter (fun x ↦ 0 < ∑ i : Fin (k + 1), (-c) i * φ i x)
  have hdisj : Disjoint P_pos P_neg := by
    rw [disjoint_filter]
    intro x _ hpos hneg
    have hsum_neg : (∑ i : Fin (k + 1), (-c) i * φ i x) = -∑ i : Fin (k + 1), c i * φ i x := by
      simp [← sum_neg_distrib]
    linarith
  have hcard_le : #P_pos + #P_neg ≤ #(V j) := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hnot_pos : ¬ (0 < hamPsi φ (V j) c) := by
    intro hpos
    have hneg : 0 < hamPsi φ (V j) (-c) := hgj ▸ hpos
    have h1 := (hamPsi_pos_iff φ (V j) c).mp hpos
    have h2 := (hamPsi_pos_iff φ (V j) (-c)).mp hneg
    change #(V j) < 2 * #P_pos at h1
    change #(V j) < 2 * #P_neg at h2
    omega
  have hle_pos : 2 * #P_pos ≤ #(V j) := not_lt.mp (mt (hamPsi_pos_iff φ (V j) c).mpr hnot_pos)
  have hnot_neg : ¬ (0 < hamPsi φ (V j) (-c)) := hgj ▸ hnot_pos
  have hle_neg : 2 * #P_neg ≤ #(V j) := not_lt.mp (mt (hamPsi_pos_iff φ (V j) (-c)).mpr hnot_neg)
  have hP_neg_eq : P_neg = (V j).filter (fun x ↦ ∑ i : Fin (k + 1), c i * φ i x < 0) := by
    ext x
    simp only [P_neg, mem_filter, Pi.neg_apply, neg_mul, sum_neg_distrib, neg_pos]
  rw [hP_neg_eq] at hle_neg
  exact ⟨hle_pos, hle_neg⟩

open Classical in
/-- Given any finite index set `M : Finset ι` with `k < #M`, any family of functions `φ : ι → α → ℝ`,
and any `k` finite sets `V : Fin k → Finset α`, there exists `c : ι → ℝ` not identically zero on `M`
such that `∑ i ∈ M, c i * φ i x` simultaneously bisects every `V j`. -/
theorem exists_ham_sandwich_finset {ι α : Type*} [DecidableEq α] {k : ℕ}
    (M : Finset ι) (hM : k < #M) (φ : ι → α → ℝ) (V : Fin k → Finset α) :
    ∃ c : ι → ℝ, (∃ i ∈ M, c i ≠ 0) ∧ ∀ j : Fin k,
      2 * #((V j).filter (fun x ↦ 0 < ∑ i ∈ M, c i * φ i x)) ≤ #(V j) ∧
      2 * #((V j).filter (fun x ↦ ∑ i ∈ M, c i * φ i x < 0)) ≤ #(V j) := by
  let e : Fin (k + 1) ↪ M := (Fin.castLEEmb hM).trans (M.equivFin.symm.toEmbedding)
  obtain ⟨c₀, hc₀_ne, hbis⟩ := exists_ham_sandwich_linear_comb (fun r ↦ φ (e r).1) V
  obtain ⟨r₀, hr₀⟩ : ∃ r : Fin (k + 1), c₀ r ≠ 0 := Function.ne_iff.mp hc₀_ne
  let c : ι → ℝ := fun i ↦ ∑ r ∈ univ.filter (fun r : Fin (k + 1) ↦ (e r).1 = i), c₀ r
  have hce : ∀ r : Fin (k + 1), c (e r).1 = c₀ r := by
    intro r
    have hfilt : univ.filter (fun r' : Fin (k + 1) ↦ (e r').1 = (e r).1) = {r} := by
      ext r'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by subst h; rfl⟩
    dsimp only [c]
    rw [hfilt, sum_singleton]
  have hsum_eq : ∀ x : α, ∑ i ∈ M, c i * φ i x = ∑ r : Fin (k + 1), c₀ r * φ (e r).1 x := by
    intro x
    let S := univ.image (fun r : Fin (k + 1) ↦ (e r).1)
    have hS_sub : S ⊆ M := by
      intro i hi
      rcases mem_image.mp hi with ⟨r, _, rfl⟩
      exact (e r).2
    have hzero : ∀ i ∈ M, i ∉ S → c i * φ i x = 0 := by
      intro i _ hiS
      have hfilt : univ.filter (fun r : Fin (k + 1) ↦ (e r).1 = i) = ∅ := by
        rw [filter_eq_empty_iff]
        intro r _ heq
        exact hiS (mem_image.mpr ⟨r, mem_univ r, heq⟩)
      simp [c, hfilt]
    rw [← sum_subset hS_sub hzero]
    have hinj : Function.Injective (fun r : Fin (k + 1) ↦ (e r).1) :=
      fun r₁ r₂ h ↦ e.injective (Subtype.ext h)
    rw [sum_image (fun r₁ _ r₂ _ h ↦ hinj h)]
    refine sum_congr rfl (fun r _ ↦ ?_)
    rw [hce r]
  refine ⟨c, ⟨(e r₀).1, (e r₀).2, by rw [hce r₀]; exact hr₀⟩, fun j ↦ ?_⟩
  simp_rw [hsum_eq]
  exact hbis j

end Erdos1083
