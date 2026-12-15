import FormalConjecturesUtil

/-!
# `L`-Good Paths in `Ψ^{(k)}(K_{M, M})`-Free Almost-Regular Graphs

This file formalizes the Conlon–Janzer–Lee theory of admissible and `L`-good paths in
`Ψ^{(k)}(K_{M, M})`-free `K`-almost-regular graphs, culminating in `card_notGood_kPaths_le`:
for sufficiently large `L` and minimum degree `δ`, the number of simple `k`-paths that are not
`L`-good is at most `2 * (k + 1)^2 * K^k / L * |V| * δ^k`.
-/

open SimpleGraph Finset

namespace Erdos571

/- ## Section 1: Threshold Function `cjlF` -/

/-- Threshold function `f(ℓ, L)` for `L`-good paths (`f(1, L) = L`,
`f(ℓ + 1, L) = 1 + f(ℓ, L)^18 * ℓ^2` for `ℓ ≥ 1`). -/
def cjlF (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => L
  | ℓ + 2 => 1 + (cjlF L (ℓ + 1)) ^ 18 * (ℓ + 1) ^ 2

/-- For `L ≥ 1` and `ℓ ≥ 1`, `cjlF L ℓ ≤ cjlF L (ℓ + 1)`. -/
lemma cjlF_le_succ {L ℓ : ℕ} (hL : 1 ≤ L) (hℓ : 1 ≤ ℓ) : cjlF L ℓ ≤ cjlF L (ℓ + 1) := by
  induction ℓ with
  | zero => omega
  | succ m ih =>
    have hpos : 1 ≤ cjlF L (m + 1) := by
      cases m with
      | zero => simpa [cjlF] using hL
      | succ n =>
        have h1 : 1 ≤ cjlF L (n + 1) := by
          clear ih
          induction n with
          | zero => simpa [cjlF] using hL
          | succ k ihk =>
            rw [cjlF]
            omega
        rw [cjlF]
        omega
    rw [cjlF]
    have h1 : cjlF L (m + 1) ≤ (cjlF L (m + 1)) ^ 18 :=
      Nat.le_self_pow (by omega) (cjlF L (m + 1))
    have h2 : 1 ≤ (m + 1) ^ 2 := by nlinarith
    have h3 : (cjlF L (m + 1)) ^ 18 ≤ (cjlF L (m + 1)) ^ 18 * (m + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- For `L ≥ 1` and `1 ≤ a ≤ b`, `cjlF L a ≤ cjlF L b`. -/
lemma cjlF_mono {L : ℕ} (hL : 1 ≤ L) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    cjlF L a ≤ cjlF L b := by
  induction hab with
  | refl => exact le_rfl
  | @step m ham ih =>
    exact le_trans ih (cjlF_le_succ hL (le_trans ha ham))

/-- For `L ≥ 1` and `ℓ ≥ 1`, `L ≤ cjlF L ℓ`. -/
lemma cjlF_ge_L {L ℓ : ℕ} (hL : 1 ≤ L) (hℓ : 1 ≤ ℓ) : L ≤ cjlF L ℓ := by
  simpa [cjlF] using cjlF_mono hL le_rfl hℓ

/-- For `L ≥ 1`, `cjlF L ℓ` is strictly positive for all `ℓ`. -/
lemma cjlF_pos {L : ℕ} (hL : 1 ≤ L) (ℓ : ℕ) : 0 < cjlF L ℓ := by
  cases ℓ with
  | zero => simp [cjlF]
  | succ m => exact lt_of_lt_of_le (by omega) (cjlF_ge_L hL (by omega))

/-- Splitting bound for `cjlF`: for `2 ≤ ℓ` and `1 ≤ i < ℓ`,
`(cjlF L (ℓ - 1))^16 * (ℓ - 1)^2 * (cjlF L i * cjlF L (ℓ - i)) < cjlF L ℓ`. -/
lemma cjlF_split_bound {L : ℕ} (hL : 1 ≤ L) {ℓ i : ℕ} (hℓ : 2 ≤ ℓ) (hi1 : 1 ≤ i) (hi2 : i < ℓ) :
    (cjlF L (ℓ - 1)) ^ 16 * (ℓ - 1) ^ 2 * (cjlF L i * cjlF L (ℓ - i)) < cjlF L ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  have h1 : cjlF L i ≤ cjlF L (m + 1) := cjlF_mono hL hi1 (by omega)
  have h2 : cjlF L (m + 2 - i) ≤ cjlF L (m + 1) := cjlF_mono hL (by omega) (by omega)
  have hmul : cjlF L i * cjlF L (m + 2 - i) ≤ cjlF L (m + 1) * cjlF L (m + 1) :=
    Nat.mul_le_mul h1 h2
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  calc
    (cjlF L (m + 1)) ^ 16 * (m + 1) ^ 2 * (cjlF L i * cjlF L (m + 2 - i))
        ≤ (cjlF L (m + 1)) ^ 16 * (m + 1) ^ 2 * (cjlF L (m + 1) * cjlF L (m + 1)) :=
          Nat.mul_le_mul_left _ hmul
    _ = (cjlF L (m + 1)) ^ 18 * (m + 1) ^ 2 := by ring
    _ < 1 + (cjlF L (m + 1)) ^ 18 * (m + 1) ^ 2 := by omega
    _ = cjlF L (m + 2) := rfl

/- ## Section 2: Simple Paths, Subpaths, and Path Reversal -/

/-- An ordered simple path of length `ℓ` in `G`. -/
def IsSimplePath {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (P : Fin (ℓ + 1) → V) : Prop :=
  Function.Injective P ∧ ∀ i : Fin ℓ, G.Adj (P i.castSucc) (P i.succ)

/-- Extract the subpath of `P` from index `i` to index `j` (`i ≤ j ≤ ℓ`). -/
def subPath {V : Type*} {ℓ : ℕ} (P : Fin (ℓ + 1) → V) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ ℓ) :
    Fin (j - i + 1) → V :=
  fun r => P ⟨i + r.val, by omega⟩

/-- Reverse a path of length `ℓ`. -/
def revPath {V : Type*} {ℓ : ℕ} (P : Fin (ℓ + 1) → V) : Fin (ℓ + 1) → V :=
  fun r => P ⟨ℓ - r.val, by omega⟩

lemma isSimplePath_congr {V : Type*} {G : SimpleGraph V} {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ = ℓ₂)
    {P₁ : Fin (ℓ₁ + 1) → V} {P₂ : Fin (ℓ₂ + 1) → V}
    (hP : ∀ (r₁ : Fin (ℓ₁ + 1)) (r₂ : Fin (ℓ₂ + 1)), r₁.val = r₂.val → P₁ r₁ = P₂ r₂) :
    IsSimplePath G ℓ₁ P₁ ↔ IsSimplePath G ℓ₂ P₂ := by
  subst hℓ
  have heq : P₁ = P₂ := funext fun r => hP r r rfl
  rw [heq]

/-- Every subpath of a simple path is a simple path. -/
lemma isSimplePath_subPath {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {P : Fin (ℓ + 1) → V}
    (hP : IsSimplePath G ℓ P) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ ℓ) :
    IsSimplePath G (j - i) (subPath P i j hij hj) := by
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ hr
    have h := hP.1 hr
    ext
    have hval : i + r₁.val = i + r₂.val := congrArg Fin.val h
    omega
  · intro r
    have hadj := hP.2 ⟨i + r.val, by omega⟩
    exact hadj

/-- Reversing a simple path produces a simple path. -/
lemma isSimplePath_revPath {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {P : Fin (ℓ + 1) → V}
    (hP : IsSimplePath G ℓ P) : IsSimplePath G ℓ (revPath P) := by
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ hr
    have h := hP.1 hr
    ext
    have hval : ℓ - r₁.val = ℓ - r₂.val := congrArg Fin.val h
    omega
  · intro r
    have hadj := hP.2 ⟨ℓ - 1 - r.val, by omega⟩
    have hsymm := hadj.symm
    have h1 : revPath P r.castSucc = P (⟨ℓ - 1 - r.val, by omega⟩ : Fin ℓ).succ := by
      simp only [revPath]
      congr 1
      exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    have h2 : revPath P r.succ = P (⟨ℓ - 1 - r.val, by omega⟩ : Fin ℓ).castSucc := by
      simp only [revPath]
      congr 1
      exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    rw [h1, h2]
    exact hsymm

@[simp]
lemma revPath_revPath {V : Type*} {ℓ : ℕ} (P : Fin (ℓ + 1) → V) :
    revPath (revPath P) = P := by
  funext r
  simp only [revPath]
  congr 1
  exact Fin.ext (by dsimp only; omega)

@[simp]
lemma revPath_zero {V : Type*} {ℓ : ℕ} (P : Fin (ℓ + 1) → V) :
    revPath P 0 = P (Fin.last ℓ) := by
  simp [revPath, Fin.last]

@[simp]
lemma revPath_last {V : Type*} {ℓ : ℕ} (P : Fin (ℓ + 1) → V) :
    revPath P (Fin.last ℓ) = P 0 := by
  simp [revPath, Fin.last]

/- ## Section 3: Admissible and `L`-Good Paths -/

open Classical in
/-- Recursively defines `IsGoodPath` for paths of length `ℓ`:
* `ℓ ≤ 1`: every simple path is both admissible and good.
* `ℓ ≥ 2`: `P` is admissible if `IsSimplePath G ℓ P` and every proper subpath (`j - i < ℓ`, `i < j`)
  is good; `P` is good if it is admissible and the number of admissible `ℓ`-paths from `P 0` to
  `P (Fin.last ℓ)` is at most `cjlF L ℓ`. -/
noncomputable def IsGoodPath {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℕ) :
    (ℓ : ℕ) → (Fin (ℓ + 1) → V) → Prop
  | 0, P => IsSimplePath G 0 P
  | 1, P => IsSimplePath G 1 P
  | ℓ + 2, P =>
      IsSimplePath G (ℓ + 2) P ∧
      (∀ (i j : ℕ) (hij : i < j) (hj : j ≤ ℓ + 2), j - i < ℓ + 2 →
        IsGoodPath G L (j - i) (subPath P i j (le_of_lt hij) hj)) ∧
      (Finset.univ.filter (fun Q : Fin (ℓ + 3) → V =>
        IsSimplePath G (ℓ + 2) Q ∧
        Q 0 = P 0 ∧ Q (Fin.last (ℓ + 2)) = P (Fin.last (ℓ + 2)) ∧
        (∀ (i j : ℕ) (hij : i < j) (hj : j ≤ ℓ + 2), j - i < ℓ + 2 →
          IsGoodPath G L (j - i) (subPath Q i j (le_of_lt hij) hj)))).card ≤ cjlF L (ℓ + 2)

/-- A simple `ℓ`-path is `L`-admissible if every proper subpath of length `≥ 1` is `L`-good. -/
def IsAdmissiblePath {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℕ)
    (ℓ : ℕ) (P : Fin (ℓ + 1) → V) : Prop :=
  IsSimplePath G ℓ P ∧
  ∀ (i j : ℕ) (hij : i < j) (hj : j ≤ ℓ), j - i < ℓ →
    IsGoodPath G L (j - i) (subPath P i j (le_of_lt hij) hj)

lemma isGoodPath_congr {V : Type*} [Fintype V] {G : SimpleGraph V} {L ℓ₁ ℓ₂ : ℕ}
    (hℓ : ℓ₁ = ℓ₂) {P₁ : Fin (ℓ₁ + 1) → V} {P₂ : Fin (ℓ₂ + 1) → V}
    (hP : ∀ (r₁ : Fin (ℓ₁ + 1)) (r₂ : Fin (ℓ₂ + 1)), r₁.val = r₂.val → P₁ r₁ = P₂ r₂) :
    IsGoodPath G L ℓ₁ P₁ ↔ IsGoodPath G L ℓ₂ P₂ := by
  subst hℓ
  have heq : P₁ = P₂ := funext fun r => hP r r rfl
  rw [heq]

lemma isAdmissiblePath_congr {V : Type*} [Fintype V] {G : SimpleGraph V} {L ℓ₁ ℓ₂ : ℕ}
    (hℓ : ℓ₁ = ℓ₂) {P₁ : Fin (ℓ₁ + 1) → V} {P₂ : Fin (ℓ₂ + 1) → V}
    (hP : ∀ (r₁ : Fin (ℓ₁ + 1)) (r₂ : Fin (ℓ₂ + 1)), r₁.val = r₂.val → P₁ r₁ = P₂ r₂) :
    IsAdmissiblePath G L ℓ₁ P₁ ↔ IsAdmissiblePath G L ℓ₂ P₂ := by
  subst hℓ
  have heq : P₁ = P₂ := funext fun r => hP r r rfl
  rw [heq]

/-- Every `L`-good path is `L`-admissible. -/
lemma isGoodPath_imp_isAdmissiblePath {V : Type*} [Fintype V] {G : SimpleGraph V} {L ℓ : ℕ}
    {P : Fin (ℓ + 1) → V} (h : IsGoodPath G L ℓ P) : IsAdmissiblePath G L ℓ P := by
  match ℓ with
  | 0 =>
    rw [IsGoodPath] at h
    exact ⟨h, fun i j hij hj _ => by omega⟩
  | 1 =>
    rw [IsGoodPath] at h
    exact ⟨h, fun i j hij hj hlt => by omega⟩
  | m + 2 =>
    rw [IsGoodPath] at h
    exact ⟨h.1, h.2.1⟩

open Classical in
/-- Characterization of `L`-good paths of length `ℓ ≥ 2` in terms of admissibility and the count
of admissible paths with the same endpoints. -/
lemma isGoodPath_iff_admissible_and_card {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℕ)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (P : Fin (ℓ + 1) → V) :
    IsGoodPath G L ℓ P ↔
      IsAdmissiblePath G L ℓ P ∧
      (Finset.univ.filter (fun Q : Fin (ℓ + 1) → V =>
        IsAdmissiblePath G L ℓ Q ∧ Q 0 = P 0 ∧ Q (Fin.last ℓ) = P (Fin.last ℓ))).card ≤
        cjlF L ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  rw [IsGoodPath]
  have hcard :
      (Finset.univ.filter (fun Q : Fin (m + 3) → V =>
        IsSimplePath G (m + 2) Q ∧
        Q 0 = P 0 ∧ Q (Fin.last (m + 2)) = P (Fin.last (m + 2)) ∧
        (∀ (i j : ℕ) (hij : i < j) (hj : j ≤ m + 2), j - i < m + 2 →
          IsGoodPath G L (j - i) (subPath Q i j (le_of_lt hij) hj)))).card =
      (Finset.univ.filter (fun Q : Fin (m + 2 + 1) → V =>
        IsAdmissiblePath G L (m + 2) Q ∧ Q 0 = P 0 ∧ Q (Fin.last (m + 2)) = P (Fin.last (m + 2)))).card := by
    refine Finset.card_bij (fun Q _ => Q) ?_ ?_ ?_
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
      exact ⟨⟨hQ.1, hQ.2.2.2⟩, hQ.2.1, hQ.2.2.1⟩
    · intro Q₁ _ Q₂ _ h; exact h
    · intro Q hQ
      refine ⟨Q, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
      exact ⟨hQ.1.1, hQ.2.1, hQ.2.2, hQ.1.2⟩
  constructor
  · intro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    exact hcard ▸ h3
  · intro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    exact hcard.symm ▸ h3

/-- Every subpath of length `≥ 1` of an `L`-good path is `L`-good. -/
lemma isGoodPath_subPath {V : Type*} [Fintype V] {G : SimpleGraph V} {L ℓ : ℕ}
    {P : Fin (ℓ + 1) → V} (hP : IsGoodPath G L ℓ P) {i j : ℕ} (hij : i < j) (hj : j ≤ ℓ) :
    IsGoodPath G L (j - i) (subPath P i j (le_of_lt hij) hj) := by
  by_cases hlt : j - i < ℓ
  · exact (isGoodPath_imp_isAdmissiblePath hP).2 i j hij hj hlt
  · have heq : j - i = ℓ := by omega
    have hi0 : i = 0 := by omega
    refine (isGoodPath_congr heq (P₁ := subPath P i j (le_of_lt hij) hj) (P₂ := P) ?_).mpr hP
    intro r₁ r₂ hr
    simp only [subPath]
    congr 1
    exact Fin.ext (by dsimp only; omega)

open Classical in
/-- If there exists an `L`-good `ℓ`-path (`ℓ ≥ 1`, `L ≥ 1`) from `u` to `v`, then the number of
`L`-admissible `ℓ`-paths from `u` to `v` is at most `cjlF L ℓ`. -/
lemma card_admissible_le_of_isGoodPath {V : Type*} [Fintype V] {G : SimpleGraph V} {L ℓ : ℕ}
    (hL : 1 ≤ L) (hℓ : 1 ≤ ℓ) {u v : V}
    (hex : ∃ P : Fin (ℓ + 1) → V, IsGoodPath G L ℓ P ∧ P 0 = u ∧ P (Fin.last ℓ) = v) :
    (Finset.univ.filter (fun Q : Fin (ℓ + 1) → V =>
      IsAdmissiblePath G L ℓ Q ∧ Q 0 = u ∧ Q (Fin.last ℓ) = v)).card ≤ cjlF L ℓ := by
  rcases hex with ⟨P, hP, hP0, hPlast⟩
  by_cases hℓ2 : 2 ≤ ℓ
  · have h := ((isGoodPath_iff_admissible_and_card G L hℓ2 P).mp hP).2
    simpa only [hP0, hPlast] using h
  · have hℓ1 : ℓ = 1 := by omega
    subst hℓ1
    have hsub :
        Finset.univ.filter (fun Q : Fin 2 → V =>
          IsAdmissiblePath G L 1 Q ∧ Q 0 = u ∧ Q (Fin.last 1) = v) ⊆ {P} := by
      intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      simp only [Finset.mem_singleton]
      funext r
      fin_cases r
      · exact hQ.2.1.trans hP0.symm
      · exact hQ.2.2.trans hPlast.symm
    calc
      (Finset.univ.filter (fun Q : Fin 2 → V =>
          IsAdmissiblePath G L 1 Q ∧ Q 0 = u ∧ Q (Fin.last 1) = v)).card
          ≤ ({P} : Finset (Fin 2 → V)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton P
      _ ≤ L := hL
      _ = cjlF L 1 := rfl

/-- Reversing an `L`-good path yields an `L`-good path. -/
lemma isGoodPath_revPath {V : Type*} [Fintype V] {G : SimpleGraph V} {L : ℕ} :
    ∀ {ℓ : ℕ} {P : Fin (ℓ + 1) → V}, IsGoodPath G L ℓ P → IsGoodPath G L ℓ (revPath P) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | h ℓ ih =>
    have hadm_rev : ∀ {Q : Fin (ℓ + 1) → V},
        IsAdmissiblePath G L ℓ Q → IsAdmissiblePath G L ℓ (revPath Q) := by
      intro Q hQ
      refine ⟨isSimplePath_revPath hQ.1, fun i j hij hj hlt => ?_⟩
      have hsub := hQ.2 (ℓ - j) (ℓ - i) (by omega) (by omega) (by omega)
      have hrev := ih ((ℓ - i) - (ℓ - j)) (by omega) hsub
      refine (isGoodPath_congr (by omega)
        (P₁ := subPath (revPath Q) i j (le_of_lt hij) hj)
        (P₂ := revPath (subPath Q (ℓ - j) (ℓ - i) (by omega) (by omega))) ?_).mpr hrev
      intro r₁ r₂ hr
      simp only [subPath, revPath]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    intro P hP
    match ℓ with
    | 0 =>
      rw [IsGoodPath] at hP ⊢
      exact isSimplePath_revPath hP
    | 1 =>
      rw [IsGoodPath] at hP ⊢
      exact isSimplePath_revPath hP
    | m + 2 =>
      classical
      rw [isGoodPath_iff_admissible_and_card G L (by omega)] at hP ⊢
      refine ⟨hadm_rev hP.1, ?_⟩
      have hcard_eq :
          (Finset.univ.filter (fun Q : Fin (m + 3) → V =>
            IsAdmissiblePath G L (m + 2) Q ∧
            Q 0 = revPath P 0 ∧ Q (Fin.last (m + 2)) = revPath P (Fin.last (m + 2)))).card =
          (Finset.univ.filter (fun Q : Fin (m + 3) → V =>
            IsAdmissiblePath G L (m + 2) Q ∧
            Q 0 = P 0 ∧ Q (Fin.last (m + 2)) = P (Fin.last (m + 2)))).card := by
        refine Finset.card_bij (fun Q _ => revPath Q) ?_ ?_ ?_
        · intro Q hQ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
          refine ⟨hadm_rev hQ.1, ?_, ?_⟩
          · rw [revPath_zero, hQ.2.2, revPath_last]
          · rw [revPath_last, hQ.2.1, revPath_zero]
        · intro Q₁ _ Q₂ _ hEq
          have := congrArg revPath hEq
          simpa only [revPath_revPath] using this
        · intro Q hQ
          refine ⟨revPath Q, ?_, revPath_revPath Q⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
          refine ⟨hadm_rev hQ.1, ?_, ?_⟩
          · rw [revPath_zero, hQ.2.2, revPath_zero]
          · rw [revPath_last, hQ.2.1, revPath_last]
      rw [hcard_eq]
      exact hP.2

/-- Reversing an `L`-admissible path yields an `L`-admissible path. -/
lemma isAdmissiblePath_revPath {V : Type*} [Fintype V] {G : SimpleGraph V} {L ℓ : ℕ}
    {P : Fin (ℓ + 1) → V} (hP : IsAdmissiblePath G L ℓ P) :
    IsAdmissiblePath G L ℓ (revPath P) := by
  refine ⟨isSimplePath_revPath hP.1, fun i j hij hj hlt => ?_⟩
  have hsub := hP.2 (ℓ - j) (ℓ - i) (by omega) (by omega) (by omega)
  have hrev := isGoodPath_revPath hsub
  refine (isGoodPath_congr (by omega)
    (P₁ := subPath (revPath P) i j (le_of_lt hij) hj)
    (P₂ := revPath (subPath P (ℓ - j) (ℓ - i) (by omega) (by omega))) ?_).mpr hrev
  intro r₁ r₂ hr
  simp only [subPath, revPath]
  congr 1
  exact Fin.ext (by dsimp only; omega)

/- ## Section 4: Forbidden Configuration `HasPsiKComplete` and `ℓ`-Bad Pairs -/

/-- `G` contains a copy of `Ψ^{(k)}(K_{M, M})`: two distinct hubs `w₁, w₂`, two disjoint
`M`-sets `a(Fin M) ⊆ N(w₁)` and `b(Fin M) ⊆ N(w₂)` disjoint from `{w₁, w₂}`, and for every
`(i, j) : Fin M × Fin M` a simple `k`-path `P i j` from `a i` to `b j` whose internal vertices
(`1 ≤ r ≤ k - 1`) are pairwise disjoint across distinct `(i, j)` and disjoint from
`{w₁, w₂} ∪ Im(a) ∪ Im(b)`. -/
def HasPsiKComplete {V : Type*} (G : SimpleGraph V) (k M : ℕ) : Prop :=
  ∃ (w₁ w₂ : V) (a b : Fin M → V) (P : Fin M → Fin M → Fin (k + 1) → V),
    w₁ ≠ w₂ ∧
    Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ≠ w₁ ∧ a i ≠ w₂ ∧ G.Adj w₁ (a i)) ∧
    (∀ j, b j ≠ w₁ ∧ b j ≠ w₂ ∧ G.Adj w₂ (b j)) ∧
    (∀ i j, a i ≠ b j) ∧
    (∀ i j, IsSimplePath G k (P i j) ∧ P i j 0 = a i ∧ P i j (Fin.last k) = b j) ∧
    (∀ i j (r : Fin (k + 1)), 0 < r.val → r.val < k →
      P i j r ≠ w₁ ∧ P i j r ≠ w₂ ∧ (∀ i', P i j r ≠ a i') ∧ (∀ j', P i j r ≠ b j')) ∧
    (∀ i₁ j₁ i₂ j₂ (r₁ r₂ : Fin (k + 1)),
      0 < r₁.val → r₁.val < k → 0 < r₂.val → r₂.val < k →
      P i₁ j₁ r₁ = P i₂ j₂ r₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ r₁ = r₂)

/-- Two distinct vertices `x, y` form an `ℓ`-bad pair if there are `(cjlF L (ℓ - 1))^16` pairwise
internally vertex-disjoint `L`-admissible `ℓ`-paths from `x` to `y`. -/
def IsEllBad {V : Type*} [Fintype V] (G : SimpleGraph V) (L ℓ : ℕ) (x y : V) : Prop :=
  x ≠ y ∧
  ∃ Q : Fin ((cjlF L (ℓ - 1)) ^ 16) → Fin (ℓ + 1) → V,
    (∀ t, IsAdmissiblePath G L ℓ (Q t) ∧ Q t 0 = x ∧ Q t (Fin.last ℓ) = y) ∧
    (∀ t₁ t₂ (r₁ r₂ : Fin (ℓ + 1)), t₁ ≠ t₂ →
      0 < r₁.val → r₁.val < ℓ → 0 < r₂.val → r₂.val < ℓ →
      Q t₁ r₁ ≠ Q t₂ r₂)

/-- `IsEllBad` is symmetric in `x` and `y`. -/
lemma isEllBad_symm {V : Type*} [Fintype V] {G : SimpleGraph V} {L ℓ : ℕ} {x y : V}
    (h : IsEllBad G L ℓ x y) : IsEllBad G L ℓ y x := by
  rcases h with ⟨hxy, Q, hQ, hdisj⟩
  refine ⟨hxy.symm, fun t => revPath (Q t), ?_, ?_⟩
  · intro t
    refine ⟨isAdmissiblePath_revPath (hQ t).1, ?_, ?_⟩
    · simp only [revPath_zero, (hQ t).2.2]
    · simp only [revPath_last, (hQ t).2.1]
  · intro t₁ t₂ r₁ r₂ ht hr₁0 hr₁l hr₂0 hr₂l
    exact hdisj t₁ t₂ ⟨ℓ - r₁.val, by omega⟩ ⟨ℓ - r₂.val, by omega⟩ ht
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)

/-- Lemma 1: Any `L`-admissible `ℓ`-path (`ℓ ≥ 2`, `L ≥ 1`) that is not `L`-good has `ℓ`-bad
endpoints. -/
lemma many_disjoint_of_admissible_not_good {V : Type*} [Fintype V] {G : SimpleGraph V} {L ℓ : ℕ}
    (hL : 1 ≤ L) (hℓ : 2 ≤ ℓ) {P : Fin (ℓ + 1) → V}
    (hAdm : IsAdmissiblePath G L ℓ P) (hNotGood : ¬ IsGoodPath G L ℓ P) :
    IsEllBad G L ℓ (P 0) (P (Fin.last ℓ)) := by
  classical
  set u := P 0
  set v := P (Fin.last ℓ)
  have huv : u ≠ v := by
    intro h
    have hinj := hAdm.1.1 h
    have hval : (0 : Fin (ℓ + 1)).val = (Fin.last ℓ).val := congrArg Fin.val hinj
    simp only [Fin.val_zero, Fin.val_last] at hval
    omega
  set 𝒜 : Finset (Fin (ℓ + 1) → V) :=
    Finset.univ.filter (fun Q => IsAdmissiblePath G L ℓ Q ∧ Q 0 = u ∧ Q (Fin.last ℓ) = v)
  have h𝒜_gt : cjlF L ℓ < 𝒜.card := by
    by_contra hle
    push Not at hle
    exact hNotGood ((isGoodPath_iff_admissible_and_card G L hℓ P).mpr ⟨hAdm, hle⟩)
  set ℱ : Finset (Finset (Fin (ℓ + 1) → V)) :=
    𝒜.powerset.filter (fun M =>
      ∀ Q₁ ∈ M, ∀ Q₂ ∈ M, Q₁ ≠ Q₂ →
        ∀ (r₁ r₂ : Fin (ℓ + 1)), 0 < r₁.val → r₁.val < ℓ → 0 < r₂.val → r₂.val < ℓ →
          Q₁ r₁ ≠ Q₂ r₂)
  have hℱ_ne : ℱ.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset 𝒜, ?_⟩⟩
    intro Q₁ hQ₁
    exact (Finset.notMem_empty Q₁ hQ₁).elim
  obtain ⟨ℳ, hℳ_mem, hℳ_max⟩ := Finset.exists_max_image ℱ Finset.card hℱ_ne
  have hℳ_sub : ℳ ⊆ 𝒜 := Finset.mem_powerset.mp (Finset.mem_filter.mp hℳ_mem).1
  have hℳ_disj := (Finset.mem_filter.mp hℳ_mem).2
  have hℳ_card : (cjlF L (ℓ - 1)) ^ 16 ≤ ℳ.card := by
    by_contra hlt
    push Not at hlt
    set IntIdx : Finset (Fin (ℓ + 1)) :=
      Finset.univ.filter (fun r : Fin (ℓ + 1) => 0 < r.val ∧ r.val < ℓ)
    have hIntIdx_card : IntIdx.card ≤ ℓ - 1 := by
      have hinj : IntIdx.card ≤ (Finset.univ : Finset (Fin (ℓ - 1))).card := by
        refine Finset.card_le_card_of_injOn (fun r => ⟨min (r.val - 1) (ℓ - 2), by omega⟩) ?_ ?_
        · intro r _; exact Finset.mem_univ _
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_coe, IntIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
          have hv : min (r₁.val - 1) (ℓ - 2) = min (r₂.val - 1) (ℓ - 2) := congrArg Fin.val heq
          exact Fin.ext (by omega)
      simpa using hinj
    set W : Finset V := ℳ.biUnion (fun Q => IntIdx.image Q)
    have hW_card : W.card ≤ ℳ.card * (ℓ - 1) := by
      calc
        W.card ≤ ∑ Q ∈ ℳ, (IntIdx.image Q).card := Finset.card_biUnion_le
        _ ≤ ∑ _Q ∈ ℳ, IntIdx.card := Finset.sum_le_sum fun Q _ => Finset.card_image_le
        _ = ℳ.card * IntIdx.card := by simp
        _ ≤ ℳ.card * (ℓ - 1) := Nat.mul_le_mul_left _ hIntIdx_card
    have hcover : 𝒜 ⊆ (W ×ˢ IntIdx).biUnion (fun wr => 𝒜.filter (fun Q => Q wr.2 = wr.1)) := by
      intro Q hQ
      by_cases hQℳ : Q ∈ ℳ
      · set r₁ : Fin (ℓ + 1) := ⟨1, by omega⟩
        have hr₁ : r₁ ∈ IntIdx := by
          simp only [IntIdx, Finset.mem_filter, Finset.mem_univ, true_and, r₁]
          omega
        have hw : Q r₁ ∈ W :=
          Finset.mem_biUnion.mpr ⟨Q, hQℳ, Finset.mem_image.mpr ⟨r₁, hr₁, rfl⟩⟩
        exact Finset.mem_biUnion.mpr
          ⟨(Q r₁, r₁), Finset.mem_product.mpr ⟨hw, hr₁⟩, Finset.mem_filter.mpr ⟨hQ, rfl⟩⟩
      · by_contra hnot
        have hmiss : ∀ r ∈ IntIdx, Q r ∉ W := by
          intro r hr hQrW
          exact hnot (Finset.mem_biUnion.mpr
            ⟨(Q r, r), Finset.mem_product.mpr ⟨hQrW, hr⟩, Finset.mem_filter.mpr ⟨hQ, rfl⟩⟩)
        have hins_mem : insert Q ℳ ∈ ℱ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hQ hℳ_sub), ?_⟩
          intro Q₁ hQ₁ Q₂ hQ₂ hne r₁ r₂ hr₁0 hr₁l hr₂0 hr₂l
          have hr₁ : r₁ ∈ IntIdx := by
            simp only [IntIdx, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hr₁0, hr₁l⟩
          have hr₂ : r₂ ∈ IntIdx := by
            simp only [IntIdx, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hr₂0, hr₂l⟩
          rcases Finset.mem_insert.mp hQ₁ with rfl | hQ₁ℳ
          · rcases Finset.mem_insert.mp hQ₂ with rfl | hQ₂ℳ
            · exact (hne rfl).elim
            · intro heq
              have hmemW : Q₁ r₁ ∈ W := by
                rw [heq]
                exact Finset.mem_biUnion.mpr ⟨Q₂, hQ₂ℳ, Finset.mem_image.mpr ⟨r₂, hr₂, rfl⟩⟩
              exact hmiss r₁ hr₁ hmemW
          · rcases Finset.mem_insert.mp hQ₂ with rfl | hQ₂ℳ
            · intro heq
              have hmemW : Q₂ r₂ ∈ W := by
                rw [← heq]
                exact Finset.mem_biUnion.mpr ⟨Q₁, hQ₁ℳ, Finset.mem_image.mpr ⟨r₁, hr₁, rfl⟩⟩
              exact hmiss r₂ hr₂ hmemW
            · exact hℳ_disj Q₁ hQ₁ℳ Q₂ hQ₂ℳ hne r₁ r₂ hr₁0 hr₁l hr₂0 hr₂l
        have hle_max := hℳ_max (insert Q ℳ) hins_mem
        rw [Finset.card_insert_of_notMem hQℳ] at hle_max
        omega
    have hfiber : ∀ wr ∈ W ×ˢ IntIdx,
        (𝒜.filter (fun Q => Q wr.2 = wr.1)).card ≤ (cjlF L (ℓ - 1)) * (cjlF L (ℓ - 1)) := by
      intro wr hwr
      rcases wr with ⟨w, r⟩
      have hr := (Finset.mem_product.mp hwr).2
      simp only [IntIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      set ℬ := 𝒜.filter (fun Q => Q r = w)
      by_cases hℬne : ℬ.Nonempty
      · rcases hℬne with ⟨Q₀, hQ₀⟩
        simp only [ℬ, 𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hQ₀
        set 𝒜₁ : Finset (Fin (r.val + 1) → V) :=
          Finset.univ.filter (fun R => IsAdmissiblePath G L r.val R ∧ R 0 = u ∧ R (Fin.last r.val) = w)
        set 𝒜₂ : Finset (Fin (ℓ - r.val + 1) → V) :=
          Finset.univ.filter (fun R =>
            IsAdmissiblePath G L (ℓ - r.val) R ∧ R 0 = w ∧ R (Fin.last (ℓ - r.val)) = v)
        have hℬ_le : ℬ.card ≤ (𝒜₁ ×ˢ 𝒜₂).card := by
          refine Finset.card_le_card_of_injOn
            (fun Q => (subPath Q 0 r.val (Nat.zero_le _) (le_of_lt hr.2),
                       subPath Q r.val ℓ (le_of_lt hr.2) le_rfl)) ?_ ?_
          · intro Q hQ
            simp only [Finset.mem_coe, ℬ, 𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
            refine Finset.mem_product.mpr ⟨?_, ?_⟩
            · simp only [𝒜₁, Finset.mem_filter, Finset.mem_univ, true_and]
              have hgood1 : IsGoodPath G L (r.val - 0)
                  (subPath Q 0 r.val (Nat.zero_le _) (le_of_lt hr.2)) :=
                hQ.1.1.2 0 r.val hr.1 (le_of_lt hr.2) (by omega)
              refine ⟨isGoodPath_imp_isAdmissiblePath hgood1, ?_, ?_⟩
              · simpa [subPath] using hQ.1.2.1
              · simp only [subPath, Fin.val_last, Nat.zero_add]
                exact hQ.2
            · simp only [𝒜₂, Finset.mem_filter, Finset.mem_univ, true_and]
              have hgood2 : IsGoodPath G L (ℓ - r.val)
                  (subPath Q r.val ℓ (le_of_lt hr.2) le_rfl) :=
                hQ.1.1.2 r.val ℓ hr.2 le_rfl (by omega)
              refine ⟨isGoodPath_imp_isAdmissiblePath hgood2, ?_, ?_⟩
              · simp only [subPath, Fin.val_zero, Nat.add_zero]
                exact hQ.2
              · simp only [subPath, Fin.val_last]
                convert hQ.1.2.2 using 2
                exact Fin.ext (by simp only [Fin.val_last]; omega)
          · intro Q₁ _ Q₂ _ heq
            rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
            funext s
            by_cases hs : s.val ≤ r.val
            · have h1 := congrFun heq1 ⟨s.val, by omega⟩
              simpa [subPath] using h1
            · have h2 := congrFun heq2 ⟨s.val - r.val, by omega⟩
              simp only [subPath] at h2
              convert h2 using 2 <;> exact Fin.ext (by dsimp only; omega)
        have h𝒜₁_le : 𝒜₁.card ≤ cjlF L r.val := by
          refine card_admissible_le_of_isGoodPath hL (by omega) ⟨subPath Q₀ 0 r.val (Nat.zero_le _) (le_of_lt hr.2), ?_, ?_, ?_⟩
          · exact hQ₀.1.1.2 0 r.val hr.1 (le_of_lt hr.2) (by omega)
          · simpa [subPath] using hQ₀.1.2.1
          · simp only [subPath, Fin.val_last, Nat.zero_add]; exact hQ₀.2
        have h𝒜₂_le : 𝒜₂.card ≤ cjlF L (ℓ - r.val) := by
          refine card_admissible_le_of_isGoodPath hL (by omega) ⟨subPath Q₀ r.val ℓ (le_of_lt hr.2) le_rfl, ?_, ?_, ?_⟩
          · exact hQ₀.1.1.2 r.val ℓ hr.2 le_rfl (by omega)
          · simp only [subPath, Fin.val_zero, Nat.add_zero]; exact hQ₀.2
          · simp only [subPath, Fin.val_last]
            convert hQ₀.1.2.2 using 2
            exact Fin.ext (by simp only [Fin.val_last]; omega)
        calc
          ℬ.card ≤ 𝒜₁.card * 𝒜₂.card := by simpa [Finset.card_product] using hℬ_le
          _ ≤ cjlF L r.val * cjlF L (ℓ - r.val) := Nat.mul_le_mul h𝒜₁_le h𝒜₂_le
          _ ≤ cjlF L (ℓ - 1) * cjlF L (ℓ - 1) :=
            Nat.mul_le_mul (cjlF_mono hL (by omega) (by omega)) (cjlF_mono hL (by omega) (by omega))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hℬne, Finset.card_empty]
        exact Nat.zero_le _
    have h𝒜_le : 𝒜.card ≤ (cjlF L (ℓ - 1)) ^ 16 * (ℓ - 1) ^ 2 *
        (cjlF L (ℓ - 1) * cjlF L (ℓ - 1)) := by
      calc
        𝒜.card ≤ ((W ×ˢ IntIdx).biUnion (fun wr => 𝒜.filter (fun Q => Q wr.2 = wr.1))).card :=
          Finset.card_le_card hcover
        _ ≤ ∑ wr ∈ W ×ˢ IntIdx, (𝒜.filter (fun Q => Q wr.2 = wr.1)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _wr ∈ W ×ˢ IntIdx, (cjlF L (ℓ - 1) * cjlF L (ℓ - 1)) :=
          Finset.sum_le_sum hfiber
        _ = W.card * IntIdx.card * (cjlF L (ℓ - 1) * cjlF L (ℓ - 1)) := by
          simp [Finset.card_product]
        _ ≤ (ℳ.card * (ℓ - 1)) * (ℓ - 1) * (cjlF L (ℓ - 1) * cjlF L (ℓ - 1)) := by
          gcongr
        _ ≤ ((cjlF L (ℓ - 1)) ^ 16 * (ℓ - 1)) * (ℓ - 1) * (cjlF L (ℓ - 1) * cjlF L (ℓ - 1)) := by
          have : ℳ.card ≤ (cjlF L (ℓ - 1)) ^ 16 := le_of_lt hlt
          gcongr
        _ = (cjlF L (ℓ - 1)) ^ 16 * (ℓ - 1) ^ 2 * (cjlF L (ℓ - 1) * cjlF L (ℓ - 1)) := by
          ring
    have hsplit : (cjlF L (ℓ - 1)) ^ 16 * (ℓ - 1) ^ 2 *
        (cjlF L (ℓ - 1) * cjlF L (ℓ - 1)) < cjlF L ℓ := by
      obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      calc
        (cjlF L (m + 1)) ^ 16 * (m + 1) ^ 2 * (cjlF L (m + 1) * cjlF L (m + 1))
            = (cjlF L (m + 1)) ^ 18 * (m + 1) ^ 2 := by ring
        _ < 1 + (cjlF L (m + 1)) ^ 18 * (m + 1) ^ 2 := by omega
        _ = cjlF L (m + 2) := rfl
    omega
  obtain ⟨ℳ', hℳ'_sub, hℳ'_card⟩ := Finset.exists_subset_card_eq hℳ_card
  let e := ℳ'.equivFinOfCardEq hℳ'_card
  refine ⟨huv, fun t => (e.symm t).val, ?_, ?_⟩
  · intro t
    have hmem : (e.symm t).val ∈ 𝒜 := hℳ_sub (hℳ'_sub (e.symm t).property)
    simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · intro t₁ t₂ r₁ r₂ hne hr₁0 hr₁l hr₂0 hr₂l
    have hval_ne : (e.symm t₁).val ≠ (e.symm t₂).val := by
      intro heq
      exact hne (e.symm.injective (Subtype.ext heq))
    exact hℳ_disj _ (hℳ'_sub (e.symm t₁).property) _ (hℳ'_sub (e.symm t₂).property)
      hval_ne r₁ r₂ hr₁0 hr₁l hr₂0 hr₂l

/- ## Section 5: Elementary Path Counting and Discrete Jensen Helper -/

open Classical in
/-- In a graph of maximum degree at most `D`, there are at most `D ^ m` simple `m`-paths starting
at a fixed vertex `u`. -/
lemma card_simplePaths_from_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v : V, G.degree v ≤ D)
    (u : V) (m : ℕ) :
    (Finset.univ.filter (fun P : Fin (m + 1) → V => IsSimplePath G m P ∧ P 0 = u)).card ≤ D ^ m := by
  induction m with
  | zero =>
    have hsub : Finset.univ.filter (fun P : Fin 1 → V => IsSimplePath G 0 P ∧ P 0 = u) ⊆
        {fun _ : Fin 1 => u} := by
      intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      simp only [Finset.mem_singleton]
      funext r
      fin_cases r
      exact hP.2
    calc
      (Finset.univ.filter (fun P : Fin 1 → V => IsSimplePath G 0 P ∧ P 0 = u)).card
          ≤ ({fun _ : Fin 1 => u} : Finset (Fin 1 → V)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ = D ^ 0 := by simp
  | succ m ih =>
    set 𝒮 := Finset.univ.filter (fun P : Fin (m + 1) → V => IsSimplePath G m P ∧ P 0 = u)
    set 𝒯 := Finset.univ.filter (fun P : Fin (m + 2) → V => IsSimplePath G (m + 1) P ∧ P 0 = u)
    have hinj : 𝒯.card ≤ (𝒮.sigma (fun Q => G.neighborFinset (Q (Fin.last m)))).card := by
      refine Finset.card_le_card_of_injOn
        (fun P => ⟨subPath P 0 m (Nat.zero_le m) (Nat.le_succ m), P (Fin.last (m + 1))⟩) ?_ ?_
      · intro P hP
        simp only [Finset.mem_coe, 𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨isSimplePath_subPath hP.1 0 m (Nat.zero_le m) (Nat.le_succ m), ?_⟩
          simpa [subPath] using hP.2
        · rw [SimpleGraph.mem_neighborFinset]
          dsimp only
          have hadj := hP.1.2 (Fin.last m)
          have h1 : subPath P 0 m (Nat.zero_le m) (Nat.le_succ m) (Fin.last m) =
              P (Fin.last m).castSucc := by
            simp only [subPath]
            congr 1
            exact Fin.ext (by simp)
          rw [h1]
          exact hadj
      · intro P₁ _ P₂ _ heq
        have h1 : subPath P₁ 0 m (Nat.zero_le m) (Nat.le_succ m) =
            subPath P₂ 0 m (Nat.zero_le m) (Nat.le_succ m) := congrArg Sigma.fst heq
        have h2 : P₁ (Fin.last (m + 1)) = P₂ (Fin.last (m + 1)) := by
          have := congrArg Sigma.snd heq
          simpa using this
        funext r
        by_cases hr : r.val ≤ m
        · have := congrFun h1 ⟨r.val, by omega⟩
          simpa [subPath] using this
        · have hrl : r = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hrl]
          exact h2
    calc
      𝒯.card ≤ ∑ Q ∈ 𝒮, (G.neighborFinset (Q (Fin.last m))).card := by
        simpa [Finset.card_sigma] using hinj
      _ = ∑ Q ∈ 𝒮, G.degree (Q (Fin.last m)) := by
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ∑ _Q ∈ 𝒮, D := Finset.sum_le_sum fun Q _ => hD _
      _ = 𝒮.card * D := by simp
      _ ≤ D ^ m * D := Nat.mul_le_mul_right D ih
      _ = D ^ (m + 1) := by rw [pow_succ]

open Classical in
/-- In a graph of maximum degree at most `D`, there are at most `D ^ (m - 1)` simple `m`-paths
starting at `u` and visiting a prescribed vertex `z` at a positive index `pos`. -/
lemma card_simplePaths_from_hitting_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v : V, G.degree v ≤ D)
    (u z : V) (m : ℕ) (pos : Fin (m + 1)) (hpos : 0 < pos.val) :
    (Finset.univ.filter (fun P : Fin (m + 1) → V =>
      IsSimplePath G m P ∧ P 0 = u ∧ P pos = z)).card ≤ D ^ (m - 1) := by
  set 𝒮₁ := Finset.univ.filter (fun P : Fin ((pos.val - 1) + 1) → V =>
    IsSimplePath G (pos.val - 1) P ∧ P 0 = u)
  set 𝒮₂ := Finset.univ.filter (fun P : Fin ((m - pos.val) + 1) → V =>
    IsSimplePath G (m - pos.val) P ∧ P 0 = z)
  set 𝒯 := Finset.univ.filter (fun P : Fin (m + 1) → V =>
    IsSimplePath G m P ∧ P 0 = u ∧ P pos = z)
  have hle : 𝒯.card ≤ (𝒮₁ ×ˢ 𝒮₂).card := by
    refine Finset.card_le_card_of_injOn
      (fun P => (subPath P 0 (pos.val - 1) (Nat.zero_le _) (by omega),
                 subPath P pos.val m (by omega) le_rfl)) ?_ ?_
    · intro P hP
      simp only [Finset.mem_coe, 𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [𝒮₁, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨isSimplePath_subPath hP.1 0 (pos.val - 1) (Nat.zero_le _) (by omega), ?_⟩
        simpa [subPath] using hP.2.1
      · simp only [𝒮₂, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨isSimplePath_subPath hP.1 pos.val m (by omega) le_rfl, ?_⟩
        simp only [subPath, Fin.val_zero, Nat.add_zero]
        exact hP.2.2
    · intro P₁ _ P₂ _ heq
      rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
      funext r
      by_cases hr : r.val < pos.val
      · have := congrFun heq1 ⟨r.val, by omega⟩
        simpa [subPath] using this
      · have := congrFun heq2 ⟨r.val - pos.val, by omega⟩
        simp only [subPath] at this
        convert this using 2 <;> exact Fin.ext (by dsimp only; omega)
  calc
    𝒯.card ≤ 𝒮₁.card * 𝒮₂.card := by simpa [Finset.card_product] using hle
    _ ≤ D ^ (pos.val - 1) * D ^ (m - pos.val) :=
      Nat.mul_le_mul (card_simplePaths_from_le G hD u (pos.val - 1))
        (card_simplePaths_from_le G hD z (m - pos.val))
    _ = D ^ ((pos.val - 1) + (m - pos.val)) := (pow_add D _ _).symm
    _ = D ^ (m - 1) := by congr 1; omega

/-- Helper: if `2 * t ≤ n`, then `n ^ k ≤ 2 ^ k * n.descFactorial k` for all `k ≤ t`. -/
private lemma pow_le_two_pow_mul_descFactorial {n t : ℕ} (hn : 2 * t ≤ n) :
    ∀ k ≤ t, n ^ k ≤ 2 ^ k * n.descFactorial k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    rw [pow_succ, pow_succ, Nat.descFactorial_succ]
    have hstep : n ≤ 2 * (n - k) := by omega
    calc
      n ^ k * n ≤ (2 ^ k * n.descFactorial k) * (2 * (n - k)) :=
        Nat.mul_le_mul ih' hstep
      _ = 2 ^ k * 2 * ((n - k) * n.descFactorial k) := by ring

/-- Helper: discrete power-mean inequality `(∑ x ∈ s, f x) ^ t ≤ s.card ^ (t - 1) * ∑ x ∈ s, (f x) ^ t`
for `t ≥ 1`. -/
private lemma sum_pow_le_card_pow_mul_sum_pow {α : Type*} (s : Finset α) (f : α → ℕ)
    {t : ℕ} (ht : 1 ≤ t) :
    (∑ x ∈ s, f x) ^ t ≤ s.card ^ (t - 1) * ∑ x ∈ s, (f x) ^ t := by
  by_cases hs : s.Nonempty
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    have hconv := (convexOn_pow t).map_sum_le
      (t := s) (w := fun _ => ((s.card : ℝ)⁻¹)) (p := fun x => (f x : ℝ))
      (fun _ _ => inv_nonneg.mpr hcard_pos.le)
      (by simp [hcard_pos.ne'])
      (fun _ _ => Set.mem_Ici.mpr (Nat.cast_nonneg _))
    simp only [smul_eq_mul] at hconv
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hcard_pos.le t)
    have hlhs : (s.card : ℝ) ^ t * (((s.card : ℝ)⁻¹) ^ t * (∑ x ∈ s, (f x : ℝ)) ^ t) =
        (∑ x ∈ s, (f x : ℝ)) ^ t := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hcard_pos.ne', one_pow, one_mul]
    have hrhs : (s.card : ℝ) ^ t * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, (f x : ℝ) ^ t) =
        (s.card : ℝ) ^ (t - 1) * ∑ x ∈ s, (f x : ℝ) ^ t := by
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      rw [← mul_assoc, mul_assoc ((s.card : ℝ) ^ m), mul_inv_cancel₀ hcard_pos.ne', mul_one]
    rw [hlhs, hrhs] at hmul
    exact_mod_cast hmul
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [zero_pow (by omega : t ≠ 0)]

/-- Helper: the number of injective functions `Fin t → β` taking values in a finset `S` equals
`S.card.descFactorial t`. -/
private lemma card_injFuns_eq_descFactorial {β : Type*} [DecidableEq β] (t : ℕ) (S : Finset β) :
    ((Fintype.piFinset (fun _ : Fin t => S)).filter Function.Injective).card =
      S.card.descFactorial t := by
  induction t with
  | zero =>
    have heq : (Fintype.piFinset (fun _ : Fin 0 => S)).filter Function.Injective = {Fin.elim0} := by
      ext φ
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · rintro rfl; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [heq, Finset.card_singleton, Nat.descFactorial_zero]
  | succ t ih =>
    set I_t := (Fintype.piFinset (fun _ : Fin t => S)).filter Function.Injective
    set I_s := (Fintype.piFinset (fun _ : Fin (t + 1) => S)).filter Function.Injective
    have hbij : I_s.card = (I_t.sigma (fun ψ => S \ Finset.univ.image ψ)).card := by
      refine Finset.card_bij
        (fun φ _ => ⟨fun i : Fin t => φ i.castSucc, φ (Fin.last t)⟩) ?_ ?_ ?_
      · intro φ hφ
        simp only [I_s, Finset.mem_filter, Fintype.mem_piFinset] at hφ
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · simp only [I_t, Finset.mem_filter, Fintype.mem_piFinset]
          exact ⟨fun i => hφ.1 i.castSucc, hφ.2.comp (Fin.castSucc_injective t)⟩
        · refine Finset.mem_sdiff.mpr ⟨hφ.1 (Fin.last t), ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i (hφ.2 hi)
      · intro φ₁ _ φ₂ _ heq
        have h1 : (fun i : Fin t => φ₁ i.castSucc) = (fun i : Fin t => φ₂ i.castSucc) :=
          congrArg Sigma.fst heq
        have h2 : φ₁ (Fin.last t) = φ₂ (Fin.last t) := by
          have := congrArg Sigma.snd heq
          simpa using this
        funext i
        refine Fin.lastCases h2 (fun j => congrFun h1 j) i
      · intro p hp
        rcases p with ⟨ψ, y⟩
        rw [Finset.mem_sigma] at hp
        rcases hp with ⟨hψ, hy⟩
        simp only [I_t, Finset.mem_filter, Fintype.mem_piFinset] at hψ
        rw [Finset.mem_sdiff] at hy
        refine ⟨Fin.snoc ψ y, ?_, ?_⟩
        · simp only [I_s, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa [Fin.snoc_last] using hy.1
            · intro j; simpa [Fin.snoc_castSucc] using hψ.1 j
          · intro i₁ i₂
            refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
            · refine Fin.lastCases (fun _ => rfl) (fun j₂ h => ?_) i₂
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
              exact (hy.2 (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, h.symm⟩)).elim
            · refine Fin.lastCases (fun h => ?_) (fun j₂ h => ?_) i₂
              · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                exact (hy.2 (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, h⟩)).elim
              · simp only [Fin.snoc_castSucc] at h
                exact congrArg Fin.castSucc (hψ.2 h)
        · apply Sigma.ext
          · funext i; simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
    rw [hbij, Finset.card_sigma]
    have hconst : ∀ ψ ∈ I_t, (S \ Finset.univ.image ψ).card = S.card - t := by
      intro ψ hψ
      simp only [I_t, Finset.mem_filter, Fintype.mem_piFinset] at hψ
      have hsub : Finset.univ.image ψ ⊆ S := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact hψ.1 i
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hψ.2,
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ih,
      Nat.descFactorial_succ, mul_comm]

/-- Cardinality of filtered finsets is invariant under pointwise equivalence of predicates,
independent of `DecidablePred` instances. -/
private lemma card_filter_eq_of_iff {α : Type*} (s : Finset α) {p q : α → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card := by
  refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ heq => heq) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, (h x hx.1).mp hx.2⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨x, Finset.mem_filter.mpr ⟨hx.1, (h x hx.1).mpr hx.2⟩, rfl⟩

open Classical in
/-- Discrete Jensen / Kővári–Sós–Turán helper: if the average degree from `X` into `Y` is at
least `Y.card / C` and `4 * t * C ≤ Y.card`, then there exists a `t`-subset `T ⊆ Y` whose common
neighborhood in `X` has size at least `X.card / (4 * C) ^ t`. -/
lemma jensen_choose_exists {α β : Type*} (X : Finset α) (Y : Finset β)
    (R : α → β → Prop) (t C : ℕ) (ht : 1 ≤ t) (hC : 1 ≤ C)
    (hY : 4 * t * C ≤ Y.card)
    (havg : X.card * Y.card ≤ C * ∑ x ∈ X, (Y.filter (R x)).card) :
    ∃ T : Finset β, T ⊆ Y ∧ T.card = t ∧
      X.card ≤ (4 * C) ^ t * (X.filter (fun x => ∀ y ∈ T, R x y)).card := by
  by_cases hXne : X.Nonempty
  · have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
    have hYpos : 0 < Y.card := by
      have : 4 ≤ 4 * t * C := by nlinarith
      omega
    let d : α → ℕ := fun x => (Y.filter (R x)).card
    set X_hi := X.filter (fun x => Y.card ≤ 2 * C * d x)
    set X_lo := X.filter (fun x => ¬ (Y.card ≤ 2 * C * d x))
    have hsum_hi : X.card * Y.card ≤ 2 * C * ∑ x ∈ X_hi, d x := by
      have hsplit : ∑ x ∈ X, d x = ∑ x ∈ X_hi, d x + ∑ x ∈ X_lo, d x :=
        (Finset.sum_filter_add_sum_filter_not X (fun x => Y.card ≤ 2 * C * d x) d).symm
      have hlo : 2 * C * ∑ x ∈ X_lo, d x ≤ X.card * Y.card := by
        calc
          2 * C * ∑ x ∈ X_lo, d x = ∑ x ∈ X_lo, 2 * C * d x := by rw [Finset.mul_sum]
          _ ≤ ∑ _x ∈ X_lo, Y.card := by
            refine Finset.sum_le_sum fun x hx => ?_
            simp only [X_lo, Finset.mem_filter] at hx
            omega
          _ = X_lo.card * Y.card := by simp
          _ ≤ X.card * Y.card := Nat.mul_le_mul_right Y.card (Finset.card_filter_le _ _)
      have h2 : 2 * (X.card * Y.card) ≤ 2 * C * ∑ x ∈ X_hi, d x + 2 * C * ∑ x ∈ X_lo, d x := by
        calc
          2 * (X.card * Y.card) ≤ 2 * (C * ∑ x ∈ X, d x) := Nat.mul_le_mul_left 2 havg
          _ = 2 * C * (∑ x ∈ X_hi, d x + ∑ x ∈ X_lo, d x) := by rw [hsplit]; ring
          _ = 2 * C * ∑ x ∈ X_hi, d x + 2 * C * ∑ x ∈ X_lo, d x := by ring
      omega
    have hdesc_hi : ∀ x ∈ X_hi, (d x) ^ t ≤ 2 ^ t * (d x).descFactorial t := by
      intro x hx
      simp only [X_hi, Finset.mem_filter] at hx
      have hdx : 2 * t ≤ d x := by
        have : 2 * C * (2 * t) ≤ 2 * C * d x := by
          calc
            2 * C * (2 * t) = 4 * t * C := by ring
            _ ≤ Y.card := hY
            _ ≤ 2 * C * d x := hx.2
        exact Nat.le_of_mul_le_mul_left this (by omega)
      exact pow_le_two_pow_mul_descFactorial hdx t le_rfl
    have hsum_desc : X.card * Y.card ^ t ≤
        (4 * C) ^ t * ∑ x ∈ X_hi, (d x).descFactorial t := by
      have h1 : (X.card * Y.card) ^ t ≤ (2 * C) ^ t * (∑ x ∈ X_hi, d x) ^ t := by
        simpa [mul_pow] using Nat.pow_le_pow_left hsum_hi t
      have h2 : (∑ x ∈ X_hi, d x) ^ t ≤ X.card ^ (t - 1) * ∑ x ∈ X_hi, (d x) ^ t := by
        calc
          (∑ x ∈ X_hi, d x) ^ t ≤ X_hi.card ^ (t - 1) * ∑ x ∈ X_hi, (d x) ^ t :=
            sum_pow_le_card_pow_mul_sum_pow X_hi d ht
          _ ≤ X.card ^ (t - 1) * ∑ x ∈ X_hi, (d x) ^ t :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_filter_le _ _) _)
      have h3 : ∑ x ∈ X_hi, (d x) ^ t ≤ 2 ^ t * ∑ x ∈ X_hi, (d x).descFactorial t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hdesc_hi
      have hcomb : X.card ^ (t - 1) * (X.card * Y.card ^ t) ≤
          X.card ^ (t - 1) * ((4 * C) ^ t * ∑ x ∈ X_hi, (d x).descFactorial t) := by
        have hpowX : X.card ^ (t - 1) * X.card = X.card ^ t := by
          obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
          simp [pow_succ]
        calc
          X.card ^ (t - 1) * (X.card * Y.card ^ t)
              = (X.card * Y.card) ^ t := by rw [mul_pow, ← mul_assoc, hpowX]
          _ ≤ (2 * C) ^ t * (X.card ^ (t - 1) * ∑ x ∈ X_hi, (d x) ^ t) :=
              le_trans h1 (Nat.mul_le_mul_left _ h2)
          _ ≤ (2 * C) ^ t * (X.card ^ (t - 1) * (2 ^ t * ∑ x ∈ X_hi, (d x).descFactorial t)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
          _ = X.card ^ (t - 1) * ((4 * C) ^ t * ∑ x ∈ X_hi, (d x).descFactorial t) := by
              have h4 : (2 * C) ^ t * 2 ^ t = (4 * C) ^ t := by
                rw [← mul_pow]; congr 1; ring
              calc
                (2 * C) ^ t * (X.card ^ (t - 1) * (2 ^ t * ∑ x ∈ X_hi, (d x).descFactorial t))
                    = X.card ^ (t - 1) * (((2 * C) ^ t * 2 ^ t) * ∑ x ∈ X_hi, (d x).descFactorial t) := by
                      ring
                _ = X.card ^ (t - 1) * ((4 * C) ^ t * ∑ x ∈ X_hi, (d x).descFactorial t) := by
                      rw [h4]
      exact Nat.le_of_mul_le_mul_left hcomb (pow_pos hXpos _)
    set InjY := (Fintype.piFinset (fun _ : Fin t => Y)).filter Function.Injective
    have hdouble : ∑ x ∈ X_hi, (d x).descFactorial t =
        ∑ φ ∈ InjY, (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card := by
      have hterm : ∀ x ∈ X_hi, (d x).descFactorial t =
          (InjY.filter (fun φ => ∀ j : Fin t, R x (φ j))).card := by
        intro x _
        rw [← card_injFuns_eq_descFactorial t (Y.filter (R x))]
        congr 1
        ext φ
        simp only [InjY, Finset.mem_filter, Fintype.mem_piFinset]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨⟨fun j => (h1 j).1, h2⟩, fun j => (h1 j).2⟩
        · intro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨fun j => ⟨h1 j, h3 j⟩, h2⟩
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have hInjY_le : InjY.card ≤ Y.card ^ t := by
      calc
        InjY.card ≤ (Fintype.piFinset (fun _ : Fin t => Y)).card := Finset.card_filter_le _ _
        _ = Y.card ^ t := by simp [Fintype.card_piFinset]
    have hInjY_ne : InjY.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hdouble
      rw [hdouble, mul_zero] at hsum_desc
      have hpos : 0 < X.card * Y.card ^ t := Nat.mul_pos hXpos (pow_pos hYpos t)
      omega
    obtain ⟨φ, hφ_mem, hφ_max⟩ := Finset.exists_max_image InjY
      (fun φ => (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card) hInjY_ne
    have hsum_le : ∑ ψ ∈ InjY, (X_hi.filter (fun x => ∀ j : Fin t, R x (ψ j))).card ≤
        Y.card ^ t * (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card := by
      calc
        ∑ ψ ∈ InjY, (X_hi.filter (fun x => ∀ j : Fin t, R x (ψ j))).card
            ≤ ∑ _ψ ∈ InjY, (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card :=
              Finset.sum_le_sum hφ_max
        _ = InjY.card * (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card := by simp
        _ ≤ Y.card ^ t * (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card :=
              Nat.mul_le_mul_right _ hInjY_le
    have hbound : X.card ≤
        (4 * C) ^ t * (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card := by
      have hmul : Y.card ^ t * X.card ≤
          Y.card ^ t * ((4 * C) ^ t * (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card) := by
        calc
          Y.card ^ t * X.card = X.card * Y.card ^ t := mul_comm _ _
          _ ≤ (4 * C) ^ t * ∑ ψ ∈ InjY, (X_hi.filter (fun x => ∀ j : Fin t, R x (ψ j))).card := by
            rw [← hdouble]; exact hsum_desc
          _ ≤ (4 * C) ^ t * (Y.card ^ t * (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card) :=
            Nat.mul_le_mul_left _ hsum_le
          _ = Y.card ^ t * ((4 * C) ^ t * (X_hi.filter (fun x => ∀ j : Fin t, R x (φ j))).card) := by
            ring
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos hYpos t)
    simp only [InjY, Finset.mem_filter, Fintype.mem_piFinset] at hφ_mem
    refine ⟨Finset.univ.image φ, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact hφ_mem.1 j
    · rw [Finset.card_image_of_injective _ hφ_mem.2, Finset.card_univ, Fintype.card_fin]
    · refine le_trans hbound (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
      intro x hx
      simp only [X_hi, Finset.mem_filter] at hx
      refine Finset.mem_filter.mpr ⟨hx.1.1, fun y hy => ?_⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact hx.2 j
  · have htY : t ≤ Y.card := by nlinarith
    obtain ⟨T, hTY, hTcard⟩ := Finset.exists_subset_card_eq htY
    refine ⟨T, hTY, hTcard, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hXne, Finset.card_empty]
    exact Nat.zero_le _

/- ## Section 6: Finding Stars (`find_star_in_Y`) -/

open Classical in
/-- Shared averaging step for `find_star_in_Y` and `find_depth2_tree`: given `X, Y, Z` with dense
`ℓ`-bad pairs from `X` to `Y`, finds a vertex `xStar ∈ X \ Z` with at least
`f^12 * δ^(ℓ - 1) / 4` simple `ℓ`-paths to the heavy subset `Y'` avoiding `Z`. -/
private lemma exists_many_clean_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L ℓ K δ : ℕ}
    (hL : 1 ≤ L) (hℓ : 2 ≤ ℓ)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ)
    (Z X Y : Finset V)
    (hZX : 2 * Z.card ≤ X.card) (hXne : X.Nonempty)
    (hY : δ ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 2 * Y.card)
    (hbad : ∀ x ∈ X, Y.card ≤ (cjlF L (ℓ - 1)) ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card)
    (hZf : 4 * Z.card * ℓ * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 12) :
    let f := cjlF L (ℓ - 1)
    let X₀ := X \ Z
    let Y' := Y.filter (fun y => X₀.card ≤ 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card)
    X.card ≤ 2 * X₀.card ∧
    ∃ xStar ∈ X₀,
      f ^ 12 * δ ^ (ℓ - 1) ≤
        4 * (Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
          IsSimplePath G ℓ P ∧ P 0 = xStar ∧ P (Fin.last ℓ) ∈ Y' ∧
          ∀ s : Fin (ℓ + 1), P s ∉ Z)).card := by
  dsimp only
  set f := cjlF L (ℓ - 1)
  set X₀ := X \ Z
  set Y' := Y.filter (fun y => X₀.card ≤ 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card)
  have hf_pos : 0 < f := cjlF_pos hL (ℓ - 1)
  have hX_le : X.card ≤ 2 * X₀.card := by
    have hsdiff : X.card ≤ X₀.card + Z.card := by
      have hsub : X ⊆ X₀ ∪ Z := fun x hx => by
        by_cases h : x ∈ Z
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hX₀_pos : 0 < X₀.card := by
    have : 0 < X.card := Finset.card_pos.mpr hXne
    omega
  have hX₀_ne : X₀.Nonempty := Finset.card_pos.mp hX₀_pos
  set E_bad := (X₀ ×ˢ Y').filter (fun xy => IsEllBad G L ℓ xy.1 xy.2)
  have hE_bad_card : E_bad.card = ∑ y ∈ Y', (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
  have hsum_all : X₀.card * Y.card ≤
      f ^ 2 * ∑ y ∈ Y, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by
    have hswap : ∑ y ∈ Y, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card =
        ∑ x ∈ X₀, (Y.filter (IsEllBad G L ℓ x)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    calc
      X₀.card * Y.card = ∑ _x ∈ X₀, Y.card := by simp
      _ ≤ ∑ x ∈ X₀, f ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card :=
        Finset.sum_le_sum fun x hx => hbad x (Finset.mem_sdiff.mp hx).1
  have hsum_Y' : X₀.card * Y.card ≤ 2 * f ^ 2 * E_bad.card := by
    set Y_lo := Y.filter (fun y => ¬ (X₀.card ≤ 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card))
    have hsplit : ∑ y ∈ Y, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card =
        E_bad.card + ∑ y ∈ Y_lo, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by
      rw [hE_bad_card]
      exact (Finset.sum_filter_add_sum_filter_not Y _ _).symm
    have hlo : 2 * f ^ 2 * ∑ y ∈ Y_lo, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card ≤
        X₀.card * Y.card := by
      calc
        2 * f ^ 2 * ∑ y ∈ Y_lo, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card
            = ∑ y ∈ Y_lo, 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by
              rw [Finset.mul_sum]
        _ ≤ ∑ _y ∈ Y_lo, X₀.card := by
              refine Finset.sum_le_sum fun y hy => ?_
              simp only [Y_lo, Finset.mem_filter] at hy
              omega
        _ = Y_lo.card * X₀.card := by simp
        _ ≤ Y.card * X₀.card := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = X₀.card * Y.card := mul_comm _ _
    have h2 : 2 * (X₀.card * Y.card) ≤
        2 * f ^ 2 * E_bad.card +
        2 * f ^ 2 * ∑ y ∈ Y_lo, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by
      calc
        2 * (X₀.card * Y.card) ≤ 2 * (f ^ 2 * ∑ y ∈ Y, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card) :=
          Nat.mul_le_mul_left 2 hsum_all
        _ = 2 * f ^ 2 * (E_bad.card + ∑ y ∈ Y_lo, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card) := by
          rw [hsplit]; ring
        _ = 2 * f ^ 2 * E_bad.card +
            2 * f ^ 2 * ∑ y ∈ Y_lo, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by ring
    omega
  have hE_bad_δ : X₀.card * δ ^ (ℓ - 1) ≤ 2 * f ^ 4 * E_bad.card := by
    calc
      X₀.card * δ ^ (ℓ - 1) ≤ X₀.card * (f ^ 2 * Y.card) := Nat.mul_le_mul_left _ hY
      _ = f ^ 2 * (X₀.card * Y.card) := by ring
      _ ≤ f ^ 2 * (2 * f ^ 2 * E_bad.card) := Nat.mul_le_mul_left _ hsum_Y'
      _ = 2 * f ^ 4 * E_bad.card := by ring
  set 𝒫_all : Finset (Fin (ℓ + 1) → V) :=
    Finset.univ.filter (fun P => IsSimplePath G ℓ P ∧ P 0 ∈ X₀ ∧ P (Fin.last ℓ) ∈ Y')
  have h𝒫_all_ge : E_bad.card * f ^ 16 ≤ 𝒫_all.card := by
    let pickQ : (V × V) → Fin (f ^ 16) → Fin (ℓ + 1) → V := fun xy =>
      if h : IsEllBad G L ℓ xy.1 xy.2 then Classical.choose h.2 else fun _ _ => xy.1
    have hpick : ∀ xy, (h : IsEllBad G L ℓ xy.1 xy.2) →
        (∀ t, IsAdmissiblePath G L ℓ (pickQ xy t) ∧ pickQ xy t 0 = xy.1 ∧ pickQ xy t (Fin.last ℓ) = xy.2) ∧
        (∀ t₁ t₂ (r₁ r₂ : Fin (ℓ + 1)), t₁ ≠ t₂ →
          0 < r₁.val → r₁.val < ℓ → 0 < r₂.val → r₂.val < ℓ →
          pickQ xy t₁ r₁ ≠ pickQ xy t₂ r₂) := by
      intro xy h
      simp only [pickQ, dif_pos h]
      exact Classical.choose_spec h.2
    have hcard_prod : (E_bad ×ˢ (Finset.univ : Finset (Fin (f ^ 16)))).card ≤ 𝒫_all.card := by
      refine Finset.card_le_card_of_injOn (fun p => pickQ p.1 p.2) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product, E_bad, Finset.mem_filter, Finset.mem_univ,
          and_true] at hp
        have hspec := (hpick p.1 hp.2).1 p.2
        simp only [Finset.mem_coe, 𝒫_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hspec.1.1, by rw [hspec.2.1]; exact hp.1.1, by rw [hspec.2.2]; exact hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_product, E_bad, Finset.mem_filter, Finset.mem_univ,
          and_true] at hp₁ hp₂
        have hspec1 := hpick p₁.1 hp₁.2
        have hspec2 := hpick p₂.1 hp₂.2
        have hx : p₁.1.1 = p₂.1.1 := by
          have := congrFun heq 0
          rw [(hspec1.1 p₁.2).2.1, (hspec2.1 p₂.2).2.1] at this
          exact this
        have hy : p₁.1.2 = p₂.1.2 := by
          have := congrFun heq (Fin.last ℓ)
          rw [(hspec1.1 p₁.2).2.2, (hspec2.1 p₂.2).2.2] at this
          exact this
        have hxy : p₁.1 = p₂.1 := Prod.ext hx hy
        have ht : p₁.2 = p₂.2 := by
          by_contra hne
          rw [hxy] at heq
          have h1 := congrFun heq ⟨1, by omega⟩
          exact hspec2.2 p₁.2 p₂.2 ⟨1, by omega⟩ ⟨1, by omega⟩ hne
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) h1
        exact Prod.ext hxy ht
    simpa [Finset.card_product] using hcard_prod
  let 𝒫_from : V → Finset (Fin (ℓ + 1) → V) := fun x =>
    Finset.univ.filter (fun P => IsSimplePath G ℓ P ∧ P 0 = x ∧ P (Fin.last ℓ) ∈ Y')
  have hpart : 𝒫_all.card = ∑ x ∈ X₀, (𝒫_from x).card := by
    have hbi : 𝒫_all = X₀.biUnion 𝒫_from := by
      ext P
      simp only [𝒫_all, 𝒫_from, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨h1, h2, h3⟩; exact ⟨P 0, h2, h1, rfl, h3⟩
      · rintro ⟨x, hx, h1, rfl, h3⟩; exact ⟨h1, hx, h3⟩
    rw [hbi, Finset.card_biUnion]
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    simp only [𝒫_from, Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
    exact hne (hP₁.2.1.symm.trans hP₂.2.1)
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    Finset.exists_max_image X₀ (fun x => (𝒫_from x).card) hX₀_ne
  have hxStar_ge : f ^ 12 * δ ^ (ℓ - 1) ≤ 2 * (𝒫_from xStar).card := by
    have hmul : X₀.card * (f ^ 12 * δ ^ (ℓ - 1)) ≤ X₀.card * (2 * (𝒫_from xStar).card) := by
      calc
        X₀.card * (f ^ 12 * δ ^ (ℓ - 1)) = f ^ 12 * (X₀.card * δ ^ (ℓ - 1)) := by ring
        _ ≤ f ^ 12 * (2 * f ^ 4 * E_bad.card) := Nat.mul_le_mul_left _ hE_bad_δ
        _ = 2 * (E_bad.card * f ^ 16) := by ring
        _ ≤ 2 * 𝒫_all.card := Nat.mul_le_mul_left 2 h𝒫_all_ge
        _ = 2 * ∑ x ∈ X₀, (𝒫_from x).card := by rw [hpart]
        _ ≤ 2 * ∑ _x ∈ X₀, (𝒫_from xStar).card :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum hxStar_max)
        _ = X₀.card * (2 * (𝒫_from xStar).card) := by simp [mul_left_comm]
    exact Nat.le_of_mul_le_mul_left hmul hX₀_pos
  set 𝒫_clean := (𝒫_from xStar).filter (fun P => ∀ s : Fin (ℓ + 1), P s ∉ Z)
  set 𝒫_hit := (𝒫_from xStar).filter (fun P => ¬ (∀ s : Fin (ℓ + 1), P s ∉ Z))
  have hxStar_notZ : xStar ∉ Z := (Finset.mem_sdiff.mp hxStar_mem).2
  have h𝒫_hit_le : 𝒫_hit.card ≤ Z.card * ℓ * K ^ (ℓ - 1) * δ ^ (ℓ - 1) := by
    set PosIdx : Finset (Fin (ℓ + 1)) := Finset.univ.filter (fun s : Fin (ℓ + 1) => 0 < s.val)
    have hPosIdx_card : PosIdx.card ≤ ℓ := by
      have hinj : PosIdx.card ≤ (Finset.univ : Finset (Fin ℓ)).card := by
        refine Finset.card_le_card_of_injOn (fun s => ⟨s.val - 1, by have := s.isLt; omega⟩) ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro s₁ hs₁ s₂ hs₂ heq
          simp only [Finset.mem_coe, PosIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
          have hv : s₁.val - 1 = s₂.val - 1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
      simpa using hinj
    have hcov : 𝒫_hit ⊆ (Z ×ˢ PosIdx).biUnion
        (fun zp => Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
          IsSimplePath G ℓ P ∧ P 0 = xStar ∧ P zp.2 = zp.1)) := by
      intro P hP
      simp only [𝒫_hit, 𝒫_from, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      push Not at hP
      rcases hP with ⟨⟨hsimp, hP0, _⟩, ⟨s, hsZ⟩⟩
      have hspos : 0 < s.val := by
        by_contra h0
        have hs0 : s = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [hs0, hP0] at hsZ
        exact hxStar_notZ hsZ
      refine Finset.mem_biUnion.mpr ⟨(P s, s), Finset.mem_product.mpr ⟨hsZ, ?_⟩, ?_⟩
      · simp only [PosIdx, Finset.mem_filter, Finset.mem_univ, true_and]; exact hspos
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, hP0, rfl⟩
    calc
      𝒫_hit.card ≤ ((Z ×ˢ PosIdx).biUnion (fun zp => Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
          IsSimplePath G ℓ P ∧ P 0 = xStar ∧ P zp.2 = zp.1))).card := Finset.card_le_card hcov
      _ ≤ ∑ zp ∈ Z ×ˢ PosIdx, (Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
          IsSimplePath G ℓ P ∧ P 0 = xStar ∧ P zp.2 = zp.1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _zp ∈ Z ×ˢ PosIdx, (K * δ) ^ (ℓ - 1) := by
          refine Finset.sum_le_sum fun zp hzp => ?_
          have hpos := (Finset.mem_product.mp hzp).2
          simp only [PosIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
          exact card_simplePaths_from_hitting_le G hdeg xStar zp.1 ℓ zp.2 hpos
      _ = Z.card * PosIdx.card * (K * δ) ^ (ℓ - 1) := by simp [Finset.card_product]
      _ ≤ Z.card * ℓ * (K * δ) ^ (ℓ - 1) := by gcongr
      _ = Z.card * ℓ * K ^ (ℓ - 1) * δ ^ (ℓ - 1) := by rw [mul_pow]; ring
  have h𝒫_clean_ge : f ^ 12 * δ ^ (ℓ - 1) ≤ 4 * 𝒫_clean.card := by
    have hsplit : (𝒫_from xStar).card = 𝒫_clean.card + 𝒫_hit.card :=
      (Finset.card_filter_add_card_filter_not (s := 𝒫_from xStar)
        (p := fun P => ∀ s : Fin (ℓ + 1), P s ∉ Z)).symm
    have h2 : 2 * (f ^ 12 * δ ^ (ℓ - 1)) ≤ 4 * 𝒫_clean.card + 4 * 𝒫_hit.card := by omega
    have hhit4 : 4 * 𝒫_hit.card ≤ f ^ 12 * δ ^ (ℓ - 1) := by
      calc
        4 * 𝒫_hit.card ≤ 4 * (Z.card * ℓ * K ^ (ℓ - 1) * δ ^ (ℓ - 1)) :=
          Nat.mul_le_mul_left 4 h𝒫_hit_le
        _ = (4 * Z.card * ℓ * K ^ (ℓ - 1)) * δ ^ (ℓ - 1) := by ring
        _ ≤ f ^ 12 * δ ^ (ℓ - 1) := Nat.mul_le_mul_right _ hZf
    omega
  refine ⟨hX_le, xStar, hxStar_mem, ?_⟩
  have heq : 𝒫_clean = Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
      IsSimplePath G ℓ P ∧ P 0 = xStar ∧ P (Fin.last ℓ) ∈ Y' ∧ ∀ s : Fin (ℓ + 1), P s ∉ Z) := by
    ext P
    simp only [𝒫_clean, 𝒫_from, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [← heq]
  exact h𝒫_clean_ge

open Classical in
/-- Lemma 3 (`find_star_in_Y`): finds a star center `u ∉ Z`, a `t`-subset `R ⊆ (Y \ Z) ∩ N(u)`,
and a large subset `X' ⊆ X \ Z` whose vertices are all `ℓ`-bad with every vertex in `R`. -/
private lemma find_star_in_Y {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L ℓ K δ t : ℕ}
    (hL : 1 ≤ L) (hℓ : 2 ≤ ℓ) (hK : 1 ≤ K) (hδ : 1 ≤ δ) (ht : 1 ≤ t)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ)
    (Z X Y : Finset V)
    (hZX : 2 * Z.card ≤ X.card) (hXne : X.Nonempty)
    (hY : δ ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 2 * Y.card)
    (hbad : ∀ x ∈ X, Y.card ≤ (cjlF L (ℓ - 1)) ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card)
    (hZf : 4 * Z.card * ℓ * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 12)
    (hKf : 4 * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 4)
    (htf : 8 * t ≤ (cjlF L (ℓ - 1)) ^ 6) :
    ∃ (u : V) (R X' : Finset V),
      u ∉ Z ∧ R ⊆ Y ∧ Disjoint R Z ∧ u ∉ R ∧ R.card = t ∧
      (∀ y ∈ R, G.Adj u y) ∧
      X' ⊆ X \ Z ∧
      (∀ x ∈ X', ∀ y ∈ R, IsEllBad G L ℓ x y) ∧
      X.card ≤ 2 * (8 * (cjlF L (ℓ - 1)) ^ 2) ^ t * X'.card := by
  set f := cjlF L (ℓ - 1)
  have hf_pos : 0 < f := cjlF_pos hL (ℓ - 1)
  set X₀ := X \ Z
  set Y' := Y.filter (fun y => X₀.card ≤ 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card)
  obtain ⟨hX_le, xStar, _, hclean⟩ :=
    exists_many_clean_paths G hL hℓ hdeg Z X Y hZX hXne hY hbad hZf
  set 𝒫_clean := Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
    IsSimplePath G ℓ P ∧ P 0 = xStar ∧ P (Fin.last ℓ) ∈ Y' ∧ ∀ s : Fin (ℓ + 1), P s ∉ Z)
  set Pref := Finset.univ.filter (fun Q : Fin ((ℓ - 1) + 1) → V =>
    IsSimplePath G (ℓ - 1) Q ∧ Q 0 = xStar ∧ ∀ s : Fin ((ℓ - 1) + 1), Q s ∉ Z)
  have hPref_le : Pref.card ≤ K ^ (ℓ - 1) * δ ^ (ℓ - 1) := by
    have hsub : Pref ⊆ Finset.univ.filter (fun Q : Fin ((ℓ - 1) + 1) → V =>
        IsSimplePath G (ℓ - 1) Q ∧ Q 0 = xStar) := by
      intro Q hQ
      simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
      exact ⟨hQ.1, hQ.2.1⟩
    calc
      Pref.card ≤ (Finset.univ.filter (fun Q : Fin ((ℓ - 1) + 1) → V =>
          IsSimplePath G (ℓ - 1) Q ∧ Q 0 = xStar)).card := Finset.card_le_card hsub
      _ ≤ (K * δ) ^ (ℓ - 1) := card_simplePaths_from_le G hdeg xStar (ℓ - 1)
      _ = K ^ (ℓ - 1) * δ ^ (ℓ - 1) := mul_pow K δ (ℓ - 1)
  let Ext : (Fin ((ℓ - 1) + 1) → V) → Finset (Fin (ℓ + 1) → V) := fun Q =>
    𝒫_clean.filter (fun P => subPath P 0 (ℓ - 1) (Nat.zero_le _) (Nat.sub_le ℓ 1) = Q)
  have hpart : 𝒫_clean.card = ∑ Q ∈ Pref, (Ext Q).card := by
    have hbi : 𝒫_clean = Pref.biUnion Ext := by
      ext P
      simp only [Ext, Pref, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hP
        refine ⟨subPath P 0 (ℓ - 1) (Nat.zero_le _) (Nat.sub_le ℓ 1), ?_, hP, rfl⟩
        simp only [𝒫_clean, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        refine ⟨isSimplePath_subPath hP.1 0 (ℓ - 1) (Nat.zero_le _) (Nat.sub_le ℓ 1), ?_, ?_⟩
        · simpa [subPath] using hP.2.1
        · intro s; exact hP.2.2.2 _
      · rintro ⟨_, _, hP, _⟩; exact hP
    rw [hbi, Finset.card_biUnion]
    intro Q₁ _ Q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    simp only [Ext, Finset.mem_filter] at hP₁ hP₂
    exact hne (hP₁.2.symm.trans hP₂.2)
  have hPref_ne : Pref.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hpart
    change f ^ 12 * δ ^ (ℓ - 1) ≤ 4 * 𝒫_clean.card at hclean
    rw [hpart, mul_zero] at hclean
    have hpos : 0 < f ^ 12 * δ ^ (ℓ - 1) := Nat.mul_pos (pow_pos hf_pos 12) (pow_pos (by omega) _)
    omega
  obtain ⟨QStar, hQStar_mem, hQStar_max⟩ :=
    Finset.exists_max_image Pref (fun Q => (Ext Q).card) hPref_ne
  have hExt_ge : f ^ 12 ≤ 4 * K ^ (ℓ - 1) * (Ext QStar).card := by
    have hmul : δ ^ (ℓ - 1) * f ^ 12 ≤ δ ^ (ℓ - 1) * (4 * K ^ (ℓ - 1) * (Ext QStar).card) := by
      calc
        δ ^ (ℓ - 1) * f ^ 12 = f ^ 12 * δ ^ (ℓ - 1) := mul_comm _ _
        _ ≤ 4 * 𝒫_clean.card := hclean
        _ = 4 * ∑ Q ∈ Pref, (Ext Q).card := by rw [hpart]
        _ ≤ 4 * ∑ _Q ∈ Pref, (Ext QStar).card := Nat.mul_le_mul_left 4 (Finset.sum_le_sum hQStar_max)
        _ = 4 * (Pref.card * (Ext QStar).card) := by simp
        _ ≤ 4 * (K ^ (ℓ - 1) * δ ^ (ℓ - 1) * (Ext QStar).card) := by gcongr
        _ = δ ^ (ℓ - 1) * (4 * K ^ (ℓ - 1) * (Ext QStar).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) _)
  set u := QStar (Fin.last (ℓ - 1))
  simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at hQStar_mem
  have hu_notZ : u ∉ Z := hQStar_mem.2.2 (Fin.last (ℓ - 1))
  set S_u := (Y' \ Z).filter (fun y => G.Adj u y)
  have hExt_le_Su : (Ext QStar).card ≤ S_u.card := by
    refine Finset.card_le_card_of_injOn (fun P => P (Fin.last ℓ)) ?_ ?_
    · intro P hP
      simp only [Finset.mem_coe, Ext, 𝒫_clean, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      simp only [Finset.mem_coe, S_u, Finset.mem_filter, Finset.mem_sdiff]
      refine ⟨⟨hP.1.2.2.1, hP.1.2.2.2 (Fin.last ℓ)⟩, ?_⟩
      have hadj := hP.1.1.2 ⟨ℓ - 1, by omega⟩
      have hu_eq : u = P (⟨ℓ - 1, by omega⟩ : Fin ℓ).castSucc := by
        have := congrFun hP.2 (Fin.last (ℓ - 1))
        dsimp only [u]
        rw [← this]
        simp only [subPath]
        congr 1
        exact Fin.ext (by simp)
      have hlast_eq : P (Fin.last ℓ) = P (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ := by
        congr 1
        exact Fin.ext (by simp; omega)
      rw [hu_eq, hlast_eq]
      exact hadj
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [Finset.mem_coe, Ext, Finset.mem_filter] at hP₁ hP₂
      funext s
      by_cases hs : s.val ≤ ℓ - 1
      · have h1 := congrFun hP₁.2 ⟨s.val, by omega⟩
        have h2 := congrFun hP₂.2 ⟨s.val, by omega⟩
        have h12 := h1.trans h2.symm
        simpa [subPath] using h12
      · have hsl : s = Fin.last ℓ := Fin.ext (by simp; omega)
        rw [hsl]
        exact heq
  have hSu_ge : f ^ 8 ≤ S_u.card := by
    have hmul : (4 * K ^ (ℓ - 1)) * f ^ 8 ≤ (4 * K ^ (ℓ - 1)) * S_u.card := by
      calc
        (4 * K ^ (ℓ - 1)) * f ^ 8 ≤ f ^ 4 * f ^ 8 := Nat.mul_le_mul_right _ hKf
        _ = f ^ 12 := by ring
        _ ≤ 4 * K ^ (ℓ - 1) * (Ext QStar).card := hExt_ge
        _ ≤ 4 * K ^ (ℓ - 1) * S_u.card := Nat.mul_le_mul_left _ hExt_le_Su
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (pow_pos (by omega) _))
  have hSu_jensen_Y : 4 * t * (2 * f ^ 2) ≤ S_u.card := by
    calc
      4 * t * (2 * f ^ 2) = (8 * t) * f ^ 2 := by ring
      _ ≤ f ^ 6 * f ^ 2 := Nat.mul_le_mul_right _ htf
      _ = f ^ 8 := by ring
      _ ≤ S_u.card := hSu_ge
  have hSu_avg : X₀.card * S_u.card ≤
      (2 * f ^ 2) * ∑ x ∈ X₀, (S_u.filter (IsEllBad G L ℓ x)).card := by
    have hswap : ∑ x ∈ X₀, (S_u.filter (IsEllBad G L ℓ x)).card =
        ∑ y ∈ S_u, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    calc
      X₀.card * S_u.card = ∑ _y ∈ S_u, X₀.card := by simp [mul_comm]
      _ ≤ ∑ y ∈ S_u, 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy' : y ∈ Y' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
        exact (Finset.mem_filter.mp hy').2
  obtain ⟨R, hR_sub, hR_card, hX₀_jensen⟩ :=
    jensen_choose_exists X₀ S_u (IsEllBad G L ℓ) t (2 * f ^ 2) ht (by nlinarith) hSu_jensen_Y hSu_avg
  set X' := X₀.filter (fun x => ∀ y ∈ R, IsEllBad G L ℓ x y)
  refine ⟨u, R, X', hu_notZ, ?_, ?_, ?_, hR_card, ?_, Finset.filter_subset _ _, ?_, ?_⟩
  · intro y hy
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hR_sub hy)).1).1).1
  · rw [Finset.disjoint_left]
    intro y hy
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hR_sub hy)).1).2
  · intro huR
    exact (Finset.mem_filter.mp (hR_sub huR)).2.ne rfl
  · intro y hy
    exact (Finset.mem_filter.mp (hR_sub hy)).2
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · have hX₀_jensen' : X₀.card ≤ (4 * (2 * f ^ 2)) ^ t * X'.card :=
      le_trans hX₀_jensen
        (Nat.mul_le_mul_left _ (le_of_eq (card_filter_eq_of_iff X₀ fun _ _ => Iff.rfl)))
    calc
      X.card ≤ 2 * X₀.card := hX_le
      _ ≤ 2 * ((4 * (2 * f ^ 2)) ^ t * X'.card) := Nat.mul_le_mul_left 2 hX₀_jensen'
      _ = 2 * (8 * f ^ 2) ^ t * X'.card := by
        have : 4 * (2 * f ^ 2) = 8 * f ^ 2 := by ring
        rw [this, mul_assoc]

/- ## Section 7: Finding Depth-2 Trees (`find_depth2_tree`) -/

open Classical in
/-- Given a collection `Pb` of simple `r`-paths starting at `b` with `|Pb| ≥ f^9 * δ^(r - 1)` in
a graph of max degree `≤ K * δ`, extracts a subset of exact size `f^7` that are pairwise disjoint
at all positive indices (`r^2 * K^(r - 1) ≤ f^2`). -/
private lemma find_disjoint_r_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r K δ f : ℕ}
    (hr1 : 1 ≤ r) (hK : 1 ≤ K) (hδ : 1 ≤ δ)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ)
    (b : V) (Pset : Finset (Fin (r + 1) → V))
    (hPset_simp : ∀ P ∈ Pset, IsSimplePath G r P ∧ P 0 = b)
    (hPset_ge : f ^ 9 * δ ^ (r - 1) ≤ Pset.card)
    (hrf : r ^ 2 * K ^ (r - 1) ≤ f ^ 2) :
    ∃ M0 : Finset (Fin (r + 1) → V),
      M0 ⊆ Pset ∧ M0.card = f ^ 7 ∧
      ∀ P₁ ∈ M0, ∀ P₂ ∈ M0, P₁ ≠ P₂ →
        ∀ (s₁ s₂ : Fin (r + 1)), 0 < s₁.val → 0 < s₂.val → P₁ s₁ ≠ P₂ s₂ := by
  set R₁ := f ^ 7
  set ℱb := Pset.powerset.filter (fun M =>
    ∀ P₁ ∈ M, ∀ P₂ ∈ M, P₁ ≠ P₂ →
      ∀ (s₁ s₂ : Fin (r + 1)), 0 < s₁.val → 0 < s₂.val → P₁ s₁ ≠ P₂ s₂)
  have hℱb_ne : ℱb.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨ℳ, hℳ_mem, hℳ_max⟩ := Finset.exists_max_image ℱb Finset.card hℱb_ne
  have hℳ_sub : ℳ ⊆ Pset := Finset.mem_powerset.mp (Finset.mem_filter.mp hℳ_mem).1
  have hℳ_disj := (Finset.mem_filter.mp hℳ_mem).2
  have hℳ_ge : R₁ ≤ ℳ.card := by
    by_contra hlt
    push Not at hlt
    set PosIdx : Finset (Fin (r + 1)) := Finset.univ.filter (fun s : Fin (r + 1) => 0 < s.val)
    have hPosIdx_card : PosIdx.card ≤ r := by
      have hinj : PosIdx.card ≤ (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_le_card_of_injOn (fun s => ⟨s.val - 1, by have := s.isLt; omega⟩) ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro s₁ hs₁ s₂ hs₂ heq
          simp only [Finset.mem_coe, PosIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
          have hv : s₁.val - 1 = s₂.val - 1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
      simpa using hinj
    set Wb := ℳ.biUnion (fun P => PosIdx.image P)
    have hWb_lt : Wb.card < R₁ * r := by
      have h1 : Wb.card ≤ ℳ.card * r := by
        calc
          Wb.card ≤ ∑ P ∈ ℳ, (PosIdx.image P).card := Finset.card_biUnion_le
          _ ≤ ∑ _P ∈ ℳ, PosIdx.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = ℳ.card * PosIdx.card := by simp
          _ ≤ ℳ.card * r := Nat.mul_le_mul_left _ hPosIdx_card
      have h2 : ℳ.card * r < R₁ * r := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega
    have hcov : Pset ⊆ (Wb ×ˢ PosIdx).biUnion (fun ws =>
        Finset.univ.filter (fun P : Fin (r + 1) → V => IsSimplePath G r P ∧ P 0 = b ∧ P ws.2 = ws.1)) := by
      intro P hP
      have hPs := hPset_simp P hP
      by_cases hPℳ : P ∈ ℳ
      · set s₁ : Fin (r + 1) := ⟨1, by omega⟩
        have hs₁ : s₁ ∈ PosIdx := by
          simp only [PosIdx, Finset.mem_filter, Finset.mem_univ, true_and, s₁]; omega
        have hw : P s₁ ∈ Wb := Finset.mem_biUnion.mpr ⟨P, hPℳ, Finset.mem_image.mpr ⟨s₁, hs₁, rfl⟩⟩
        exact Finset.mem_biUnion.mpr
          ⟨(P s₁, s₁), Finset.mem_product.mpr ⟨hw, hs₁⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPs.1, hPs.2, rfl⟩⟩
      · by_contra hnot
        have hmiss : ∀ s ∈ PosIdx, P s ∉ Wb := by
          intro s hs hPsW
          exact hnot (Finset.mem_biUnion.mpr
            ⟨(P s, s), Finset.mem_product.mpr ⟨hPsW, hs⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPs.1, hPs.2, rfl⟩⟩)
        have hins : insert P ℳ ∈ ℱb := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hP hℳ_sub), ?_⟩
          intro P₁ hP₁ P₂ hP₂ hne s₁ s₂ hs₁ hs₂
          have hs₁m : s₁ ∈ PosIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁⟩
          have hs₂m : s₂ ∈ PosIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂⟩
          rcases Finset.mem_insert.mp hP₁ with rfl | hP₁ℳ
          · rcases Finset.mem_insert.mp hP₂ with rfl | hP₂ℳ
            · exact (hne rfl).elim
            · intro heq
              have hmemW : P₁ s₁ ∈ Wb := by
                rw [heq]
                exact Finset.mem_biUnion.mpr ⟨P₂, hP₂ℳ, Finset.mem_image.mpr ⟨s₂, hs₂m, rfl⟩⟩
              exact hmiss s₁ hs₁m hmemW
          · rcases Finset.mem_insert.mp hP₂ with rfl | hP₂ℳ
            · intro heq
              have hmemW : P₂ s₂ ∈ Wb := by
                rw [← heq]
                exact Finset.mem_biUnion.mpr ⟨P₁, hP₁ℳ, Finset.mem_image.mpr ⟨s₁, hs₁m, rfl⟩⟩
              exact hmiss s₂ hs₂m hmemW
            · exact hℳ_disj P₁ hP₁ℳ P₂ hP₂ℳ hne s₁ s₂ hs₁ hs₂
        have hmax := hℳ_max (insert P ℳ) hins
        rw [Finset.card_insert_of_notMem hPℳ] at hmax
        omega
    have hPset_lt : Pset.card < f ^ 9 * δ ^ (r - 1) := by
      have hpos_rhs : 0 < r * (K * δ) ^ (r - 1) :=
        Nat.mul_pos (by omega) (pow_pos (Nat.mul_pos (by omega) (by omega)) _)
      calc
        Pset.card ≤ ((Wb ×ˢ PosIdx).biUnion (fun ws => Finset.univ.filter
            (fun P : Fin (r + 1) → V => IsSimplePath G r P ∧ P 0 = b ∧ P ws.2 = ws.1))).card :=
          Finset.card_le_card hcov
        _ ≤ ∑ ws ∈ Wb ×ˢ PosIdx, (Finset.univ.filter
            (fun P : Fin (r + 1) → V => IsSimplePath G r P ∧ P 0 = b ∧ P ws.2 = ws.1)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _ws ∈ Wb ×ˢ PosIdx, (K * δ) ^ (r - 1) := by
          refine Finset.sum_le_sum fun ws hws => ?_
          have hs := (Finset.mem_product.mp hws).2
          simp only [PosIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact card_simplePaths_from_hitting_le G hdeg b ws.1 r ws.2 hs
        _ = Wb.card * PosIdx.card * (K * δ) ^ (r - 1) := by simp [Finset.card_product]
        _ ≤ Wb.card * r * (K * δ) ^ (r - 1) := by gcongr
        _ = Wb.card * (r * (K * δ) ^ (r - 1)) := by ring
        _ < (R₁ * r) * (r * (K * δ) ^ (r - 1)) := Nat.mul_lt_mul_of_pos_right hWb_lt hpos_rhs
        _ = (r ^ 2 * K ^ (r - 1)) * f ^ 7 * δ ^ (r - 1) := by rw [mul_pow]; ring
        _ ≤ f ^ 2 * f ^ 7 * δ ^ (r - 1) := by gcongr
        _ = f ^ 9 * δ ^ (r - 1) := by ring
    omega
  obtain ⟨M0, hM0_sub, hM0_card⟩ := Finset.exists_subset_card_eq hℳ_ge
  refine ⟨M0, Finset.Subset.trans hM0_sub hℳ_sub, hM0_card, ?_⟩
  intro P₁ hP₁ P₂ hP₂ hne s₁ s₂ hs₁ hs₂
  exact hℳ_disj P₁ (hM0_sub hP₁) P₂ (hM0_sub hP₂) hne s₁ s₂ hs₁ hs₂

open Classical in
/-- Hub extraction step of `find_depth2_tree` (Steps 1–3): finds `w₂ ∉ Z` and a heavy set
`S ⊆ (G.neighborFinset w₂) \ Z` of cardinality at least `f^9` such that each `b ∈ S` starts at
least `f^9 * δ^(r - 1)` simple `r`-paths ending in `Y'` and avoiding `Z ∪ {w₂}`. -/
private lemma find_depth2_tree_hub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L ℓ r K δ : ℕ}
    (hL : 1 ≤ L) (hℓ : 2 ≤ ℓ) (hr1 : 1 ≤ r) (hrl : r < ℓ)
    (hK : 1 ≤ K) (hδ : 1 ≤ δ)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ)
    (Z X Y : Finset V)
    (hZX : 2 * Z.card ≤ X.card) (hXne : X.Nonempty)
    (hY : δ ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 2 * Y.card)
    (hbad : ∀ x ∈ X, Y.card ≤ (cjlF L (ℓ - 1)) ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card)
    (hZf : 4 * Z.card * ℓ * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 12)
    (hKf : 8 * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 3) :
    let f := cjlF L (ℓ - 1)
    let X₀ := X \ Z
    let Y' := Y.filter (fun y => X₀.card ≤ 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card)
    X.card ≤ 2 * X₀.card ∧
    ∃ (w₂ : V) (S : Finset V),
      w₂ ∉ Z ∧
      S ⊆ (G.neighborFinset w₂) \ Z ∧
      f ^ 9 ≤ S.card ∧
      ∀ b ∈ S, f ^ 9 * δ ^ (r - 1) ≤
        (Finset.univ.filter (fun P : Fin (r + 1) → V =>
          IsSimplePath G r P ∧ P 0 = b ∧ P (Fin.last r) ∈ Y' ∧
          ∀ s : Fin (r + 1), P s ∉ Z ∧ P s ≠ w₂)).card := by
  dsimp only
  set f := cjlF L (ℓ - 1)
  have hf_pos : 0 < f := cjlF_pos hL (ℓ - 1)
  set X₀ := X \ Z
  set Y' := Y.filter (fun y => X₀.card ≤ 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card)
  obtain ⟨hX_le, xStar, _, hclean⟩ :=
    exists_many_clean_paths G hL hℓ hdeg Z X Y hZX hXne hY hbad hZf
  set 𝒫_clean := Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
    IsSimplePath G ℓ P ∧ P 0 = xStar ∧ P (Fin.last ℓ) ∈ Y' ∧ ∀ s : Fin (ℓ + 1), P s ∉ Z)
  set p := ℓ - (r + 1)
  have hp_r : p + r = ℓ - 1 := by omega
  set Pref := Finset.univ.filter (fun Q : Fin (p + 1) → V =>
    IsSimplePath G p Q ∧ Q 0 = xStar ∧ ∀ s : Fin (p + 1), Q s ∉ Z)
  have hPref_le : Pref.card ≤ K ^ p * δ ^ p := by
    have hsub : Pref ⊆ Finset.univ.filter (fun Q : Fin (p + 1) → V =>
        IsSimplePath G p Q ∧ Q 0 = xStar) := by
      intro Q hQ
      simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
      exact ⟨hQ.1, hQ.2.1⟩
    calc
      Pref.card ≤ (Finset.univ.filter (fun Q : Fin (p + 1) → V =>
          IsSimplePath G p Q ∧ Q 0 = xStar)).card := Finset.card_le_card hsub
      _ ≤ (K * δ) ^ p := card_simplePaths_from_le G hdeg xStar p
      _ = K ^ p * δ ^ p := mul_pow K δ p
  let Ext : (Fin (p + 1) → V) → Finset (Fin (ℓ + 1) → V) := fun Q =>
    𝒫_clean.filter (fun P => subPath P 0 p (Nat.zero_le p) (by omega) = Q)
  have hpart_pref : 𝒫_clean.card = ∑ Q ∈ Pref, (Ext Q).card := by
    have hbi : 𝒫_clean = Pref.biUnion Ext := by
      ext P
      simp only [Ext, Pref, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hP
        refine ⟨subPath P 0 p (Nat.zero_le p) (by omega), ?_, hP, rfl⟩
        simp only [𝒫_clean, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        refine ⟨isSimplePath_subPath hP.1 0 p (Nat.zero_le p) (by omega), ?_, ?_⟩
        · simpa [subPath] using hP.2.1
        · intro s; exact hP.2.2.2 _
      · rintro ⟨_, _, hP, _⟩; exact hP
    rw [hbi, Finset.card_biUnion]
    intro Q₁ _ Q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    simp only [Ext, Finset.mem_filter] at hP₁ hP₂
    exact hne (hP₁.2.symm.trans hP₂.2)
  have hPref_ne : Pref.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hpart_pref
    change f ^ 12 * δ ^ (ℓ - 1) ≤ 4 * 𝒫_clean.card at hclean
    rw [hpart_pref, mul_zero] at hclean
    have hpos : 0 < f ^ 12 * δ ^ (ℓ - 1) := Nat.mul_pos (pow_pos hf_pos 12) (pow_pos (by omega) _)
    omega
  obtain ⟨QStar, hQStar_mem, hQStar_max⟩ :=
    Finset.exists_max_image Pref (fun Q => (Ext Q).card) hPref_ne
  have hExt_ge : f ^ 12 * δ ^ r ≤ 4 * K ^ p * (Ext QStar).card := by
    have hmul : δ ^ p * (f ^ 12 * δ ^ r) ≤ δ ^ p * (4 * K ^ p * (Ext QStar).card) := by
      calc
        δ ^ p * (f ^ 12 * δ ^ r) = f ^ 12 * (δ ^ p * δ ^ r) := by ring
        _ = f ^ 12 * δ ^ (ℓ - 1) := by rw [← pow_add, hp_r]
        _ ≤ 4 * 𝒫_clean.card := hclean
        _ = 4 * ∑ Q ∈ Pref, (Ext Q).card := by rw [hpart_pref]
        _ ≤ 4 * ∑ _Q ∈ Pref, (Ext QStar).card := Nat.mul_le_mul_left 4 (Finset.sum_le_sum hQStar_max)
        _ = 4 * (Pref.card * (Ext QStar).card) := by simp
        _ ≤ 4 * (K ^ p * δ ^ p * (Ext QStar).card) := by gcongr
        _ = δ ^ p * (4 * K ^ p * (Ext QStar).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) _)
  set w₂ := QStar (Fin.last p)
  simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at hQStar_mem
  have hw₂_notZ : w₂ ∉ Z := hQStar_mem.2.2 (Fin.last p)
  set N_clean := (G.neighborFinset w₂) \ Z
  let Pb : V → Finset (Fin (r + 1) → V) := fun b =>
    Finset.univ.filter (fun P : Fin (r + 1) → V =>
      IsSimplePath G r P ∧ P 0 = b ∧ P (Fin.last r) ∈ Y' ∧
      ∀ s : Fin (r + 1), P s ∉ Z ∧ P s ≠ w₂)
  have hExt_le_sigma : (Ext QStar).card ≤ (N_clean.sigma Pb).card := by
    refine Finset.card_le_card_of_injOn
      (fun P => ⟨P ⟨p + 1, by omega⟩, fun s : Fin (r + 1) => P ⟨p + 1 + s.val, by omega⟩⟩) ?_ ?_
    · intro P hP
      simp only [Finset.mem_coe, Ext, 𝒫_clean, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hP_w₂ : P ⟨p, by omega⟩ = w₂ := by
        have := congrFun hP.2 (Fin.last p)
        simpa [subPath, w₂] using this
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · refine Finset.mem_sdiff.mpr ⟨?_, hP.1.2.2.2 ⟨p + 1, by omega⟩⟩
        rw [SimpleGraph.mem_neighborFinset, ← hP_w₂]
        exact hP.1.1.2 ⟨p, by omega⟩
      · simp only [Pb, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, rfl, ?_, ?_⟩
        · intro s₁ s₂ hs
          have := hP.1.1.1 hs
          have hv : p + 1 + s₁.val = p + 1 + s₂.val := congrArg Fin.val this
          exact Fin.ext (by omega)
        · intro s
          exact hP.1.1.2 ⟨p + 1 + s.val, by omega⟩
        · convert hP.1.2.2.1 using 2
          exact Fin.ext (by simp; omega)
        · intro s
          refine ⟨hP.1.2.2.2 ⟨p + 1 + s.val, by omega⟩, ?_⟩
          intro heq
          rw [← hP_w₂] at heq
          have hv : p + 1 + s.val = p := congrArg Fin.val (hP.1.1.1 heq)
          omega
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [Finset.mem_coe, Ext, Finset.mem_filter] at hP₁ hP₂
      have htail : (fun s : Fin (r + 1) => P₁ ⟨p + 1 + s.val, by omega⟩) =
          (fun s : Fin (r + 1) => P₂ ⟨p + 1 + s.val, by omega⟩) := by
        have := congrArg Sigma.snd heq
        simpa using this
      funext s
      by_cases hs : s.val ≤ p
      · have h1 := congrFun hP₁.2 ⟨s.val, by omega⟩
        have h2 := congrFun hP₂.2 ⟨s.val, by omega⟩
        simpa [subPath] using h1.trans h2.symm
      · have := congrFun htail ⟨s.val - (p + 1), by omega⟩
        dsimp only at this
        convert this using 2 <;> exact Fin.ext (by dsimp only; omega)
  have hsum_N : f ^ 12 * δ ^ r ≤ 4 * K ^ p * ∑ b ∈ N_clean, (Pb b).card := by
    calc
      f ^ 12 * δ ^ r ≤ 4 * K ^ p * (Ext QStar).card := hExt_ge
      _ ≤ 4 * K ^ p * (N_clean.sigma Pb).card := Nat.mul_le_mul_left _ hExt_le_sigma
      _ = 4 * K ^ p * ∑ b ∈ N_clean, (Pb b).card := by rw [Finset.card_sigma]
  set S := N_clean.filter (fun b => f ^ 9 * δ ^ (r - 1) ≤ (Pb b).card)
  set S_lo := N_clean.filter (fun b => ¬ (f ^ 9 * δ ^ (r - 1) ≤ (Pb b).card))
  have hN_card : N_clean.card ≤ K * δ := by
    calc
      N_clean.card ≤ (G.neighborFinset w₂).card := Finset.card_le_card Finset.sdiff_subset
      _ = G.degree w₂ := SimpleGraph.card_neighborFinset_eq_degree G w₂
      _ ≤ K * δ := hdeg w₂
  have hPb_le : ∀ b, (Pb b).card ≤ K ^ r * δ ^ r := by
    intro b
    have hsub : Pb b ⊆ Finset.univ.filter (fun P : Fin (r + 1) → V => IsSimplePath G r P ∧ P 0 = b) := by
      intro P hP
      simp only [Pb, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact ⟨hP.1, hP.2.1⟩
    calc
      (Pb b).card ≤ (Finset.univ.filter (fun P : Fin (r + 1) → V =>
          IsSimplePath G r P ∧ P 0 = b)).card := Finset.card_le_card hsub
      _ ≤ (K * δ) ^ r := card_simplePaths_from_le G hdeg b r
      _ = K ^ r * δ ^ r := mul_pow K δ r
  have hS_card : f ^ 9 ≤ S.card := by
    have hsplit : ∑ b ∈ N_clean, (Pb b).card = ∑ b ∈ S, (Pb b).card + ∑ b ∈ S_lo, (Pb b).card :=
      (Finset.sum_filter_add_sum_filter_not N_clean _ _).symm
    have hδr : δ * δ ^ (r - 1) = δ ^ r := by
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      simp [pow_succ, mul_comm]
    have hKp1 : K ^ p * K ≤ K ^ (ℓ - 1) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hK (by omega)
    have hlo : 8 * K ^ p * ∑ b ∈ S_lo, (Pb b).card ≤ f ^ 12 * δ ^ r := by
      calc
        8 * K ^ p * ∑ b ∈ S_lo, (Pb b).card
            ≤ 8 * K ^ p * ∑ _b ∈ S_lo, (f ^ 9 * δ ^ (r - 1)) := by
              refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b hb => ?_)
              simp only [S_lo, Finset.mem_filter] at hb
              omega
        _ = 8 * K ^ p * (S_lo.card * (f ^ 9 * δ ^ (r - 1))) := by simp
        _ ≤ 8 * K ^ p * (N_clean.card * (f ^ 9 * δ ^ (r - 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
        _ ≤ 8 * K ^ p * ((K * δ) * (f ^ 9 * δ ^ (r - 1))) := by gcongr
        _ = (8 * (K ^ p * K)) * f ^ 9 * (δ * δ ^ (r - 1)) := by ring
        _ = (8 * (K ^ p * K)) * f ^ 9 * δ ^ r := by rw [hδr]
        _ ≤ (8 * K ^ (ℓ - 1)) * f ^ 9 * δ ^ r := by gcongr
        _ ≤ f ^ 3 * f ^ 9 * δ ^ r := by gcongr
        _ = f ^ 12 * δ ^ r := by ring
    have hhi : f ^ 12 * δ ^ r ≤ 8 * K ^ p * ∑ b ∈ S, (Pb b).card := by
      have h2 : 2 * (f ^ 12 * δ ^ r) ≤
          8 * K ^ p * ∑ b ∈ S, (Pb b).card + 8 * K ^ p * ∑ b ∈ S_lo, (Pb b).card := by
        calc
          2 * (f ^ 12 * δ ^ r) ≤ 2 * (4 * K ^ p * ∑ b ∈ N_clean, (Pb b).card) :=
            Nat.mul_le_mul_left 2 hsum_N
          _ = 8 * K ^ p * (∑ b ∈ S, (Pb b).card + ∑ b ∈ S_lo, (Pb b).card) := by rw [hsplit]; ring
          _ = 8 * K ^ p * ∑ b ∈ S, (Pb b).card + 8 * K ^ p * ∑ b ∈ S_lo, (Pb b).card := by ring
      omega
    have hhi2 : f ^ 12 * δ ^ r ≤ 8 * K ^ (ℓ - 1) * S.card * δ ^ r := by
      calc
        f ^ 12 * δ ^ r ≤ 8 * K ^ p * ∑ b ∈ S, (Pb b).card := hhi
        _ ≤ 8 * K ^ p * ∑ _b ∈ S, (K ^ r * δ ^ r) :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hPb_le b)
        _ = 8 * (K ^ p * K ^ r) * S.card * δ ^ r := by simp; ring
        _ = 8 * K ^ (ℓ - 1) * S.card * δ ^ r := by rw [← pow_add, hp_r]
    have hf12 : f ^ 12 ≤ 8 * K ^ (ℓ - 1) * S.card :=
      Nat.le_of_mul_le_mul_right hhi2 (pow_pos (by omega) r)
    have hmul : (8 * K ^ (ℓ - 1)) * f ^ 9 ≤ (8 * K ^ (ℓ - 1)) * S.card := by
      calc
        (8 * K ^ (ℓ - 1)) * f ^ 9 ≤ f ^ 3 * f ^ 9 := Nat.mul_le_mul_right _ hKf
        _ = f ^ 12 := by ring
        _ ≤ 8 * K ^ (ℓ - 1) * S.card := hf12
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (pow_pos (by omega) _))
  refine ⟨hX_le, w₂, S, hw₂_notZ, Finset.filter_subset _ _, hS_card, ?_⟩
  intro b hb
  exact (Finset.mem_filter.mp hb).2

open Classical in
/-- First stage of `find_depth2_tree` (Step A): finds a hub `w₂ ∉ Z`, `M` distinct neighbors
`b : Fin M → V` of `w₂`, for each `j : Fin M` a family `ℳ j` of `f^7` simple `r`-paths from `b j`
to `Y` avoiding `Z ∪ {w₂}` that are pairwise disjoint at positive indices, and `X₁ ⊆ X \ Z`
such that every `x ∈ X₁` is `ℓ`-bad with at least `f^7 / (4 * f^2)` endpoints of `ℳ j`. -/
private lemma find_depth2_tree_stage1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L ℓ r K δ M : ℕ}
    (hL : 1 ≤ L) (hℓ : 2 ≤ ℓ) (hr1 : 1 ≤ r) (hrl : r < ℓ)
    (hK : 1 ≤ K) (hδ : 1 ≤ δ) (hM : 1 ≤ M)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ)
    (Z X Y : Finset V)
    (hZX : 2 * Z.card ≤ X.card) (hXne : X.Nonempty)
    (hY : δ ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 2 * Y.card)
    (hbad : ∀ x ∈ X, Y.card ≤ (cjlF L (ℓ - 1)) ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card)
    (hZf : 4 * Z.card * ℓ * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 12)
    (hKf : 8 * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 3)
    (hrf : r ^ 2 * K ^ (r - 1) ≤ (cjlF L (ℓ - 1)) ^ 2)
    (hMf : 64 * (M + M ^ 2 * (r + 1)) ≤ (cjlF L (ℓ - 1)) ^ 5) :
    ∃ (w₂ : V) (b : Fin M → V) (ℳ : Fin M → Finset (Fin (r + 1) → V)) (X₁ : Finset V),
      w₂ ∉ Z ∧
      Function.Injective b ∧
      (∀ j, b j ∉ Z ∧ b j ≠ w₂ ∧ G.Adj w₂ (b j)) ∧
      (∀ j, (ℳ j).card = (cjlF L (ℓ - 1)) ^ 7) ∧
      (∀ j, ∀ P ∈ ℳ j, IsSimplePath G r P ∧ P 0 = b j ∧ P (Fin.last r) ∈ Y ∧
        ∀ s : Fin (r + 1), P s ∉ Z ∧ P s ≠ w₂) ∧
      (∀ j, ∀ P₁ ∈ ℳ j, ∀ P₂ ∈ ℳ j, P₁ ≠ P₂ →
        ∀ (s₁ s₂ : Fin (r + 1)), 0 < s₁.val → 0 < s₂.val → P₁ s₁ ≠ P₂ s₂) ∧
      X₁ ⊆ X \ Z ∧
      (∀ x ∈ X₁, ∀ j, (cjlF L (ℓ - 1)) ^ 7 ≤
        4 * (cjlF L (ℓ - 1)) ^ 2 *
          (((ℳ j).image (fun P => P (Fin.last r))).filter (IsEllBad G L ℓ x)).card) ∧
      X.card ≤ 2 * (16 * (cjlF L (ℓ - 1)) ^ 2) ^ M * X₁.card := by
  set f := cjlF L (ℓ - 1)
  have hf_pos : 0 < f := cjlF_pos hL (ℓ - 1)
  set X₀ := X \ Z
  set Y' := Y.filter (fun y => X₀.card ≤ 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card)
  obtain ⟨hX_le, w₂, S, hw₂_notZ, hS_sub, hS_card, hS_heavy⟩ :=
    find_depth2_tree_hub G hL hℓ hr1 hrl hK hδ hdeg Z X Y hZX hXne hY hbad hZf hKf
  let Pb : V → Finset (Fin (r + 1) → V) := fun b =>
    Finset.univ.filter (fun P : Fin (r + 1) → V =>
      IsSimplePath G r P ∧ P 0 = b ∧ P (Fin.last r) ∈ Y' ∧
      ∀ s : Fin (r + 1), P s ∉ Z ∧ P s ≠ w₂)
  set R₁ := f ^ 7
  have hR₁_pos : 0 < R₁ := pow_pos hf_pos 7
  have hex_ℳ : ∀ b ∈ S, ∃ M0 : Finset (Fin (r + 1) → V),
      M0 ⊆ Pb b ∧ M0.card = R₁ ∧
      ∀ P₁ ∈ M0, ∀ P₂ ∈ M0, P₁ ≠ P₂ →
        ∀ (s₁ s₂ : Fin (r + 1)), 0 < s₁.val → 0 < s₂.val → P₁ s₁ ≠ P₂ s₂ := by
    intro b hb
    refine find_disjoint_r_paths G hr1 hK hδ hdeg b (Pb b) ?_ ?_ hrf
    · intro P hP
      simp only [Pb, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      exact ⟨hP.1, hP.2.1⟩
    · refine le_trans (hS_heavy b hb) (le_of_eq (card_filter_eq_of_iff Finset.univ fun _ _ => Iff.rfl))
  let ℳ₀ : V → Finset (Fin (r + 1) → V) := fun b =>
    if h : b ∈ S then Classical.choose (hex_ℳ b h) else ∅
  have hℳ₀_spec : ∀ b ∈ S,
      ℳ₀ b ⊆ Pb b ∧ (ℳ₀ b).card = R₁ ∧
      ∀ P₁ ∈ ℳ₀ b, ∀ P₂ ∈ ℳ₀ b, P₁ ≠ P₂ →
        ∀ (s₁ s₂ : Fin (r + 1)), 0 < s₁.val → 0 < s₂.val → P₁ s₁ ≠ P₂ s₂ := by
    intro b hb
    simp only [ℳ₀, dif_pos hb]
    exact Classical.choose_spec (hex_ℳ b hb)
  let L_set : V → Finset V := fun b => (ℳ₀ b).image (fun P => P (Fin.last r))
  have hL_inj : ∀ b ∈ S, Set.InjOn (fun P : Fin (r + 1) → V => P (Fin.last r)) (ℳ₀ b : Set _) := by
    intro b hb P₁ hP₁ P₂ hP₂ heq
    by_contra hne
    exact (hℳ₀_spec b hb).2.2 P₁ hP₁ P₂ hP₂ hne (Fin.last r) (Fin.last r)
      (by simp; omega) (by simp; omega) heq
  have hL_card : ∀ b ∈ S, (L_set b).card = R₁ := by
    intro b hb
    rw [Finset.card_image_of_injOn (hL_inj b hb), (hℳ₀_spec b hb).2.1]
  have hL_sub_Y' : ∀ b ∈ S, L_set b ⊆ Y' := by
    intro b hb y hy
    rcases Finset.mem_image.mp hy with ⟨P, hP, rfl⟩
    have hP𝒫 := (hℳ₀_spec b hb).1 hP
    simp only [Pb, Finset.mem_filter, Finset.mem_univ, true_and] at hP𝒫
    exact hP𝒫.2.2.1
  let R_A : V → V → Prop := fun x b => R₁ ≤ 4 * f ^ 2 * ((L_set b).filter (IsEllBad G L ℓ x)).card
  have hStepA_avg : X₀.card * S.card ≤ 4 * f ^ 2 * ∑ x ∈ X₀, (S.filter (R_A x)).card := by
    set D := ∑ b ∈ S, ∑ y ∈ L_set b, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card
    have hD_ge : S.card * R₁ * X₀.card ≤ 2 * f ^ 2 * D := by
      rw [Finset.mul_sum]
      calc
        S.card * R₁ * X₀.card = ∑ _b ∈ S, R₁ * X₀.card := by simp [mul_assoc]
        _ ≤ ∑ b ∈ S, 2 * f ^ 2 * ∑ y ∈ L_set b, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [Finset.mul_sum]
          calc
            R₁ * X₀.card = ∑ _y ∈ L_set b, X₀.card := by simp [hL_card b hb]
            _ ≤ ∑ y ∈ L_set b, 2 * f ^ 2 * (X₀.filter (fun x => IsEllBad G L ℓ x y)).card := by
              refine Finset.sum_le_sum fun y hy => ?_
              exact (Finset.mem_filter.mp (hL_sub_Y' b hb hy)).2
    have hD_swap : D = ∑ x ∈ X₀, ∑ b ∈ S, ((L_set b).filter (IsEllBad G L ℓ x)).card := by
      have hinner : ∀ b ∈ S,
          ∑ y ∈ L_set b, (X₀.filter (fun x => IsEllBad G L ℓ x y)).card =
          ∑ x ∈ X₀, ((L_set b).filter (IsEllBad G L ℓ x)).card := by
        intro b _
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      dsimp only [D]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hD_ub : 4 * f ^ 2 * D ≤
        4 * f ^ 2 * R₁ * (∑ x ∈ X₀, (S.filter (R_A x)).card) + X₀.card * S.card * R₁ := by
      rw [hD_swap, Finset.mul_sum, Finset.mul_sum]
      have hterm : ∀ x ∈ X₀,
          4 * f ^ 2 * ∑ b ∈ S, ((L_set b).filter (IsEllBad G L ℓ x)).card ≤
          4 * f ^ 2 * R₁ * (S.filter (R_A x)).card + S.card * R₁ := by
        intro x _
        set S_g := S.filter (R_A x)
        set S_b := S.filter (fun b => ¬ R_A x b)
        have hsp : ∑ b ∈ S, ((L_set b).filter (IsEllBad G L ℓ x)).card =
            ∑ b ∈ S_g, ((L_set b).filter (IsEllBad G L ℓ x)).card +
            ∑ b ∈ S_b, ((L_set b).filter (IsEllBad G L ℓ x)).card :=
          (Finset.sum_filter_add_sum_filter_not S (R_A x) _).symm
        have hg : ∑ b ∈ S_g, ((L_set b).filter (IsEllBad G L ℓ x)).card ≤ S_g.card * R₁ := by
          calc
            ∑ b ∈ S_g, ((L_set b).filter (IsEllBad G L ℓ x)).card
                ≤ ∑ b ∈ S_g, (L_set b).card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
            _ = ∑ _b ∈ S_g, R₁ := Finset.sum_congr rfl fun b hb => hL_card b (Finset.mem_filter.mp hb).1
            _ = S_g.card * R₁ := by simp
        have hb : 4 * f ^ 2 * ∑ b ∈ S_b, ((L_set b).filter (IsEllBad G L ℓ x)).card ≤ S.card * R₁ := by
          rw [Finset.mul_sum]
          calc
            ∑ b ∈ S_b, 4 * f ^ 2 * ((L_set b).filter (IsEllBad G L ℓ x)).card
                ≤ ∑ _b ∈ S_b, R₁ := by
                  refine Finset.sum_le_sum fun b hb => ?_
                  simp only [S_b, R_A, Finset.mem_filter] at hb
                  omega
            _ = S_b.card * R₁ := by simp
            _ ≤ S.card * R₁ := Nat.mul_le_mul_right R₁ (Finset.card_filter_le _ _)
        rw [hsp, mul_add]
        have hg4 : 4 * f ^ 2 * ∑ b ∈ S_g, ((L_set b).filter (IsEllBad G L ℓ x)).card ≤
            4 * f ^ 2 * R₁ * S_g.card := by
          calc
            4 * f ^ 2 * ∑ b ∈ S_g, ((L_set b).filter (IsEllBad G L ℓ x)).card
                ≤ 4 * f ^ 2 * (S_g.card * R₁) := Nat.mul_le_mul_left _ hg
            _ = 4 * f ^ 2 * R₁ * S_g.card := by ring
        omega
      calc
        ∑ x ∈ X₀, 4 * f ^ 2 * ∑ b ∈ S, ((L_set b).filter (IsEllBad G L ℓ x)).card
            ≤ ∑ x ∈ X₀, (4 * f ^ 2 * R₁ * (S.filter (R_A x)).card + S.card * R₁) :=
              Finset.sum_le_sum hterm
        _ = (∑ x ∈ X₀, 4 * f ^ 2 * R₁ * (S.filter (R_A x)).card) + X₀.card * S.card * R₁ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← mul_assoc]
    have h2 : 2 * (S.card * R₁ * X₀.card) ≤ 4 * f ^ 2 * D := by
      calc
        2 * (S.card * R₁ * X₀.card) ≤ 2 * (2 * f ^ 2 * D) := Nat.mul_le_mul_left 2 hD_ge
        _ = 4 * f ^ 2 * D := by ring
    have hR₁_mul : R₁ * (X₀.card * S.card) ≤ R₁ * (4 * f ^ 2 * ∑ x ∈ X₀, (S.filter (R_A x)).card) := by
      have : X₀.card * S.card * R₁ ≤ 4 * f ^ 2 * R₁ * ∑ x ∈ X₀, (S.filter (R_A x)).card := by
        have hcomm : S.card * R₁ * X₀.card = X₀.card * S.card * R₁ := by ring
        omega
      calc
        R₁ * (X₀.card * S.card) = X₀.card * S.card * R₁ := by ring
        _ ≤ 4 * f ^ 2 * R₁ * ∑ x ∈ X₀, (S.filter (R_A x)).card := this
        _ = R₁ * (4 * f ^ 2 * ∑ x ∈ X₀, (S.filter (R_A x)).card) := by ring
    exact Nat.le_of_mul_le_mul_left hR₁_mul hR₁_pos
  have hS_jensen_Y : 4 * M * (4 * f ^ 2) ≤ S.card := by
    have h16M : 16 * M ≤ f ^ 7 := by
      have h1 : 16 * M ≤ 64 * (M + M ^ 2 * (r + 1)) := by nlinarith
      have h2 : f ^ 5 ≤ f ^ 7 := Nat.pow_le_pow_right hf_pos (by omega)
      omega
    calc
      4 * M * (4 * f ^ 2) = (16 * M) * f ^ 2 := by ring
      _ ≤ f ^ 7 * f ^ 2 := Nat.mul_le_mul_right _ h16M
      _ = f ^ 9 := by ring
      _ ≤ S.card := hS_card
  obtain ⟨B, hB_sub, hB_card, hX₀_X₁⟩ :=
    jensen_choose_exists X₀ S R_A M (4 * f ^ 2) hM (by nlinarith) hS_jensen_Y (by
      refine le_trans hStepA_avg (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x _ => ?_))
      exact le_of_eq (card_filter_eq_of_iff S fun _ _ => Iff.rfl))
  set X₁ := X₀.filter (fun x => ∀ b ∈ B, R_A x b)
  let eB := B.equivFinOfCardEq hB_card
  let b : Fin M → V := fun j => (eB.symm j).val
  have hb_inj : Function.Injective b := by
    intro j₁ j₂ heq
    exact eB.symm.injective (Subtype.ext heq)
  have hb_mem_B : ∀ j : Fin M, b j ∈ B := fun j => (eB.symm j).property
  have hb_mem_S : ∀ j : Fin M, b j ∈ S := fun j => hB_sub (hb_mem_B j)
  refine ⟨w₂, b, fun j => ℳ₀ (b j), X₁, hw₂_notZ, hb_inj, ?_, ?_, ?_, ?_,
    Finset.filter_subset _ _, ?_, ?_⟩
  · intro j
    have hbj := Finset.mem_sdiff.mp (hS_sub (hb_mem_S j))
    have hadj : G.Adj w₂ (b j) := (SimpleGraph.mem_neighborFinset G w₂ (b j)).mp hbj.1
    exact ⟨hbj.2, hadj.ne.symm, hadj⟩
  · intro j
    exact (hℳ₀_spec (b j) (hb_mem_S j)).2.1
  · intro j P hP
    have hP𝒫 := (hℳ₀_spec (b j) (hb_mem_S j)).1 hP
    simp only [Pb, Finset.mem_filter, Finset.mem_univ, true_and] at hP𝒫
    exact ⟨hP𝒫.1, hP𝒫.2.1, (Finset.mem_filter.mp hP𝒫.2.2.1).1, hP𝒫.2.2.2⟩
  · intro j
    exact (hℳ₀_spec (b j) (hb_mem_S j)).2.2
  · intro x hx j
    have hRA : R_A x (b j) := (Finset.mem_filter.mp hx).2 (b j) (hb_mem_B j)
    refine le_trans hRA (Nat.mul_le_mul_left _ (le_of_eq (card_filter_eq_of_iff _ fun _ _ => Iff.rfl)))
  · have hX₀_X₁' : X₀.card ≤ (4 * (4 * f ^ 2)) ^ M * X₁.card :=
      le_trans hX₀_X₁
        (Nat.mul_le_mul_left _ (le_of_eq (card_filter_eq_of_iff X₀ fun _ _ => Iff.rfl)))
    have h16 : 4 * (4 * f ^ 2) = 16 * f ^ 2 := by ring
    calc
      X.card ≤ 2 * X₀.card := hX_le
      _ ≤ 2 * ((4 * (4 * f ^ 2)) ^ M * X₁.card) := Nat.mul_le_mul_left 2 hX₀_X₁'
      _ = 2 * (16 * f ^ 2) ^ M * X₁.card := by rw [h16, mul_assoc]

open Classical in
/-- Lemma 4 (`find_depth2_tree`): for `1 ≤ r < ℓ`, finds a hub `w₂ ∉ Z`, `M` distinct neighbors
`b : Fin M → V` of `w₂`, a family of simple `r`-paths `T j i` rooted at `b j` ending in `Y`
(pairwise vertex-disjoint across distinct `j` and disjoint at positive indices within the same `j`,
and disjoint from `Z ∪ {w₂}`), and a large subset `X' ⊆ X \ Z` whose vertices are all `ℓ`-bad
with every leaf `T j i (Fin.last r)`. -/
private lemma find_depth2_tree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L ℓ r K δ M : ℕ}
    (hL : 1 ≤ L) (hℓ : 2 ≤ ℓ) (hr1 : 1 ≤ r) (hrl : r < ℓ)
    (hK : 1 ≤ K) (hδ : 1 ≤ δ) (hM : 1 ≤ M)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ)
    (Z X Y : Finset V)
    (hZX : 2 * Z.card ≤ X.card) (hXne : X.Nonempty)
    (hY : δ ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 2 * Y.card)
    (hbad : ∀ x ∈ X, Y.card ≤ (cjlF L (ℓ - 1)) ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card)
    (hZf : 4 * Z.card * ℓ * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 12)
    (hKf : 8 * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 3)
    (hrf : r ^ 2 * K ^ (r - 1) ≤ (cjlF L (ℓ - 1)) ^ 2)
    (hMf : 64 * (M + M ^ 2 * (r + 1)) ≤ (cjlF L (ℓ - 1)) ^ 5) :
    ∃ (w₂ : V) (b : Fin M → V) (T : Fin M → Fin M → Fin (r + 1) → V) (X' : Finset V),
      w₂ ∉ Z ∧
      Function.Injective b ∧
      (∀ j, b j ∉ Z ∧ b j ≠ w₂ ∧ G.Adj w₂ (b j)) ∧
      (∀ j i, IsSimplePath G r (T j i) ∧ T j i 0 = b j ∧ T j i (Fin.last r) ∈ Y) ∧
      (∀ j i (s : Fin (r + 1)), T j i s ∉ Z ∧ T j i s ≠ w₂) ∧
      (∀ j i (s : Fin (r + 1)) j', 0 < s.val → T j i s ≠ b j') ∧
      (∀ j₁ j₂ i₁ i₂ (s₁ s₂ : Fin (r + 1)), j₁ ≠ j₂ → T j₁ i₁ s₁ ≠ T j₂ i₂ s₂) ∧
      (∀ j i₁ i₂ (s₁ s₂ : Fin (r + 1)), i₁ ≠ i₂ → 0 < s₁.val → 0 < s₂.val →
        T j i₁ s₁ ≠ T j i₂ s₂) ∧
      X' ⊆ X \ Z ∧
      (∀ x ∈ X', ∀ j i, IsEllBad G L ℓ x (T j i (Fin.last r))) ∧
      X.card ≤ 2 * (16 * (cjlF L (ℓ - 1)) ^ 2) ^ M *
        (32 * (cjlF L (ℓ - 1)) ^ 2) ^ (M ^ 2) * X'.card := by
  set f := cjlF L (ℓ - 1)
  have hf_pos : 0 < f := cjlF_pos hL (ℓ - 1)
  set R₁ := f ^ 7
  obtain ⟨w₂, b, ℳ, X₁, hw₂_notZ, hb_inj, hb_prop, hℳ_card, hℳ_prop, hℳ_disj,
    hX₁_sub, hX₁_RA, hX_X₁⟩ :=
    find_depth2_tree_stage1 G hL hℓ hr1 hrl hK hδ hM hdeg Z X Y hZX hXne hY hbad hZf hKf hrf hMf
  set B : Finset V := Finset.univ.image b
  have hB_card : B.card = M := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  let L_set : Fin M → Finset V := fun j => (ℳ j).image (fun P => P (Fin.last r))
  have hL_inj : ∀ j : Fin M, Set.InjOn (fun P : Fin (r + 1) → V => P (Fin.last r)) (ℳ j : Set _) := by
    intro j P₁ hP₁ P₂ hP₂ heq
    by_contra hne
    exact hℳ_disj j P₁ hP₁ P₂ hP₂ hne (Fin.last r) (Fin.last r)
      (by simp; omega) (by simp; omega) heq
  have hL_card : ∀ j : Fin M, (L_set j).card = R₁ := by
    intro j
    rw [Finset.card_image_of_injOn (hL_inj j), hℳ_card j]
  -- Step B: M sequential Jensen steps to pick disjoint T 0, ..., T (M - 1)
  have hStepB : ∀ m (hm : m ≤ M),
      ∃ (Tm : Fin m → Fin M → Fin (r + 1) → V) (Xm : Finset V),
        Xm ⊆ X₁ ∧
        X₁.card ≤ (32 * f ^ 2) ^ (m * M) * Xm.card ∧
        (∀ (j : Fin m) (i : Fin M), Tm j i ∈ ℳ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) ∧
        (∀ (j : Fin m) (i : Fin M) (s : Fin (r + 1)) (j' : Fin M), 0 < s.val → Tm j i s ≠ b j') ∧
        (∀ (j₁ j₂ : Fin m) (i₁ i₂ : Fin M) (s₁ s₂ : Fin (r + 1)),
          j₁ ≠ j₂ → Tm j₁ i₁ s₁ ≠ Tm j₂ i₂ s₂) ∧
        (∀ (j : Fin m) (i₁ i₂ : Fin M) (s₁ s₂ : Fin (r + 1)),
          i₁ ≠ i₂ → 0 < s₁.val → 0 < s₂.val → Tm j i₁ s₁ ≠ Tm j i₂ s₂) ∧
        (∀ x ∈ Xm, ∀ (j : Fin m) (i : Fin M), IsEllBad G L ℓ x (Tm j i (Fin.last r))) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun j => Fin.elim0 j, X₁, Finset.Subset.refl _, by simp,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun _ _ j => Fin.elim0 j⟩
    | succ m ih =>
      intro hm
      obtain ⟨Tm, Xm, hXm_sub, hXm_card, hTm_mem, hTm_neb, hTm_disj_j, hTm_disj_i, hTm_bad⟩ :=
        ih (Nat.le_of_succ_le hm)
      set j₀ : Fin M := ⟨m, by omega⟩
      set Um : Finset V := B ∪ (Finset.univ.biUnion fun j : Fin m =>
        Finset.univ.biUnion fun i : Fin M => Finset.univ.image (Tm j i))
      have hUm_le : Um.card ≤ M + M ^ 2 * (r + 1) := by
        have hbi : (Finset.univ.biUnion fun j : Fin m =>
            Finset.univ.biUnion fun i : Fin M => Finset.univ.image (Tm j i)).card ≤
            m * M * (r + 1) := by
          calc
            (Finset.univ.biUnion fun j : Fin m =>
                Finset.univ.biUnion fun i : Fin M => Finset.univ.image (Tm j i)).card
                ≤ ∑ j : Fin m, (Finset.univ.biUnion fun i : Fin M =>
                    Finset.univ.image (Tm j i)).card := Finset.card_biUnion_le
            _ ≤ ∑ _j : Fin m, (M * (r + 1)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              calc
                (Finset.univ.biUnion fun i : Fin M => Finset.univ.image (Tm j i)).card
                    ≤ ∑ i : Fin M, (Finset.univ.image (Tm j i)).card := Finset.card_biUnion_le
                _ ≤ ∑ _i : Fin M, (r + 1) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  calc
                    (Finset.univ.image (Tm j i)).card ≤ (Finset.univ : Finset (Fin (r + 1))).card :=
                      Finset.card_image_le
                    _ = r + 1 := by simp
                _ = M * (r + 1) := by simp
            _ = m * (M * (r + 1)) := by simp
            _ = m * M * (r + 1) := by ring
        calc
          Um.card ≤ B.card + (Finset.univ.biUnion fun j : Fin m =>
              Finset.univ.biUnion fun i : Fin M => Finset.univ.image (Tm j i)).card :=
            Finset.card_union_le _ _
          _ ≤ M + m * M * (r + 1) := by rw [hB_card]; exact Nat.add_le_add_left hbi M
          _ ≤ M + M ^ 2 * (r + 1) := by
            have hmM : m * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M (by omega)
            gcongr
      set ℳ'_m := (ℳ j₀).filter (fun P => ∀ s : Fin (r + 1), 0 < s.val → P s ∉ Um)
      set ℳ_disc := (ℳ j₀).filter (fun P => ¬ (∀ s : Fin (r + 1), 0 < s.val → P s ∉ Um))
      have hdisc_le : ℳ_disc.card ≤ Um.card := by
        have hex_hit : ∀ P ∈ ℳ_disc, ∃ s : Fin (r + 1), 0 < s.val ∧ P s ∈ Um := by
          intro P hP
          simp only [ℳ_disc, Finset.mem_filter] at hP
          push Not at hP
          exact hP.2
        let hitV : (Fin (r + 1) → V) → V := fun P =>
          if h : P ∈ ℳ_disc then P (Classical.choose (hex_hit P h)) else b j₀
        refine Finset.card_le_card_of_injOn hitV ?_ ?_
        · intro P hP
          rw [Finset.mem_coe] at hP ⊢
          simp only [hitV, dif_pos hP]
          exact (Classical.choose_spec (hex_hit P hP)).2
        · intro P₁ hP₁ P₂ hP₂ heq
          rw [Finset.mem_coe] at hP₁ hP₂
          simp only [hitV, dif_pos hP₁, dif_pos hP₂] at heq
          by_contra hne
          exact hℳ_disj j₀ P₁ (Finset.mem_filter.mp hP₁).1
            P₂ (Finset.mem_filter.mp hP₂).1 hne _ _
            (Classical.choose_spec (hex_hit P₁ hP₁)).1
            (Classical.choose_spec (hex_hit P₂ hP₂)).1 heq
      set L'_m := ℳ'_m.image (fun P => P (Fin.last r))
      have hL'_sub : L'_m ⊆ L_set j₀ :=
        Finset.image_subset_image (Finset.filter_subset _ _)
      have hL'_card : L'_m.card = ℳ'_m.card :=
        Finset.card_image_of_injOn ((hL_inj j₀).mono (Finset.filter_subset _ _))
      have hL'_sdiff : (L_set j₀ \ L'_m).card ≤ Um.card := by
        have hpartM : ℳ'_m.card + ℳ_disc.card = R₁ := by
          rw [Finset.card_filter_add_card_filter_not, hℳ_card j₀]
        rw [Finset.card_sdiff_of_subset hL'_sub, hL_card j₀, hL'_card]
        omega
      have hL'_ge : R₁ - Um.card ≤ L'_m.card := by
        have hpartM : ℳ'_m.card + ℳ_disc.card = R₁ := by
          rw [Finset.card_filter_add_card_filter_not, hℳ_card j₀]
        rw [hL'_card]
        omega
      have hL'_le : L'_m.card ≤ R₁ := by
        rw [← hL_card j₀]
        exact Finset.card_le_card hL'_sub
      have hR₁_big : 64 * (M + M ^ 2 * (r + 1)) * f ^ 2 ≤ R₁ := by
        calc
          64 * (M + M ^ 2 * (r + 1)) * f ^ 2 ≤ f ^ 5 * f ^ 2 := Nat.mul_le_mul_right _ hMf
          _ = R₁ := by ring
      have hL'_jensen_Y : 4 * M * (8 * f ^ 2) ≤ L'_m.card := by
        set U := M + M ^ 2 * (r + 1)
        have hMU : M ≤ U := Nat.le_add_right _ _
        have hf1 : 1 ≤ f ^ 2 := pow_pos hf_pos 2
        have h1 : 32 * M * f ^ 2 + U ≤ 64 * U * f ^ 2 := by
          have ha : 32 * M * f ^ 2 ≤ 32 * U * f ^ 2 := by gcongr
          have hb : U ≤ 32 * U * f ^ 2 := by
            calc
              U = 1 * U * 1 := by ring
              _ ≤ 32 * U * f ^ 2 := by gcongr; omega
          linarith
        have h2 : 4 * M * (8 * f ^ 2) = 32 * M * f ^ 2 := by ring
        omega
      have hL'_avg : Xm.card * L'_m.card ≤
          (8 * f ^ 2) * ∑ x ∈ Xm, (L'_m.filter (IsEllBad G L ℓ x)).card := by
        rw [Finset.mul_sum]
        calc
          Xm.card * L'_m.card = ∑ _x ∈ Xm, L'_m.card := by simp
          _ ≤ ∑ x ∈ Xm, 8 * f ^ 2 * (L'_m.filter (IsEllBad G L ℓ x)).card := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxRA : R₁ ≤ 4 * f ^ 2 * ((L_set j₀).filter (IsEllBad G L ℓ x)).card :=
              le_trans (hX₁_RA x (hXm_sub hx) j₀)
                (Nat.mul_le_mul_left _ (le_of_eq (card_filter_eq_of_iff _ fun _ _ => Iff.rfl)))
            have hcovL : ((L_set j₀).filter (IsEllBad G L ℓ x)).card ≤
                (L'_m.filter (IsEllBad G L ℓ x)).card + (L_set j₀ \ L'_m).card := by
              have hsub : (L_set j₀).filter (IsEllBad G L ℓ x) ⊆
                  L'_m.filter (IsEllBad G L ℓ x) ∪ (L_set j₀ \ L'_m) := by
                intro y hy
                simp only [Finset.mem_filter] at hy
                by_cases hy' : y ∈ L'_m
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy', hy.2⟩)
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy.1, hy'⟩)
              exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            have h8U : 8 * f ^ 2 * Um.card ≤ R₁ := by
              have : 8 * Um.card * f ^ 2 ≤ 64 * (M + M ^ 2 * (r + 1)) * f ^ 2 := by
                have : 8 * Um.card ≤ 64 * (M + M ^ 2 * (r + 1)) := by omega
                exact Nat.mul_le_mul_right _ this
              linarith
            have h2R : 2 * R₁ ≤ 8 * f ^ 2 * (L'_m.filter (IsEllBad G L ℓ x)).card + 8 * f ^ 2 * Um.card := by
              have hstep : R₁ ≤ 4 * f ^ 2 * ((L'_m.filter (IsEllBad G L ℓ x)).card + Um.card) := by
                calc
                  R₁ ≤ 4 * f ^ 2 * ((L_set j₀).filter (IsEllBad G L ℓ x)).card := hxRA
                  _ ≤ 4 * f ^ 2 * ((L'_m.filter (IsEllBad G L ℓ x)).card + (L_set j₀ \ L'_m).card) :=
                    Nat.mul_le_mul_left _ hcovL
                  _ ≤ 4 * f ^ 2 * ((L'_m.filter (IsEllBad G L ℓ x)).card + Um.card) :=
                    Nat.mul_le_mul_left _ (Nat.add_le_add_left hL'_sdiff _)
              linarith
            omega
      obtain ⟨Dm, hDm_sub, hDm_card, hXm_next⟩ :=
        jensen_choose_exists Xm L'_m (IsEllBad G L ℓ) M (8 * f ^ 2) hM (by nlinarith) hL'_jensen_Y (by
          refine le_trans hL'_avg (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x _ => ?_))
          exact le_of_eq (card_filter_eq_of_iff L'_m fun _ _ => Iff.rfl))
      set Xnext := Xm.filter (fun x => ∀ y ∈ Dm, IsEllBad G L ℓ x y)
      let eD := Dm.equivFinOfCardEq hDm_card
      let d : Fin M → V := fun i => (eD.symm i).val
      have hd_inj : Function.Injective d := fun i₁ i₂ heq => eD.symm.injective (Subtype.ext heq)
      have hd_mem : ∀ i : Fin M, d i ∈ L'_m := fun i => hDm_sub (eD.symm i).property
      have hex_Pnew : ∀ i : Fin M, ∃ P ∈ ℳ'_m, P (Fin.last r) = d i := fun i =>
        Finset.mem_image.mp (hd_mem i)
      let Pnew : Fin M → Fin (r + 1) → V := fun i => Classical.choose (hex_Pnew i)
      have hPnew_mem : ∀ i : Fin M, Pnew i ∈ ℳ'_m := fun i => (Classical.choose_spec (hex_Pnew i)).1
      have hPnew_last : ∀ i : Fin M, Pnew i (Fin.last r) = d i := fun i =>
        (Classical.choose_spec (hex_Pnew i)).2
      have hPnew_inj : Function.Injective Pnew := by
        intro i₁ i₂ heq
        have : d i₁ = d i₂ := by rw [← hPnew_last i₁, ← hPnew_last i₂, heq]
        exact hd_inj this
      let Tnext : Fin (m + 1) → Fin M → Fin (r + 1) → V := fun j =>
        if h : j.val < m then Tm ⟨j.val, h⟩ else Pnew
      refine ⟨Tnext, Xnext, Finset.Subset.trans (Finset.filter_subset _ _) hXm_sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hXm_next' : Xm.card ≤ (4 * (8 * f ^ 2)) ^ M * Xnext.card :=
          le_trans hXm_next
            (Nat.mul_le_mul_left _ (le_of_eq (card_filter_eq_of_iff Xm fun _ _ => Iff.rfl)))
        calc
          X₁.card ≤ (32 * f ^ 2) ^ (m * M) * Xm.card := hXm_card
          _ ≤ (32 * f ^ 2) ^ (m * M) * ((4 * (8 * f ^ 2)) ^ M * Xnext.card) :=
            Nat.mul_le_mul_left _ hXm_next'
          _ = (32 * f ^ 2) ^ ((m + 1) * M) * Xnext.card := by
            have h32 : 4 * (8 * f ^ 2) = 32 * f ^ 2 := by ring
            rw [h32, ← mul_assoc, ← pow_add, add_mul, one_mul]
      · intro j i
        by_cases hj : j.val < m
        · simp only [Tnext, dif_pos hj]
          exact hTm_mem ⟨j.val, hj⟩ i
        · have hjm : j.val = m := by omega
          simp only [Tnext, dif_neg hj]
          have hjb : (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin M) = j₀ := Fin.ext hjm
          rw [hjb]
          exact (Finset.mem_filter.mp (hPnew_mem i)).1
      · intro j i s j' hs
        by_cases hj : j.val < m
        · simp only [Tnext, dif_pos hj]
          exact hTm_neb ⟨j.val, hj⟩ i s j' hs
        · simp only [Tnext, dif_neg hj]
          intro heq
          have hnotU := (Finset.mem_filter.mp (hPnew_mem i)).2 s hs
          rw [heq] at hnotU
          exact hnotU (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩))
      · intro j₁ j₂ i₁ i₂ s₁ s₂ hne
        by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
        · simp only [Tnext, dif_pos h1, dif_pos h2]
          exact hTm_disj_j ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩ i₁ i₂ s₁ s₂
            (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
        · simp only [Tnext, dif_pos h1, dif_neg h2]
          by_cases hs₂ : 0 < s₂.val
          · intro heq
            have hnotU := (Finset.mem_filter.mp (hPnew_mem i₂)).2 s₂ hs₂
            rw [← heq] at hnotU
            exact hnotU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨⟨j₁.val, h1⟩, Finset.mem_univ _, Finset.mem_biUnion.mpr
                ⟨i₁, Finset.mem_univ _, Finset.mem_image.mpr ⟨s₁, Finset.mem_univ _, rfl⟩⟩⟩))
          · have hs₂0 : s₂ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hs₂0]
            have hP0 : Pnew i₂ 0 = b j₀ :=
              (hℳ_prop j₀ _ (Finset.mem_filter.mp (hPnew_mem i₂)).1).2.1
            rw [hP0]
            by_cases hs₁ : 0 < s₁.val
            · exact hTm_neb ⟨j₁.val, h1⟩ i₁ s₁ j₀ hs₁
            · have hs₁0 : s₁ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              rw [hs₁0]
              have hT0 : Tm ⟨j₁.val, h1⟩ i₁ 0 = b ⟨j₁.val, by omega⟩ :=
                (hℳ_prop ⟨j₁.val, by omega⟩ _ (hTm_mem ⟨j₁.val, h1⟩ i₁)).2.1
              rw [hT0]
              intro heq
              have hv := congrArg Fin.val (hb_inj heq)
              dsimp only [j₀] at hv
              omega
        · simp only [Tnext, dif_neg h1, dif_pos h2]
          by_cases hs₁ : 0 < s₁.val
          · intro heq
            have hnotU := (Finset.mem_filter.mp (hPnew_mem i₁)).2 s₁ hs₁
            rw [heq] at hnotU
            exact hnotU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨⟨j₂.val, h2⟩, Finset.mem_univ _, Finset.mem_biUnion.mpr
                ⟨i₂, Finset.mem_univ _, Finset.mem_image.mpr ⟨s₂, Finset.mem_univ _, rfl⟩⟩⟩))
          · have hs₁0 : s₁ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hs₁0]
            have hP0 : Pnew i₁ 0 = b j₀ :=
              (hℳ_prop j₀ _ (Finset.mem_filter.mp (hPnew_mem i₁)).1).2.1
            rw [hP0]
            by_cases hs₂ : 0 < s₂.val
            · exact (hTm_neb ⟨j₂.val, h2⟩ i₂ s₂ j₀ hs₂).symm
            · have hs₂0 : s₂ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              rw [hs₂0]
              have hT0 : Tm ⟨j₂.val, h2⟩ i₂ 0 = b ⟨j₂.val, by omega⟩ :=
                (hℳ_prop ⟨j₂.val, by omega⟩ _ (hTm_mem ⟨j₂.val, h2⟩ i₂)).2.1
              rw [hT0]
              intro heq
              have hv := congrArg Fin.val (hb_inj heq)
              dsimp only [j₀] at hv
              omega
        · exfalso; exact hne (Fin.ext (by omega))
      · intro j i₁ i₂ s₁ s₂ hne hs₁ hs₂
        by_cases hj : j.val < m
        · simp only [Tnext, dif_pos hj]
          exact hTm_disj_i ⟨j.val, hj⟩ i₁ i₂ s₁ s₂ hne hs₁ hs₂
        · simp only [Tnext, dif_neg hj]
          exact hℳ_disj j₀ (Pnew i₁) (Finset.mem_filter.mp (hPnew_mem i₁)).1
            (Pnew i₂) (Finset.mem_filter.mp (hPnew_mem i₂)).1 (fun h => hne (hPnew_inj h)) s₁ s₂ hs₁ hs₂
      · intro x hx j i
        simp only [Xnext, Finset.mem_filter] at hx
        by_cases hj : j.val < m
        · simp only [Tnext, dif_pos hj]
          exact hTm_bad x hx.1 ⟨j.val, hj⟩ i
        · simp only [Tnext, dif_neg hj]
          rw [hPnew_last i]
          exact hx.2 (d i) (eD.symm i).property
  obtain ⟨T, X', hX'_sub, hX₁_X', hT_mem, hT_neb, hT_disj_j, hT_disj_i, hT_bad⟩ := hStepB M le_rfl
  refine ⟨w₂, b, T, X', hw₂_notZ, hb_inj, hb_prop, ?_, ?_, hT_neb, hT_disj_j, hT_disj_i,
    Finset.Subset.trans hX'_sub hX₁_sub, hT_bad, ?_⟩
  · intro j i
    have hp := hℳ_prop j (T j i) (hT_mem j i)
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · intro j i s
    exact (hℳ_prop j (T j i) (hT_mem j i)).2.2.2 s
  · calc
      X.card ≤ 2 * (16 * f ^ 2) ^ M * X₁.card := hX_X₁
      _ ≤ 2 * (16 * f ^ 2) ^ M * ((32 * f ^ 2) ^ (M * M) * X'.card) :=
        Nat.mul_le_mul_left _ hX₁_X'
      _ = 2 * (16 * f ^ 2) ^ M * (32 * f ^ 2) ^ (M ^ 2) * X'.card := by rw [sq]; ring

/- ## Section 8: Greedy Connection, Chain Assembly, and Lemma 5 -/

open Classical in
/-- Given `N` `ℓ`-bad pairs `(u t, v t)` and a forbidden set `Forb` with
`Forb.card + N * (ℓ - 1) < (cjlF L (ℓ - 1)) ^ 16`, greedily selects `N` pairwise internally
vertex-disjoint simple `ℓ`-paths connecting `u t` to `v t` whose internal vertices all avoid
`Forb`. -/
private lemma greedy_connect_ellBad {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {L ℓ : ℕ} (hℓ : 2 ≤ ℓ) (Forb : Finset V) :
    ∀ (N : ℕ) (u v : Fin N → V),
      (∀ t : Fin N, IsEllBad G L ℓ (u t) (v t)) →
      Forb.card + N * (ℓ - 1) < (cjlF L (ℓ - 1)) ^ 16 →
      ∃ Q : Fin N → Fin (ℓ + 1) → V,
        (∀ t, IsSimplePath G ℓ (Q t) ∧ Q t 0 = u t ∧ Q t (Fin.last ℓ) = v t) ∧
        (∀ t (s : Fin (ℓ + 1)), 0 < s.val → s.val < ℓ → Q t s ∉ Forb) ∧
        (∀ t₁ t₂ (s₁ s₂ : Fin (ℓ + 1)), t₁ ≠ t₂ →
          0 < s₁.val → s₁.val < ℓ → 0 < s₂.val → s₂.val < ℓ →
          Q t₁ s₁ ≠ Q t₂ s₂) := by
  intro N
  induction N with
  | zero =>
    intro u v _ _
    exact ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | succ N ih =>
    intro u v hbad hbound
    obtain ⟨Q₀, hQ₀_path, hQ₀_forb, hQ₀_disj⟩ :=
      ih (fun t => u t.castSucc) (fun t => v t.castSucc)
        (fun t => hbad t.castSucc) (by
          have : N * (ℓ - 1) ≤ (N + 1) * (ℓ - 1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
          omega)
    set IntSet : Finset V := Finset.univ.biUnion fun t : Fin N =>
      Finset.univ.image (fun i : Fin (ℓ - 1) => Q₀ t ⟨i.val + 1, by omega⟩)
    set Forb' : Finset V := Forb ∪ IntSet
    have hInt_card : IntSet.card ≤ N * (ℓ - 1) := by
      calc
        IntSet.card ≤ ∑ t : Fin N,
            (Finset.univ.image (fun i : Fin (ℓ - 1) => Q₀ t ⟨i.val + 1, by omega⟩)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _t : Fin N, (ℓ - 1) := by
          refine Finset.sum_le_sum fun t _ => ?_
          calc
            (Finset.univ.image (fun i : Fin (ℓ - 1) => Q₀ t ⟨i.val + 1, by omega⟩)).card
                ≤ (Finset.univ : Finset (Fin (ℓ - 1))).card := Finset.card_image_le
            _ = ℓ - 1 := by simp
        _ = N * (ℓ - 1) := by simp
    have hForb'_lt : Forb'.card < (cjlF L (ℓ - 1)) ^ 16 := by
      have h1 : Forb'.card ≤ Forb.card + IntSet.card := Finset.card_union_le _ _
      have h2 : N * (ℓ - 1) ≤ (N + 1) * (ℓ - 1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
      omega
    obtain ⟨_, F, hF_path, hF_disj⟩ := hbad (Fin.last N)
    have hex_good : ∃ p : Fin ((cjlF L (ℓ - 1)) ^ 16),
        ∀ s : Fin (ℓ + 1), 0 < s.val → s.val < ℓ → F p s ∉ Forb' := by
      by_contra hall
      push Not at hall
      let hit : Fin ((cjlF L (ℓ - 1)) ^ 16) → V := fun p => F p (Classical.choose (hall p))
      have hle : (Finset.univ : Finset (Fin ((cjlF L (ℓ - 1)) ^ 16))).card ≤ Forb'.card := by
        refine Finset.card_le_card_of_injOn hit ?_ ?_
        · intro p _
          rw [Finset.mem_coe]
          exact (Classical.choose_spec (hall p)).2.2
        · intro p₁ _ p₂ _ heq
          by_contra hne
          have hs₁ := Classical.choose_spec (hall p₁)
          have hs₂ := Classical.choose_spec (hall p₂)
          exact hF_disj p₁ p₂ _ _ hne hs₁.1 hs₁.2.1 hs₂.1 hs₂.2.1 heq
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨p₀, hp₀_avoid⟩ := hex_good
    let Q : Fin (N + 1) → Fin (ℓ + 1) → V := fun t =>
      if h : t.val < N then Q₀ ⟨t.val, h⟩ else F p₀
    refine ⟨Q, ?_, ?_, ?_⟩
    · intro t
      by_cases ht : t.val < N
      · simp only [Q, dif_pos ht]
        have hp := hQ₀_path ⟨t.val, ht⟩
        rwa [show (⟨t.val, ht⟩ : Fin N).castSucc = t from Fin.ext rfl] at hp
      · have htN : t = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
        simp only [Q, dif_neg ht]
        rw [htN]
        exact ⟨(hF_path p₀).1.1, (hF_path p₀).2.1, (hF_path p₀).2.2⟩
    · intro t s hs0 hsl
      by_cases ht : t.val < N
      · simp only [Q, dif_pos ht]
        exact hQ₀_forb ⟨t.val, ht⟩ s hs0 hsl
      · simp only [Q, dif_neg ht]
        intro hmem
        exact hp₀_avoid s hs0 hsl (Finset.mem_union_left _ hmem)
    · intro t₁ t₂ s₁ s₂ hne hs₁0 hs₁l hs₂0 hs₂l
      by_cases h1 : t₁.val < N <;> by_cases h2 : t₂.val < N
      · simp only [Q, dif_pos h1, dif_pos h2]
        exact hQ₀_disj ⟨t₁.val, h1⟩ ⟨t₂.val, h2⟩ s₁ s₂
          (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hs₁0 hs₁l hs₂0 hs₂l
      · simp only [Q, dif_pos h1, dif_neg h2]
        intro heq
        have havoid := hp₀_avoid s₂ hs₂0 hs₂l
        rw [← heq] at havoid
        apply havoid
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨t₁.val, h1⟩, Finset.mem_univ _, ?_⟩)
        refine Finset.mem_image.mpr ⟨⟨s₁.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · simp only [Q, dif_neg h1, dif_pos h2]
        intro heq
        have havoid := hp₀_avoid s₁ hs₁0 hs₁l
        rw [heq] at havoid
        apply havoid
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨t₂.val, h2⟩, Finset.mem_univ _, ?_⟩)
        refine Finset.mem_image.mpr ⟨⟨s₂.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · exfalso; exact hne (Fin.ext (by omega))

/-- Unified assembly of `HasPsiKComplete G k M` (`k = q * ℓ + r`, `q ≥ 1`, `ℓ ≥ 2`, `r < ℓ`) from
hubs `w₁, w₂`, leaves `a, b`, tail `r`-paths `T` (constant `b j` when `r = 0`), waypoints `W`,
and internally disjoint connecting `ℓ`-paths `Q`. -/
private lemma build_psiKComplete_from_chain {V : Type*} (G : SimpleGraph V)
    {k q ℓ r M : ℕ} (hk : k = q * ℓ + r) (hq : 1 ≤ q) (hℓ : 2 ≤ ℓ) (_hrl : r < ℓ)
    (w₁ w₂ : V) (a b : Fin M → V)
    (T : Fin M → Fin M → Fin (r + 1) → V)
    (W : Fin M → Fin M → Fin (q + 1) → V)
    (Q : Fin M → Fin M → Fin q → Fin (ℓ + 1) → V)
    (hw12 : w₁ ≠ w₂)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_prop : ∀ i, a i ≠ w₁ ∧ a i ≠ w₂ ∧ G.Adj w₁ (a i))
    (hb_prop : ∀ j, b j ≠ w₁ ∧ b j ≠ w₂ ∧ G.Adj w₂ (b j))
    (hab : ∀ i j, a i ≠ b j)
    (hT_path : ∀ j i, IsSimplePath G r (T j i) ∧ T j i 0 = b j)
    (hT_avoid : ∀ j i (s : Fin (r + 1)), 0 < s.val →
      T j i s ≠ w₁ ∧ T j i s ≠ w₂ ∧ (∀ i', T j i s ≠ a i') ∧ (∀ j', T j i s ≠ b j'))
    (hT_inj : ∀ j₁ j₂ i₁ i₂ (s₁ s₂ : Fin (r + 1)),
      0 < s₁.val → 0 < s₂.val → T j₁ i₁ s₁ = T j₂ i₂ s₂ → j₁ = j₂ ∧ i₁ = i₂ ∧ s₁ = s₂)
    (hW_zero : ∀ i j, W i j 0 = a i)
    (hW_last : ∀ i j, W i j (Fin.last q) = T j i (Fin.last r))
    (hW_avoid : ∀ i j (c : Fin (q + 1)), 0 < c.val → c.val < q →
      W i j c ≠ w₁ ∧ W i j c ≠ w₂ ∧ (∀ i', W i j c ≠ a i') ∧ (∀ j', W i j c ≠ b j') ∧
      (∀ j' i' (s : Fin (r + 1)), 0 < s.val → W i j c ≠ T j' i' s))
    (hW_inj : ∀ i₁ j₁ i₂ j₂ (c₁ c₂ : Fin (q + 1)),
      0 < c₁.val → c₁.val < q → 0 < c₂.val → c₂.val < q →
      W i₁ j₁ c₁ = W i₂ j₂ c₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ c₁ = c₂)
    (hQ_path : ∀ i j (c : Fin q),
      IsSimplePath G ℓ (Q i j c) ∧ Q i j c 0 = W i j c.castSucc ∧ Q i j c (Fin.last ℓ) = W i j c.succ)
    (hQ_avoid : ∀ i j (c : Fin q) (s : Fin (ℓ + 1)), 0 < s.val → s.val < ℓ →
      Q i j c s ≠ w₁ ∧ Q i j c s ≠ w₂ ∧ (∀ i', Q i j c s ≠ a i') ∧ (∀ j', Q i j c s ≠ b j') ∧
      (∀ j' i' (s' : Fin (r + 1)), 0 < s'.val → Q i j c s ≠ T j' i' s') ∧
      (∀ i' j' (c' : Fin (q + 1)), 0 < c'.val → c'.val < q → Q i j c s ≠ W i' j' c'))
    (hQ_inj : ∀ i₁ j₁ i₂ j₂ (c₁ c₂ : Fin q) (s₁ s₂ : Fin (ℓ + 1)),
      0 < s₁.val → s₁.val < ℓ → 0 < s₂.val → s₂.val < ℓ →
      Q i₁ j₁ c₁ s₁ = Q i₂ j₂ c₂ s₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ c₁ = c₂ ∧ s₁ = s₂) :
    HasPsiKComplete G k M := by
  have hℓ_pos : 0 < ℓ := by omega
  have hqℓ_pos : 0 < q * ℓ := Nat.mul_pos (by omega) hℓ_pos
  let P : Fin M → Fin M → Fin (k + 1) → V := fun i j idx =>
    if h : idx.val < q * ℓ then
      Q i j ⟨idx.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h⟩
        ⟨idx.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩
    else
      T j i ⟨r - (idx.val - q * ℓ), by omega⟩
  -- Helper: value at 0
  have hP_zero : ∀ i j, P i j 0 = a i := by
    intro i j
    simp only [P, Fin.val_zero, dif_pos hqℓ_pos, Nat.zero_div, Nat.zero_mod]
    have h0l : (⟨0, Nat.lt_succ_of_lt (Nat.mod_lt 0 hℓ_pos)⟩ : Fin (ℓ + 1)) = 0 := rfl
    rw [h0l, (hQ_path i j _).2.1]
    exact hW_zero i j
  -- Helper: value at last k
  have hP_last : ∀ i j, P i j (Fin.last k) = b j := by
    intro i j
    have hnot : ¬ (Fin.last k).val < q * ℓ := by simp only [Fin.val_last]; omega
    simp only [P, dif_neg hnot, Fin.val_last]
    have hr0 : (⟨r - (k - q * ℓ), by omega⟩ : Fin (r + 1)) = 0 :=
      Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hr0]
    exact (hT_path j i).2
  -- Helper: if n > 0 and n % ℓ = 0, then n / ℓ > 0
  have hdiv_pos : ∀ (n : ℕ), 0 < n → n % ℓ = 0 → 0 < n / ℓ := fun n hn0 hnm => by
    by_contra hc0
    have h0 : n / ℓ = 0 := Nat.eq_zero_of_not_pos hc0
    have hdiv := Nat.div_add_mod n ℓ
    rw [h0, mul_zero, hnm] at hdiv
    omega
  -- Helper: internal vertices avoid {w₁, w₂, a, b}
  have hP_avoid : ∀ i j (idx : Fin (k + 1)), 0 < idx.val → idx.val < k →
      P i j idx ≠ w₁ ∧ P i j idx ≠ w₂ ∧ (∀ i', P i j idx ≠ a i') ∧ (∀ j', P i j idx ≠ b j') := by
    intro i j idx h0 hklt
    by_cases hlt : idx.val < q * ℓ
    · simp only [P, dif_pos hlt]
      by_cases hmod : idx.val % ℓ = 0
      · have h0l : (⟨idx.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩ : Fin (ℓ + 1)) = 0 :=
          Fin.ext hmod
        rw [h0l, (hQ_path i j _).2.1]
        have hcpos : 0 < idx.val / ℓ := hdiv_pos idx.val h0 hmod
        have hclt : idx.val / ℓ < q := (Nat.div_lt_iff_lt_mul hℓ_pos).mpr hlt
        have hW := hW_avoid i j ⟨idx.val / ℓ, by omega⟩ hcpos hclt
        exact ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1⟩
      · have hQ := hQ_avoid i j ⟨idx.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr hlt⟩
          ⟨idx.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩
          (by dsimp only; omega) (by dsimp only; exact Nat.mod_lt _ hℓ_pos)
        exact ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩
    · simp only [P, dif_neg hlt]
      exact hT_avoid j i ⟨r - (idx.val - q * ℓ), by omega⟩ (by dsimp only; omega)
  -- Helper: internal vertices are globally injective across (i, j, idx)
  have hP_int_inj : ∀ i₁ j₁ i₂ j₂ (idx₁ idx₂ : Fin (k + 1)),
      0 < idx₁.val → idx₁.val < k → 0 < idx₂.val → idx₂.val < k →
      P i₁ j₁ idx₁ = P i₂ j₂ idx₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ idx₁ = idx₂ := by
    intro i₁ j₁ i₂ j₂ idx₁ idx₂ h10 h1k h20 h2k heq
    by_cases h1 : idx₁.val < q * ℓ <;> by_cases h2 : idx₂.val < q * ℓ
    · simp only [P, dif_pos h1, dif_pos h2] at heq
      set c₁ : Fin q := ⟨idx₁.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h1⟩
      set s₁ : Fin (ℓ + 1) := ⟨idx₁.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩
      set c₂ : Fin q := ⟨idx₂.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h2⟩
      set s₂ : Fin (ℓ + 1) := ⟨idx₂.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩
      by_cases hm1 : idx₁.val % ℓ = 0 <;> by_cases hm2 : idx₂.val % ℓ = 0
      · have hs10 : s₁ = 0 := Fin.ext hm1
        have hs20 : s₂ = 0 := Fin.ext hm2
        rw [hs10, hs20, (hQ_path i₁ j₁ c₁).2.1, (hQ_path i₂ j₂ c₂).2.1] at heq
        have hc1pos : 0 < c₁.castSucc.val := hdiv_pos idx₁.val h10 hm1
        have hc2pos : 0 < c₂.castSucc.val := hdiv_pos idx₂.val h20 hm2
        obtain ⟨hi, hj, hc⟩ := hW_inj i₁ j₁ i₂ j₂ c₁.castSucc c₂.castSucc
          hc1pos c₁.isLt hc2pos c₂.isLt heq
        refine ⟨hi, hj, Fin.ext ?_⟩
        have hdiv_eq : idx₁.val / ℓ = idx₂.val / ℓ := congrArg Fin.val hc
        have hd1 := Nat.div_add_mod idx₁.val ℓ
        have hd2 := Nat.div_add_mod idx₂.val ℓ
        rw [← hd1, ← hd2, hdiv_eq, hm1, hm2]
      · exfalso
        have hs10 : s₁ = 0 := Fin.ext hm1
        rw [hs10, (hQ_path i₁ j₁ c₁).2.1] at heq
        have hc1pos : 0 < c₁.castSucc.val := hdiv_pos idx₁.val h10 hm1
        exact (hQ_avoid i₂ j₂ c₂ s₂ (by dsimp only [s₂]; omega)
          (by dsimp only [s₂]; exact Nat.mod_lt _ hℓ_pos)).2.2.2.2.2 i₁ j₁ c₁.castSucc
          hc1pos c₁.isLt heq.symm
      · exfalso
        have hs20 : s₂ = 0 := Fin.ext hm2
        rw [hs20, (hQ_path i₂ j₂ c₂).2.1] at heq
        have hc2pos : 0 < c₂.castSucc.val := hdiv_pos idx₂.val h20 hm2
        exact (hQ_avoid i₁ j₁ c₁ s₁ (by dsimp only [s₁]; omega)
          (by dsimp only [s₁]; exact Nat.mod_lt _ hℓ_pos)).2.2.2.2.2 i₂ j₂ c₂.castSucc
          hc2pos c₂.isLt heq
      · obtain ⟨hi, hj, hc, hs⟩ := hQ_inj i₁ j₁ i₂ j₂ c₁ c₂ s₁ s₂
          (by dsimp only [s₁]; omega) (by dsimp only [s₁]; exact Nat.mod_lt _ hℓ_pos)
          (by dsimp only [s₂]; omega) (by dsimp only [s₂]; exact Nat.mod_lt _ hℓ_pos) heq
        refine ⟨hi, hj, Fin.ext ?_⟩
        have hdiv_eq : idx₁.val / ℓ = idx₂.val / ℓ := congrArg Fin.val hc
        have hmod_eq : idx₁.val % ℓ = idx₂.val % ℓ := congrArg Fin.val hs
        have hd1 := Nat.div_add_mod idx₁.val ℓ
        have hd2 := Nat.div_add_mod idx₂.val ℓ
        rw [← hd1, ← hd2, hdiv_eq, hmod_eq]
    · exfalso
      simp only [P, dif_pos h1, dif_neg h2] at heq
      set c₁ : Fin q := ⟨idx₁.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h1⟩
      set s₁ : Fin (ℓ + 1) := ⟨idx₁.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩
      by_cases hm1 : idx₁.val % ℓ = 0
      · have hs10 : s₁ = 0 := Fin.ext hm1
        rw [hs10, (hQ_path i₁ j₁ c₁).2.1] at heq
        have hc1pos : 0 < c₁.castSucc.val := hdiv_pos idx₁.val h10 hm1
        exact (hW_avoid i₁ j₁ c₁.castSucc hc1pos c₁.isLt).2.2.2.2 j₂ i₂
          ⟨r - (idx₂.val - q * ℓ), by omega⟩ (by dsimp only; omega) heq
      · exact (hQ_avoid i₁ j₁ c₁ s₁ (by dsimp only [s₁]; omega)
          (by dsimp only [s₁]; exact Nat.mod_lt _ hℓ_pos)).2.2.2.2.1 j₂ i₂
          ⟨r - (idx₂.val - q * ℓ), by omega⟩ (by dsimp only; omega) heq
    · exfalso
      simp only [P, dif_neg h1, dif_pos h2] at heq
      set c₂ : Fin q := ⟨idx₂.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h2⟩
      set s₂ : Fin (ℓ + 1) := ⟨idx₂.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩
      by_cases hm2 : idx₂.val % ℓ = 0
      · have hs20 : s₂ = 0 := Fin.ext hm2
        rw [hs20, (hQ_path i₂ j₂ c₂).2.1] at heq
        have hc2pos : 0 < c₂.castSucc.val := hdiv_pos idx₂.val h20 hm2
        exact (hW_avoid i₂ j₂ c₂.castSucc hc2pos c₂.isLt).2.2.2.2 j₁ i₁
          ⟨r - (idx₁.val - q * ℓ), by omega⟩ (by dsimp only; omega) heq.symm
      · exact (hQ_avoid i₂ j₂ c₂ s₂ (by dsimp only [s₂]; omega)
          (by dsimp only [s₂]; exact Nat.mod_lt _ hℓ_pos)).2.2.2.2.1 j₁ i₁
          ⟨r - (idx₁.val - q * ℓ), by omega⟩ (by dsimp only; omega) heq.symm
    · simp only [P, dif_neg h1, dif_neg h2] at heq
      obtain ⟨hj, hi, hs⟩ := hT_inj j₁ j₂ i₁ i₂
        ⟨r - (idx₁.val - q * ℓ), by omega⟩ ⟨r - (idx₂.val - q * ℓ), by omega⟩
        (by dsimp only; omega) (by dsimp only; omega) heq
      have hval : r - (idx₁.val - q * ℓ) = r - (idx₂.val - q * ℓ) := congrArg Fin.val hs
      exact ⟨hi, hj, Fin.ext (by omega)⟩
  -- Assemble HasPsiKComplete G k M
  refine ⟨w₁, w₂, a, b, P, hw12, ha_inj, hb_inj, ha_prop, hb_prop, hab, ?_, hP_avoid, hP_int_inj⟩
  intro i j
  refine ⟨⟨?_, ?_⟩, hP_zero i j, hP_last i j⟩
  · -- Function.Injective (P i j)
    intro idx₁ idx₂ heq
    by_cases h10 : idx₁.val = 0
    · have hi1 : idx₁ = 0 := Fin.ext h10
      rw [hi1, hP_zero i j] at heq
      by_cases h20 : idx₂.val = 0
      · exact hi1.trans (Fin.ext h20).symm
      · by_cases h2k : idx₂.val = k
        · exfalso
          have hi2 : idx₂ = Fin.last k := Fin.ext h2k
          rw [hi2, hP_last i j] at heq
          exact hab i j heq
        · exfalso
          exact (hP_avoid i j idx₂ (by omega) (by omega)).2.2.1 i heq.symm
    · by_cases h1k : idx₁.val = k
      · have hi1 : idx₁ = Fin.last k := Fin.ext h1k
        rw [hi1, hP_last i j] at heq
        by_cases h20 : idx₂.val = 0
        · exfalso
          have hi2 : idx₂ = 0 := Fin.ext h20
          rw [hi2, hP_zero i j] at heq
          exact hab i j heq.symm
        · by_cases h2k : idx₂.val = k
          · exact hi1.trans (Fin.ext h2k).symm
          · exfalso
            exact (hP_avoid i j idx₂ (by omega) (by omega)).2.2.2 j heq.symm
      · by_cases h20 : idx₂.val = 0
        · exfalso
          have hi2 : idx₂ = 0 := Fin.ext h20
          rw [hi2, hP_zero i j] at heq
          exact (hP_avoid i j idx₁ (by omega) (by omega)).2.2.1 i heq
        · by_cases h2k : idx₂.val = k
          · exfalso
            have hi2 : idx₂ = Fin.last k := Fin.ext h2k
            rw [hi2, hP_last i j] at heq
            exact (hP_avoid i j idx₁ (by omega) (by omega)).2.2.2 j heq
          · exact (hP_int_inj i j i j idx₁ idx₂ (by omega) (by omega) (by omega) (by omega) heq).2.2
  · -- Adjacency along P i j
    intro idx
    by_cases h1 : idx.val + 1 < q * ℓ
    · have h0 : idx.val < q * ℓ := by omega
      simp only [P, Fin.val_castSucc, Fin.val_succ, dif_pos h0, dif_pos h1]
      set c : Fin q := ⟨idx.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h0⟩
      set s : Fin ℓ := ⟨idx.val % ℓ, Nat.mod_lt _ hℓ_pos⟩
      by_cases hmod : idx.val % ℓ + 1 < ℓ
      · have hdiv_succ : (idx.val + 1) / ℓ = idx.val / ℓ := by
          have hd := Nat.div_add_mod idx.val ℓ
          have : idx.val + 1 = ℓ * (idx.val / ℓ) + (idx.val % ℓ + 1) := by omega
          rw [this, Nat.mul_add_div hℓ_pos, Nat.div_eq_of_lt hmod, add_zero]
        have hmod_succ : (idx.val + 1) % ℓ = idx.val % ℓ + 1 := by
          have hd := Nat.div_add_mod idx.val ℓ
          have : idx.val + 1 = ℓ * (idx.val / ℓ) + (idx.val % ℓ + 1) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
        have hc_eq : (⟨(idx.val + 1) / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h1⟩ : Fin q) = c :=
          Fin.ext hdiv_succ
        have hs_cast : (⟨idx.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩ : Fin (ℓ + 1)) =
            s.castSucc := rfl
        have hs_succ : (⟨(idx.val + 1) % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩ : Fin (ℓ + 1)) =
            s.succ := Fin.ext hmod_succ
        rw [hc_eq, hs_cast, hs_succ]
        exact (hQ_path i j c).1.2 s
      · have hmod_eq : idx.val % ℓ + 1 = ℓ := by have := Nat.mod_lt idx.val hℓ_pos; omega
        have hdiv_succ : (idx.val + 1) / ℓ = idx.val / ℓ + 1 := by
          have hd := Nat.div_add_mod idx.val ℓ
          have : idx.val + 1 = ℓ * (idx.val / ℓ + 1) := by nlinarith
          rw [this, Nat.mul_div_right _ hℓ_pos]
        have hmod_succ : (idx.val + 1) % ℓ = 0 := by
          have hd := Nat.div_add_mod idx.val ℓ
          have : idx.val + 1 = ℓ * (idx.val / ℓ + 1) := by nlinarith
          rw [this, Nat.mul_mod_right]
        have hs_succ0 :
            (⟨(idx.val + 1) % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩ : Fin (ℓ + 1)) = 0 :=
          Fin.ext hmod_succ
        rw [hs_succ0, (hQ_path i j _).2.1]
        have hc_next :
            (⟨(idx.val + 1) / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h1⟩ : Fin q).castSucc = c.succ :=
          Fin.ext hdiv_succ
        rw [hc_next, ← (hQ_path i j c).2.2]
        have hs_cast : (⟨idx.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩ : Fin (ℓ + 1)) =
            s.castSucc := rfl
        have hs_last : Fin.last ℓ = s.succ := Fin.ext (by simp only [Fin.val_last, Fin.val_succ, s]; omega)
        rw [hs_cast, hs_last]
        exact (hQ_path i j c).1.2 s
    · by_cases h0 : idx.val < q * ℓ
      · have heq_ql : idx.val + 1 = q * ℓ := by omega
        simp only [P, Fin.val_castSucc, Fin.val_succ, dif_pos h0, dif_neg h1]
        have hdiv_q : idx.val / ℓ = q - 1 := by
          have h1' : idx.val = ℓ * (q - 1) + (ℓ - 1) := by
            have : q * ℓ = ℓ * (q - 1) + ℓ := by
              calc
                q * ℓ = (q - 1 + 1) * ℓ := by congr 1; omega
                _ = ℓ * (q - 1) + ℓ := by ring
            omega
          rw [h1', Nat.mul_add_div hℓ_pos, Nat.div_eq_of_lt (by omega : ℓ - 1 < ℓ), add_zero]
        have hmod_q : idx.val % ℓ = ℓ - 1 := by
          have h1' : idx.val = ℓ * (q - 1) + (ℓ - 1) := by
            have : q * ℓ = ℓ * (q - 1) + ℓ := by
              calc
                q * ℓ = (q - 1 + 1) * ℓ := by congr 1; omega
                _ = ℓ * (q - 1) + ℓ := by ring
            omega
          rw [h1', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
        set c : Fin q := ⟨idx.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h0⟩
        set s : Fin ℓ := ⟨idx.val % ℓ, Nat.mod_lt _ hℓ_pos⟩
        have hr_last : (⟨r - (idx.val + 1 - q * ℓ), by omega⟩ : Fin (r + 1)) = Fin.last r :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        have hc_last : Fin.last q = c.succ :=
          Fin.ext (by simp only [Fin.val_last, Fin.val_succ, c]; omega)
        rw [hr_last, ← hW_last i j, hc_last, ← (hQ_path i j c).2.2]
        have hs_cast : (⟨idx.val % ℓ, Nat.lt_succ_of_lt (Nat.mod_lt _ hℓ_pos)⟩ : Fin (ℓ + 1)) =
            s.castSucc := rfl
        have hs_last : Fin.last ℓ = s.succ :=
          Fin.ext (by simp only [Fin.val_last, Fin.val_succ, s]; omega)
        rw [hs_cast, hs_last]
        exact (hQ_path i j c).1.2 s
      · simp only [P, Fin.val_castSucc, Fin.val_succ, dif_neg h0, dif_neg h1]
        have hidx_lt : idx.val < q * ℓ + r := by omega
        set t : Fin r := ⟨r - (idx.val + 1 - q * ℓ), by omega⟩
        have hcast : (⟨r - (idx.val + 1 - q * ℓ), by omega⟩ : Fin (r + 1)) = t.castSucc := rfl
        have hsucc : (⟨r - (idx.val - q * ℓ), by omega⟩ : Fin (r + 1)) = t.succ :=
          Fin.ext (by simp only [Fin.val_succ, t]; omega)
        rw [hcast, hsucc]
        exact ((hT_path j i).1.2 t).symm

open Classical in
/-- From many admissible-not-good `ℓ`-paths with `P 1 = v`, extracts sets `X ⊆ N(v)` and `Y`
with dense `ℓ`-bad pairs and lower bounds `δ ^ (ℓ - 1) ≤ f ^ 2 * Y.card` and
`δ ≤ f ^ 2 * X.card`. -/
private lemma admissible_notGood_dense_XY {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L ℓ K δ : ℕ}
    (hL : 1 ≤ L) (hℓ : 2 ≤ ℓ) (hK : 1 ≤ K) (hδ : 1 ≤ δ)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ) (v : V)
    (hgt : 2 * (K * δ) ^ ℓ <
      cjlF L (ℓ - 1) * (Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
        IsAdmissiblePath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P ∧ P 1 = v)).card) :
    ∃ X Y : Finset V,
      X ⊆ G.neighborFinset v ∧
      δ ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 2 * Y.card ∧
      δ ≤ (cjlF L (ℓ - 1)) ^ 2 * X.card ∧
      ∀ x ∈ X, Y.card ≤ (cjlF L (ℓ - 1)) ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card := by
  set f := cjlF L (ℓ - 1)
  have hf_pos : 0 < f := cjlF_pos hL (ℓ - 1)
  have hKδ_pos : 0 < K * δ := Nat.mul_pos hK hδ
  set BadP := Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
    IsAdmissiblePath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P ∧ P 1 = v)
  set Y : Finset V := Finset.univ.filter (fun y : V =>
    ∃ Q : Fin (ℓ - 1 + 1) → V, IsGoodPath G L (ℓ - 1) Q ∧ Q 0 = v ∧ Q (Fin.last (ℓ - 1)) = y)
  have hY_le : Y.card ≤ (K * δ) ^ (ℓ - 1) := by
    have hex : ∀ y ∈ Y, ∃ Q : Fin (ℓ - 1 + 1) → V,
        IsSimplePath G (ℓ - 1) Q ∧ Q 0 = v ∧ Q (Fin.last (ℓ - 1)) = y := by
      intro y hy
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨Q, hQ, hQ0, hQl⟩
      exact ⟨Q, (isGoodPath_imp_isAdmissiblePath hQ).1, hQ0, hQl⟩
    let wit : V → Fin (ℓ - 1 + 1) → V := fun y =>
      if h : y ∈ Y then Classical.choose (hex y h) else fun _ => v
    calc
      Y.card ≤ (Finset.univ.filter (fun Q : Fin (ℓ - 1 + 1) → V =>
          IsSimplePath G (ℓ - 1) Q ∧ Q 0 = v)).card := by
        refine Finset.card_le_card_of_injOn wit ?_ ?_
        · intro y hy
          rw [Finset.mem_coe] at hy ⊢
          simp only [wit, dif_pos hy, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(Classical.choose_spec (hex y hy)).1, (Classical.choose_spec (hex y hy)).2.1⟩
        · intro y₁ hy₁ y₂ hy₂ heq
          rw [Finset.mem_coe] at hy₁ hy₂
          simp only [wit, dif_pos hy₁, dif_pos hy₂] at heq
          have h1 := (Classical.choose_spec (hex y₁ hy₁)).2.2
          have h2 := (Classical.choose_spec (hex y₂ hy₂)).2.2
          rw [← h1, ← h2, heq]
      _ ≤ (K * δ) ^ (ℓ - 1) := card_simplePaths_from_le G hdeg v (ℓ - 1)
  -- Partition BadP by (P 0, P (Fin.last ℓ)) ∈ BadPairs
  set BadPairs := (G.neighborFinset v ×ˢ Y).filter (fun p => IsEllBad G L ℓ p.1 p.2)
  have hBadP_le : BadP.card ≤ BadPairs.card * f := by
    have h1_val : (1 : Fin (ℓ + 1)).val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < ℓ + 1)]
    have hmaps : ∀ P ∈ BadP, (P 0, P (Fin.last ℓ)) ∈ BadPairs := by
      intro P hP
      simp only [BadP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      simp only [BadPairs, Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_neighborFinset]
      refine ⟨⟨?_, ?_⟩, many_disjoint_of_admissible_not_good hL hℓ hP.1 hP.2.1⟩
      · have hadj := hP.1.1.2 ⟨0, by omega⟩
        have h0 : (⟨0, by omega⟩ : Fin ℓ).castSucc = 0 := rfl
        have h1 : (⟨0, by omega⟩ : Fin ℓ).succ = 1 := Fin.ext (by simp only [Fin.val_succ, h1_val])
        rw [h0, h1, hP.2.2] at hadj
        exact hadj.symm
      · simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨subPath P 1 ℓ (by omega) le_rfl, hP.1.2 1 ℓ (by omega) le_rfl (by omega), ?_, ?_⟩
        · simp only [subPath]
          convert hP.2.2 using 2
          exact Fin.ext (by simp only [Fin.val_zero, add_zero, h1_val])
        · simp only [subPath]
          congr 1
          exact Fin.ext (by simp only [Fin.val_last]; omega)
    have hfiber : ∀ p ∈ BadPairs,
        (BadP.filter (fun P => (P 0, P (Fin.last ℓ)) = p)).card ≤ f := by
      intro p hp
      simp only [BadPairs, Finset.mem_filter, Finset.mem_product] at hp
      have hy : p.2 ∈ Y := hp.1.2
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      calc
        (BadP.filter (fun P => (P 0, P (Fin.last ℓ)) = p)).card
            ≤ (Finset.univ.filter (fun Q : Fin (ℓ - 1 + 1) → V =>
                IsAdmissiblePath G L (ℓ - 1) Q ∧ Q 0 = v ∧ Q (Fin.last (ℓ - 1)) = p.2)).card := by
          refine Finset.card_le_card_of_injOn (fun P => subPath P 1 ℓ (by omega) le_rfl) ?_ ?_
          · intro P hP
            simp only [Finset.mem_coe, Finset.mem_filter, BadP, Finset.mem_univ, true_and] at hP ⊢
            refine ⟨isGoodPath_imp_isAdmissiblePath (hP.1.1.2 1 ℓ (by omega) le_rfl (by omega)),
              ?_, ?_⟩
            · simp only [subPath]
              convert hP.1.2.2 using 2
              exact Fin.ext (by simp only [Fin.val_zero, add_zero, h1_val])
            · simp only [subPath]
              convert congrArg Prod.snd hP.2 using 2
              exact Fin.ext (by simp only [Fin.val_last]; omega)
          · intro P₁ hP₁ P₂ hP₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, BadP, Finset.mem_univ, true_and] at hP₁ hP₂
            funext r
            by_cases hr0 : r.val = 0
            · have hr : r = 0 := Fin.ext hr0
              have h10 : P₁ 0 = p.1 := congrArg Prod.fst hP₁.2
              have h20 : P₂ 0 = p.1 := congrArg Prod.fst hP₂.2
              rw [hr, h10, h20]
            · have hsub := congrFun heq ⟨r.val - 1, by omega⟩
              simp only [subPath] at hsub
              convert hsub using 2 <;> exact Fin.ext (by dsimp only; omega)
        _ ≤ f := le_trans (le_of_eq (card_filter_eq_of_iff _ fun _ _ => Iff.rfl))
          (card_admissible_le_of_isGoodPath hL (by omega) hy)
    calc
      BadP.card = ∑ p ∈ BadPairs, (BadP.filter (fun P => (P 0, P (Fin.last ℓ)) = p)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise hmaps]
      _ ≤ ∑ _p ∈ BadPairs, f := Finset.sum_le_sum hfiber
      _ = BadPairs.card * f := by simp
  have hBP_gt : 2 * (K * δ) ^ ℓ < f ^ 2 * BadPairs.card := by
    calc
      2 * (K * δ) ^ ℓ < f * BadP.card := hgt
      _ ≤ f * (BadPairs.card * f) := Nat.mul_le_mul_left f hBadP_le
      _ = f ^ 2 * BadPairs.card := by ring
  have hBP_sum : BadPairs.card =
      ∑ x ∈ G.neighborFinset v, (Y.filter (IsEllBad G L ℓ x)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hdeg_v : (G.neighborFinset v).card ≤ K * δ := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v
  have hY_lb : δ ^ (ℓ - 1) ≤ f ^ 2 * Y.card := by
    have hBP_upper : BadPairs.card ≤ (K * δ) * Y.card := by
      calc
        BadPairs.card ≤ (G.neighborFinset v ×ˢ Y).card := Finset.card_filter_le _ _
        _ = (G.neighborFinset v).card * Y.card := Finset.card_product _ _
        _ ≤ (K * δ) * Y.card := Nat.mul_le_mul_right Y.card hdeg_v
    have hmul : (K * δ) * δ ^ (ℓ - 1) ≤ (K * δ) * (f ^ 2 * Y.card) := by
      have hpow : (K * δ) ^ ℓ = (K * δ) * (K * δ) ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
      have hδK : δ ^ (ℓ - 1) ≤ (K * δ) ^ (ℓ - 1) :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_left δ hK) _
      calc
        (K * δ) * δ ^ (ℓ - 1) ≤ (K * δ) * (K * δ) ^ (ℓ - 1) := Nat.mul_le_mul_left _ hδK
        _ = (K * δ) ^ ℓ := hpow.symm
        _ ≤ 2 * (K * δ) ^ ℓ := by omega
        _ ≤ f ^ 2 * BadPairs.card := le_of_lt hBP_gt
        _ ≤ f ^ 2 * ((K * δ) * Y.card) := Nat.mul_le_mul_left _ hBP_upper
        _ = (K * δ) * (f ^ 2 * Y.card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hKδ_pos
  set X := (G.neighborFinset v).filter (fun x => Y.card ≤ f ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card)
  set Xlo := (G.neighborFinset v).filter
    (fun x => ¬ (Y.card ≤ f ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card))
  have hX_lb : δ ≤ f ^ 2 * X.card := by
    have hsplit : BadPairs.card =
        (∑ x ∈ X, (Y.filter (IsEllBad G L ℓ x)).card) +
        (∑ x ∈ Xlo, (Y.filter (IsEllBad G L ℓ x)).card) := by
      rw [hBP_sum]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlo : f ^ 2 * ∑ x ∈ Xlo, (Y.filter (IsEllBad G L ℓ x)).card ≤ (K * δ) ^ ℓ := by
      calc
        f ^ 2 * ∑ x ∈ Xlo, (Y.filter (IsEllBad G L ℓ x)).card
            = ∑ x ∈ Xlo, f ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _x ∈ Xlo, Y.card := by
          refine Finset.sum_le_sum fun x hx => ?_
          simp only [Xlo, Finset.mem_filter] at hx
          omega
        _ = Xlo.card * Y.card := by simp
        _ ≤ (G.neighborFinset v).card * Y.card := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ ≤ (K * δ) * (K * δ) ^ (ℓ - 1) := Nat.mul_le_mul hdeg_v hY_le
        _ = (K * δ) ^ ℓ := by
          conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
    have hhi : ∑ x ∈ X, (Y.filter (IsEllBad G L ℓ x)).card ≤ X.card * (K * δ) ^ (ℓ - 1) := by
      calc
        ∑ x ∈ X, (Y.filter (IsEllBad G L ℓ x)).card ≤ ∑ _x ∈ X, Y.card :=
          Finset.sum_le_sum fun x _ => Finset.card_filter_le _ _
        _ = X.card * Y.card := by simp
        _ ≤ X.card * (K * δ) ^ (ℓ - 1) := Nat.mul_le_mul_left _ hY_le
    have hmul : (K * δ) ^ (ℓ - 1) * (K * δ) ≤ (K * δ) ^ (ℓ - 1) * (f ^ 2 * X.card) := by
      have hpow : (K * δ) ^ ℓ = (K * δ) ^ (ℓ - 1) * (K * δ) := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
      have h1 : f ^ 2 * BadPairs.card ≤
          f ^ 2 * (X.card * (K * δ) ^ (ℓ - 1)) + (K * δ) ^ ℓ := by
        rw [hsplit, mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hhi) hlo
      have h2 : (K * δ) ^ ℓ ≤ f ^ 2 * (X.card * (K * δ) ^ (ℓ - 1)) := by omega
      calc
        (K * δ) ^ (ℓ - 1) * (K * δ) = (K * δ) ^ ℓ := hpow.symm
        _ ≤ f ^ 2 * (X.card * (K * δ) ^ (ℓ - 1)) := h2
        _ = (K * δ) ^ (ℓ - 1) * (f ^ 2 * X.card) := by ring
    have hKδ_le : K * δ ≤ f ^ 2 * X.card :=
      Nat.le_of_mul_le_mul_left hmul (pow_pos hKδ_pos _)
    exact le_trans (Nat.le_mul_of_pos_left δ hK) hKδ_le
  refine ⟨X, Y, Finset.filter_subset _ _, hY_lb, hX_lb, fun x hx => (Finset.mem_filter.mp hx).2⟩

/-- Upper bound on the forbidden vertex sets used across Stages 1–3 of Lemma 5. -/
private def cjlZmax (k M : ℕ) : ℕ := 2 * M + 3 + M ^ 2 * k

/-- Uniform threshold `L₀(k, M, K)` for Lemma 5 and `card_notGood_kPaths_le`. -/
private def cjlL0 (k M K : ℕ) : ℕ :=
  4 * cjlZmax k M * k * K ^ k + 8 * k ^ 2 * K ^ k + 64 * (M + M ^ 2 * k) +
    cjlZmax k M + M + 3 * M ^ 2 * k + 1

/-- Uniform minimum-degree threshold `δ₀(k, M, L)` for Lemma 5 and `card_notGood_kPaths_le`. -/
private def cjlDelta0 (k M L : ℕ) : ℕ :=
  max 1 ((cjlF L k) ^ 2 * (2 * (8 * (cjlF L k) ^ 2) ^ M) *
    (2 * (16 * (cjlF L k) ^ 2) ^ M * (32 * (cjlF L k) ^ 2) ^ (M ^ 2)) *
    (2 * (8 * (cjlF L k) ^ 2) ^ (M ^ 2 * k)) *
    (2 * cjlZmax k M + M + M ^ 2 * k + 1))

open Classical in
/-- Stage 1 of Lemma 5: selects hub `w₁`, forbidden set `Z₁`, subset `X₁ ⊆ X`, and (when `q` is
even) `M` leaves `a_even` around `w₁`. -/
private lemma stage1_find_w1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L ℓ K δ M q : ℕ}
    (hL : 1 ≤ L) (hℓ : 2 ≤ ℓ) (hK : 1 ≤ K) (hδ : 1 ≤ δ) (hM : 1 ≤ M)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ) (v : V) (X Y : Finset V)
    (hX_ge : 2 ≤ X.card)
    (hY_lb : δ ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 2 * Y.card)
    (hbad : ∀ x ∈ X, Y.card ≤ (cjlF L (ℓ - 1)) ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card)
    (hZf : 4 * 1 * ℓ * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 12)
    (hKf4 : 4 * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 4)
    (hMt : 8 * M ≤ (cjlF L (ℓ - 1)) ^ 6) :
    ∃ (w₁ : V) (a_opt : Fin M → V) (Z₁ X₁ : Finset V),
      v ∈ Z₁ ∧ w₁ ∈ Z₁ ∧ Z₁.card ≤ M + 2 ∧
      X₁ ⊆ X ∧ X.card ≤ 2 * (8 * (cjlF L (ℓ - 1)) ^ 2) ^ M * X₁.card ∧
      (q % 2 = 0 →
        Function.Injective a_opt ∧
        (∀ i, a_opt i ∈ Z₁ ∧ a_opt i ≠ w₁ ∧ G.Adj w₁ (a_opt i)) ∧
        (∀ x ∈ X₁, ∀ i, IsEllBad G L ℓ x (a_opt i))) ∧
      (q % 2 = 1 → w₁ = v) := by
  by_cases hqpar : q % 2 = 0
  · have hZ0_X : 2 * ({v} : Finset V).card ≤ X.card := by simp only [Finset.card_singleton]; omega
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hZf' : 4 * ({v} : Finset V).card * ℓ * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 12 := by
      simpa only [Finset.card_singleton] using hZf
    obtain ⟨w₁, A, X₁, _, _, _, hw₁_notA, hA_card, hA_adj, hX₁_sub, hX₁_bad, hX_X₁⟩ :=
      find_star_in_Y G hL hℓ hK hδ hM hdeg {v} X Y hZ0_X hX_ne hY_lb hbad hZf' hKf4 hMt
    let eA := A.equivFinOfCardEq hA_card
    let a : Fin M → V := fun i => (eA.symm i).val
    have ha_inj : Function.Injective a := fun i₁ i₂ h => eA.symm.injective (Subtype.ext h)
    have ha_mem : ∀ i, a i ∈ A := fun i => (eA.symm i).property
    set Z₁ : Finset V := ({v, w₁} : Finset V) ∪ A
    refine ⟨w₁, a, Z₁, X₁, Finset.mem_union_left _ (by simp), Finset.mem_union_left _ (by simp), ?_,
      Finset.Subset.trans hX₁_sub Finset.sdiff_subset, hX_X₁, ?_, fun h => by omega⟩
    · calc
        Z₁.card ≤ ({v, w₁} : Finset V).card + A.card := Finset.card_union_le _ _
        _ ≤ 2 + M := Nat.add_le_add Finset.card_le_two (le_of_eq hA_card)
        _ = M + 2 := by ring
    · intro _
      refine ⟨ha_inj, fun i => ⟨Finset.mem_union_right _ (ha_mem i),
        fun h => hw₁_notA (h ▸ ha_mem i), hA_adj (a i) (ha_mem i)⟩,
        fun x hx i => hX₁_bad x hx (a i) (ha_mem i)⟩
  · have hpos : 0 < 2 * (8 * (cjlF L (ℓ - 1)) ^ 2) ^ M := by
      have hfpos : 0 < cjlF L (ℓ - 1) := cjlF_pos hL (ℓ - 1)
      positivity
    refine ⟨v, fun _ => v, {v}, X, Finset.mem_singleton_self v, Finset.mem_singleton_self v,
      by simp, Finset.Subset.refl _, Nat.le_mul_of_pos_left X.card hpos,
      fun h => by omega, fun _ => rfl⟩

open Classical in
/-- Stage 2 of Lemma 5: constructs hub `w₂ ∉ Z₁`, `M` leaves `b`, tail `r`-paths `T` (constant
when `r = 0`, depth-2 tree when `r ≥ 1`), expanded forbidden set `Z₂`, and subset `X₂ ⊆ X₁`. -/
private lemma stage2_find_w2_T {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L ℓ r K δ M k : ℕ}
    (hL : 1 ≤ L) (hℓ : 2 ≤ ℓ) (hrl : r < ℓ) (hℓk : ℓ ≤ k)
    (hK : 1 ≤ K) (hδ : 1 ≤ δ) (hM : 1 ≤ M)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ) (Z₁ X₁ Y : Finset V)
    (hZ₁_card : Z₁.card ≤ M + 2)
    (hX₁_ge : 2 * Z₁.card ≤ X₁.card) (hX₁_ne : X₁.Nonempty)
    (hY_lb : δ ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 2 * Y.card)
    (hbad : ∀ x ∈ X₁, Y.card ≤ (cjlF L (ℓ - 1)) ^ 2 * (Y.filter (IsEllBad G L ℓ x)).card)
    (hZf : 4 * Z₁.card * ℓ * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 12)
    (hKf4 : 4 * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 4)
    (hKf3 : 8 * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 3)
    (hMt : 8 * M ≤ (cjlF L (ℓ - 1)) ^ 6)
    (hrf : r ^ 2 * K ^ (r - 1) ≤ (cjlF L (ℓ - 1)) ^ 2)
    (hMf : 64 * (M + M ^ 2 * (r + 1)) ≤ (cjlF L (ℓ - 1)) ^ 5) :
    ∃ (w₂ : V) (b : Fin M → V) (T : Fin M → Fin M → Fin (r + 1) → V)
      (Z₂ X₂ : Finset V),
      w₂ ∉ Z₁ ∧ Z₁ ⊆ Z₂ ∧ w₂ ∈ Z₂ ∧ Z₂.card ≤ cjlZmax k M ∧
      Function.Injective b ∧
      (∀ j, b j ∉ Z₁ ∧ b j ∈ Z₂ ∧ b j ≠ w₂ ∧ G.Adj w₂ (b j)) ∧
      (∀ j i, IsSimplePath G r (T j i) ∧ T j i 0 = b j) ∧
      (∀ j i (s : Fin (r + 1)), T j i s ∈ Z₂ ∧ T j i s ∉ Z₁ ∧ T j i s ≠ w₂) ∧
      (∀ j i (s : Fin (r + 1)) j', 0 < s.val → T j i s ≠ b j') ∧
      (∀ j₁ j₂ i₁ i₂ (s₁ s₂ : Fin (r + 1)),
        0 < s₁.val → 0 < s₂.val → T j₁ i₁ s₁ = T j₂ i₂ s₂ → j₁ = j₂ ∧ i₁ = i₂ ∧ s₁ = s₂) ∧
      X₂ ⊆ X₁ ∧
      X₁.card ≤ 2 * (16 * (cjlF L (ℓ - 1)) ^ 2) ^ M *
        (32 * (cjlF L (ℓ - 1)) ^ 2) ^ (M ^ 2) * X₂.card ∧
      (∀ x ∈ X₂, ∀ j i, IsEllBad G L ℓ x (T j i (Fin.last r))) := by
  set f := cjlF L (ℓ - 1)
  have hf_pos : 0 < f := cjlF_pos hL (ℓ - 1)
  by_cases hr0 : r = 0
  · obtain ⟨w₂, B, X₂, hw₂_notZ₁, _, hB_disj, hw₂_notB, hB_card, hB_adj, hX₂_sub, hX₂_bad, hX₁_X₂⟩ :=
      find_star_in_Y G hL hℓ hK hδ hM hdeg Z₁ X₁ Y hX₁_ge hX₁_ne hY_lb hbad hZf hKf4 hMt
    let eB := B.equivFinOfCardEq hB_card
    let b : Fin M → V := fun j => (eB.symm j).val
    have hb_inj : Function.Injective b := fun j₁ j₂ h => eB.symm.injective (Subtype.ext h)
    have hb_mem : ∀ j, b j ∈ B := fun j => (eB.symm j).property
    let T : Fin M → Fin M → Fin (r + 1) → V := fun j _ _ => b j
    set Z₂ : Finset V := Z₁ ∪ {w₂} ∪ B
    refine ⟨w₂, b, T, Z₂, X₂, hw₂_notZ₁,
      Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self w₂)),
      ?_, hb_inj, ?_, ?_, ?_, ?_, ?_,
      Finset.Subset.trans hX₂_sub Finset.sdiff_subset, ?_, ?_⟩
    · dsimp only [cjlZmax]
      calc
        Z₂.card ≤ (Z₁ ∪ {w₂}).card + B.card := Finset.card_union_le _ _
        _ ≤ (Z₁.card + ({w₂} : Finset V).card) + B.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (M + 2 + 1) + M := by rw [Finset.card_singleton, hB_card]; omega
        _ ≤ 2 * M + 3 + M ^ 2 * k := by omega
    · intro j
      refine ⟨Finset.disjoint_left.mp hB_disj (hb_mem j),
        Finset.mem_union_right _ (hb_mem j),
        fun h => hw₂_notB (h ▸ hb_mem j), hB_adj (b j) (hb_mem j)⟩
    · intro j i
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro s₁ s₂ _; exact Fin.ext (by omega)
      · intro s; exact absurd s.isLt (by omega)
    · intro j i s
      exact ⟨Finset.mem_union_right _ (hb_mem j),
        Finset.disjoint_left.mp hB_disj (hb_mem j),
        fun h => hw₂_notB (h ▸ hb_mem j)⟩
    · intro _ _ s _ hs; exfalso; omega
    · intro _ _ _ _ s₁ _ hs₁; exfalso; omega
    · have h1 : 2 * (8 * f ^ 2) ^ M ≤ 2 * (16 * f ^ 2) ^ M := by gcongr; omega
      have h2 : 1 ≤ (32 * f ^ 2) ^ (M ^ 2) := Nat.one_le_pow _ _ (by positivity)
      calc
        X₁.card ≤ 2 * (8 * f ^ 2) ^ M * X₂.card := hX₁_X₂
        _ ≤ 2 * (16 * f ^ 2) ^ M * X₂.card := Nat.mul_le_mul_right _ h1
        _ = 2 * (16 * f ^ 2) ^ M * 1 * X₂.card := by ring
        _ ≤ 2 * (16 * f ^ 2) ^ M * (32 * f ^ 2) ^ (M ^ 2) * X₂.card := by gcongr
    · intro x hx j i
      exact hX₂_bad x hx (b j) (hb_mem j)
  · have hr1 : 1 ≤ r := by omega
    obtain ⟨w₂, b, T, X₂, hw₂_notZ₁, hb_inj, hb_prop, hT_prop, hT_avoid, hT_neb,
      hT_disj_j, hT_disj_i, hX₂_sub, hX₂_bad, hX₁_X₂⟩ :=
      find_depth2_tree G hL hℓ hr1 hrl hK hδ hM hdeg Z₁ X₁ Y hX₁_ge hX₁_ne hY_lb hbad
        hZf hKf3 hrf hMf
    set Tverts : Finset V := Finset.univ.biUnion fun j : Fin M =>
      Finset.univ.biUnion fun i : Fin M => Finset.univ.image (T j i)
    set Z₂ : Finset V := Z₁ ∪ {w₂} ∪ (Finset.univ.image b) ∪ Tverts
    have hTverts_le : Tverts.card ≤ M ^ 2 * (r + 1) := by
      calc
        Tverts.card ≤ ∑ j : Fin M, (Finset.univ.biUnion fun i : Fin M =>
            Finset.univ.image (T j i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin M, (M * (r + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc
            (Finset.univ.biUnion fun i : Fin M => Finset.univ.image (T j i)).card
                ≤ ∑ i : Fin M, (Finset.univ.image (T j i)).card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin M, (r + 1) := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc
                (Finset.univ.image (T j i)).card ≤ (Finset.univ : Finset (Fin (r + 1))).card :=
                  Finset.card_image_le
                _ = r + 1 := by simp
            _ = M * (r + 1) := by simp
        _ = M * (M * (r + 1)) := by simp
        _ = M ^ 2 * (r + 1) := by ring
    refine ⟨w₂, b, T, Z₂, X₂, hw₂_notZ₁,
      Finset.Subset.trans Finset.subset_union_left
        (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left),
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_singleton_self w₂))),
      ?_, hb_inj, ?_, fun j i => ⟨(hT_prop j i).1, (hT_prop j i).2.1⟩, ?_, hT_neb, ?_,
      Finset.Subset.trans hX₂_sub Finset.sdiff_subset, hX₁_X₂, hX₂_bad⟩
    · dsimp only [cjlZmax]
      have hbcard : (Finset.univ.image b).card ≤ M := by
        calc
          (Finset.univ.image b).card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
          _ = M := by simp
      have h1 : Z₂.card ≤ (Z₁ ∪ {w₂} ∪ Finset.univ.image b).card + Tverts.card :=
        Finset.card_union_le _ _
      have h2 : (Z₁ ∪ {w₂} ∪ Finset.univ.image b).card ≤
          (Z₁ ∪ {w₂}).card + (Finset.univ.image b).card := Finset.card_union_le _ _
      have h3 : (Z₁ ∪ {w₂}).card ≤ Z₁.card + ({w₂} : Finset V).card := Finset.card_union_le _ _
      have hr1k : r + 1 ≤ k := by omega
      have hM2 : M ^ 2 * (r + 1) ≤ M ^ 2 * k := Nat.mul_le_mul_left _ hr1k
      rw [Finset.card_singleton] at h3
      omega
    · intro j
      exact ⟨(hb_prop j).1,
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)),
        (hb_prop j).2.1, (hb_prop j).2.2⟩
    · intro j i s
      refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩⟩),
        (hT_avoid j i s).1, (hT_avoid j i s).2⟩
    · intro j₁ j₂ i₁ i₂ s₁ s₂ hs₁ hs₂ heq
      by_cases hj : j₁ = j₂
      · subst hj
        by_cases hi : i₁ = i₂
        · subst hi
          exact ⟨rfl, rfl, (hT_prop j₁ i₁).1.1 heq⟩
        · exfalso; exact hT_disj_i j₁ i₁ i₂ s₁ s₂ hi hs₁ hs₂ heq
      · exfalso; exact hT_disj_j j₁ j₂ i₁ i₂ s₁ s₂ hj heq

open Classical in
/-- Stage 4 of Lemma 5: given the outputs of Stages 1–3 (`w₁, w₂, a_even, b, T, Z₁, Z₂, U, X₃`),
builds the waypoint array `W`, connects all `M^2 * q` consecutive `ℓ`-bad pairs via
`greedy_connect_ellBad`, and invokes `build_psiKComplete_from_chain` to produce
`HasPsiKComplete G k M`. -/
private lemma assemble_waypoints_and_connect {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k q ℓ r M L : ℕ}
    (hkq : k = q * ℓ + r) (hq1 : 1 ≤ q) (hℓ2 : 2 ≤ ℓ) (hrl : r < ℓ) (hM : 1 ≤ M)
    (v w₁ w₂ : V) (a_even b : Fin M → V) (T : Fin M → Fin M → Fin (r + 1) → V)
    (Z₁ Z₂ X₁ X₂ X₃ U : Finset V)
    (hw₁_Z₁ : w₁ ∈ Z₁) (hw₂_notZ₁ : w₂ ∉ Z₁) (hZ₁_Z₂ : Z₁ ⊆ Z₂) (hw₂_Z₂ : w₂ ∈ Z₂)
    (hb_inj : Function.Injective b)
    (hb_prop : ∀ j, b j ∉ Z₁ ∧ b j ∈ Z₂ ∧ b j ≠ w₂ ∧ G.Adj w₂ (b j))
    (hT_path : ∀ j i, IsSimplePath G r (T j i) ∧ T j i 0 = b j)
    (hT_Z : ∀ j i (s : Fin (r + 1)), T j i s ∈ Z₂ ∧ T j i s ∉ Z₁ ∧ T j i s ≠ w₂)
    (hT_neb : ∀ j i (s : Fin (r + 1)) j', 0 < s.val → T j i s ≠ b j')
    (hT_inj : ∀ j₁ j₂ i₁ i₂ (s₁ s₂ : Fin (r + 1)),
      0 < s₁.val → 0 < s₂.val → T j₁ i₁ s₁ = T j₂ i₂ s₂ → j₁ = j₂ ∧ i₁ = i₂ ∧ s₁ = s₂)
    (hEven_a : q % 2 = 0 →
      Function.Injective a_even ∧
      (∀ i, a_even i ∈ Z₁ ∧ a_even i ≠ w₁ ∧ G.Adj w₁ (a_even i)) ∧
      (∀ x ∈ X₁, ∀ i, IsEllBad G L ℓ x (a_even i)))
    (hOdd_w₁ : q % 2 = 1 → w₁ = v)
    (hX₃_subN : X₃ ⊆ G.neighborFinset v)
    (hX₃_subX₁ : X₃ ⊆ X₁) (hX₃_subX₂ : X₃ ⊆ X₂)
    (hX₃_notZ₂ : ∀ x ∈ X₃, x ∉ Z₂)
    (hX₂_bad : ∀ x ∈ X₂, ∀ j i, IsEllBad G L ℓ x (T j i (Fin.last r)))
    (hU_disjZ₂ : Disjoint U Z₂) (hU_card : U.card = M ^ 2 * q)
    (hX₃_badU : ∀ x ∈ X₃, ∀ u ∈ U, IsEllBad G L ℓ x u)
    (hX₃_card : M + M ^ 2 * q ≤ X₃.card)
    (hForb_lt : Z₂.card + M ^ 2 * q + (M + M ^ 2 * q) + (M ^ 2 * q) * (ℓ - 1) <
      (cjlF L (ℓ - 1)) ^ 16) :
    HasPsiKComplete G k M := by
  let eU := U.equivFinOfCardEq hU_card
  let φU : Fin (M ^ 2 * q) → V := fun idx => (eU.symm idx).val
  have hφU_inj : Function.Injective φU := fun a₁ a₂ h => eU.symm.injective (Subtype.ext h)
  have hφU_mem : ∀ idx, φU idx ∈ U := fun idx => (eU.symm idx).property
  obtain ⟨X₃sub, hX₃sub_sub, hX₃sub_card⟩ := Finset.exists_subset_card_eq hX₃_card
  let eX := X₃sub.equivFinOfCardEq hX₃sub_card
  let φX : Fin (M + M ^ 2 * q) → V := fun idx => (eX.symm idx).val
  have hφX_inj : Function.Injective φX := fun a₁ a₂ h => eX.symm.injective (Subtype.ext h)
  have hφX_mem : ∀ idx, φX idx ∈ X₃ := fun idx => hX₃sub_sub (eX.symm idx).property
  have hXU_ne : ∀ idx₁ idx₂, φX idx₁ ≠ φU idx₂ := fun idx₁ idx₂ =>
    (hX₃_badU (φX idx₁) (hφX_mem idx₁) (φU idx₂) (hφU_mem idx₂)).1
  have hq_pos : 0 < q := by omega
  have hM_pos : 0 < M := by omega
  have hcode_lt : ∀ (i j : Fin M) (c : ℕ), c < q → (i.val * M + j.val) * q + c < M ^ 2 * q := by
    intro i j c hc
    have hij : i.val * M + j.val + 1 ≤ M ^ 2 := by
      have h1 : i.val * M + j.val < M * M := by nlinarith [i.isLt, j.isLt]
      rw [sq]; omega
    nlinarith
  have hcode_inj : ∀ (i₁ j₁ i₂ j₂ : Fin M) (c₁ c₂ : ℕ), c₁ < q → c₂ < q →
      (i₁.val * M + j₁.val) * q + c₁ = (i₂.val * M + j₂.val) * q + c₂ →
      i₁ = i₂ ∧ j₁ = j₂ ∧ c₁ = c₂ := by
    intro i₁ j₁ i₂ j₂ c₁ c₂ hc₁ hc₂ heq
    have hc_eq : c₁ = c₂ := by
      have h1 := congrArg (· % q) heq
      rw [mul_comm _ q, mul_comm _ q, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at h1
      exact h1
    have hij_eq : i₁.val * M + j₁.val = i₂.val * M + j₂.val := by
      have h1 : (i₁.val * M + j₁.val) * q = (i₂.val * M + j₂.val) * q := by omega
      exact Nat.eq_of_mul_eq_mul_right hq_pos h1
    have hj_eq : j₁.val = j₂.val := by
      have h1 := congrArg (· % M) hij_eq
      rw [mul_comm _ M, mul_comm _ M, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h1
      exact h1
    have hi_eq : i₁.val = i₂.val := by
      have h1 : i₁.val * M = i₂.val * M := by omega
      exact Nat.eq_of_mul_eq_mul_right hM_pos h1
    exact ⟨Fin.ext hi_eq, Fin.ext hj_eq, hc_eq⟩
  let a : Fin M → V := if q % 2 = 0 then a_even else fun i => φX ⟨i.val, by omega⟩
  let W : Fin M → Fin M → Fin (q + 1) → V := fun i j c =>
    if hc0 : c.val = 0 then a i
    else if hcq : c.val < q then
      if q % 2 = 0 then
        if c.val % 2 = 1 then φX ⟨M + ((i.val * M + j.val) * q + c.val), by
          have := hcode_lt i j c.val hcq; omega⟩
        else φU ⟨(i.val * M + j.val) * q + c.val, hcode_lt i j c.val hcq⟩
      else
        if c.val % 2 = 0 then φX ⟨M + ((i.val * M + j.val) * q + c.val), by
          have := hcode_lt i j c.val hcq; omega⟩
        else φU ⟨(i.val * M + j.val) * q + c.val, hcode_lt i j c.val hcq⟩
    else T j i (Fin.last r)
  have hw12 : w₁ ≠ w₂ := fun h => hw₂_notZ₁ (h ▸ hw₁_Z₁)
  have ha_inj : Function.Injective a := by
    by_cases hqp : q % 2 = 0
    · simp only [a, if_pos hqp]; exact (hEven_a hqp).1
    · simp only [a, if_neg hqp]
      intro i₁ i₂ heq
      exact Fin.ext (by simpa using congrArg Fin.val (hφX_inj heq))
  have ha_prop : ∀ i, a i ≠ w₁ ∧ a i ≠ w₂ ∧ G.Adj w₁ (a i) := by
    intro i
    by_cases hqp : q % 2 = 0
    · simp only [a, if_pos hqp]
      have hae := (hEven_a hqp).2.1 i
      exact ⟨hae.2.1, fun h => hw₂_notZ₁ (h ▸ hae.1), hae.2.2⟩
    · simp only [a, if_neg hqp]
      have hw1v : w₁ = v := hOdd_w₁ (by omega)
      have hmemX₃ : φX ⟨i.val, by omega⟩ ∈ X₃ := hφX_mem _
      have hadj : G.Adj v (φX ⟨i.val, by omega⟩) :=
        (SimpleGraph.mem_neighborFinset G v _).mp (hX₃_subN hmemX₃)
      refine ⟨?_, fun h => hX₃_notZ₂ _ hmemX₃ (h ▸ hw₂_Z₂), hw1v ▸ hadj⟩
      rw [hw1v]; exact hadj.ne.symm
  have hb_prop' : ∀ j, b j ≠ w₁ ∧ b j ≠ w₂ ∧ G.Adj w₂ (b j) := fun j =>
    ⟨fun h => (hb_prop j).1 (h ▸ hw₁_Z₁), (hb_prop j).2.2.1, (hb_prop j).2.2.2⟩
  have hab : ∀ i j, a i ≠ b j := by
    intro i j
    by_cases hqp : q % 2 = 0
    · simp only [a, if_pos hqp]
      exact fun h => (hb_prop j).1 (h ▸ ((hEven_a hqp).2.1 i).1)
    · simp only [a, if_neg hqp]
      exact fun h => hX₃_notZ₂ _ (hφX_mem _) (h ▸ (hb_prop j).2.1)
  have hT_avoid' : ∀ j i (s : Fin (r + 1)), 0 < s.val →
      T j i s ≠ w₁ ∧ T j i s ≠ w₂ ∧ (∀ i', T j i s ≠ a i') ∧ (∀ j', T j i s ≠ b j') := by
    intro j i s hs
    refine ⟨fun h => (hT_Z j i s).2.1 (h ▸ hw₁_Z₁), (hT_Z j i s).2.2, ?_, fun j' => hT_neb j i s j' hs⟩
    intro i'
    by_cases hqp : q % 2 = 0
    · simp only [a, if_pos hqp]
      exact fun h => (hT_Z j i s).2.1 (h ▸ ((hEven_a hqp).2.1 i').1)
    · simp only [a, if_neg hqp]
      exact fun h => hX₃_notZ₂ _ (hφX_mem _) (h ▸ (hT_Z j i s).1)
  have hW_zero : ∀ i j, W i j 0 = a i := fun i j => by simp only [W, Fin.val_zero, dif_pos rfl]
  have hW_last : ∀ i j, W i j (Fin.last q) = T j i (Fin.last r) := fun i j => by
    have h0 : (Fin.last q).val ≠ 0 := by simp only [Fin.val_last]; omega
    have hlt : ¬ (Fin.last q).val < q := by simp only [Fin.val_last]; omega
    simp only [W, dif_neg h0, dif_neg hlt]
  have hW_avoid : ∀ i j (c : Fin (q + 1)), 0 < c.val → c.val < q →
      W i j c ≠ w₁ ∧ W i j c ≠ w₂ ∧ (∀ i', W i j c ≠ a i') ∧ (∀ j', W i j c ≠ b j') ∧
      (∀ j' i' (s : Fin (r + 1)), 0 < s.val → W i j c ≠ T j' i' s) := by
    intro i j c hc0 hcq
    have h_of_X : ∀ (idx : Fin (M + M ^ 2 * q)), M ≤ idx.val →
        φX idx ≠ w₁ ∧ φX idx ≠ w₂ ∧ (∀ i', φX idx ≠ a i') ∧ (∀ j', φX idx ≠ b j') ∧
        (∀ j' i' (s : Fin (r + 1)), 0 < s.val → φX idx ≠ T j' i' s) := by
      intro idx hidxM
      have hnotZ₂ := hX₃_notZ₂ (φX idx) (hφX_mem idx)
      refine ⟨fun h => hnotZ₂ (h ▸ hZ₁_Z₂ hw₁_Z₁), fun h => hnotZ₂ (h ▸ hw₂_Z₂), ?_,
        fun j' h => hnotZ₂ (h ▸ (hb_prop j').2.1),
        fun j' i' s _ h => hnotZ₂ (h ▸ (hT_Z j' i' s).1)⟩
      intro i'
      by_cases hqp : q % 2 = 0
      · simp only [a, if_pos hqp]
        exact fun h => hnotZ₂ (h ▸ hZ₁_Z₂ ((hEven_a hqp).2.1 i').1)
      · simp only [a, if_neg hqp]
        intro h
        have hv := congrArg Fin.val (hφX_inj h)
        dsimp only at hv
        have := i'.isLt
        omega
    have h_of_U : ∀ (idx : Fin (M ^ 2 * q)),
        φU idx ≠ w₁ ∧ φU idx ≠ w₂ ∧ (∀ i', φU idx ≠ a i') ∧ (∀ j', φU idx ≠ b j') ∧
        (∀ j' i' (s : Fin (r + 1)), 0 < s.val → φU idx ≠ T j' i' s) := by
      intro idx
      have hnotZ₂ : φU idx ∉ Z₂ := Finset.disjoint_left.mp hU_disjZ₂ (hφU_mem idx)
      refine ⟨fun h => hnotZ₂ (h ▸ hZ₁_Z₂ hw₁_Z₁), fun h => hnotZ₂ (h ▸ hw₂_Z₂), ?_,
        fun j' h => hnotZ₂ (h ▸ (hb_prop j').2.1),
        fun j' i' s _ h => hnotZ₂ (h ▸ (hT_Z j' i' s).1)⟩
      intro i'
      by_cases hqp : q % 2 = 0
      · simp only [a, if_pos hqp]
        exact fun h => hnotZ₂ (h ▸ hZ₁_Z₂ ((hEven_a hqp).2.1 i').1)
      · simp only [a, if_neg hqp]
        exact (hXU_ne _ _).symm
    simp only [W, dif_neg (by omega : c.val ≠ 0), dif_pos hcq]
    split_ifs
    · exact h_of_X _ (by dsimp only; omega)
    · exact h_of_U _
    · exact h_of_X _ (by dsimp only; omega)
    · exact h_of_U _
  have hW_inj : ∀ i₁ j₁ i₂ j₂ (c₁ c₂ : Fin (q + 1)),
      0 < c₁.val → c₁.val < q → 0 < c₂.val → c₂.val < q →
      W i₁ j₁ c₁ = W i₂ j₂ c₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ c₁ = c₂ := by
    intro i₁ j₁ i₂ j₂ c₁ c₂ hc₁0 hc₁q hc₂0 hc₂q heq
    simp only [W, dif_neg (by omega : c₁.val ≠ 0), dif_pos hc₁q,
      dif_neg (by omega : c₂.val ≠ 0), dif_pos hc₂q] at heq
    split_ifs at heq
    · have hv := congrArg Fin.val (hφX_inj heq)
      dsimp only at hv
      obtain ⟨hi, hj, hc⟩ := hcode_inj i₁ j₁ i₂ j₂ c₁.val c₂.val hc₁q hc₂q (by omega)
      exact ⟨hi, hj, Fin.ext hc⟩
    · exfalso; exact hXU_ne _ _ heq
    · exfalso; exact hXU_ne _ _ heq.symm
    · have hv := congrArg Fin.val (hφU_inj heq)
      dsimp only at hv
      obtain ⟨hi, hj, hc⟩ := hcode_inj i₁ j₁ i₂ j₂ c₁.val c₂.val hc₁q hc₂q hv
      exact ⟨hi, hj, Fin.ext hc⟩
    · have hv := congrArg Fin.val (hφX_inj heq)
      dsimp only at hv
      obtain ⟨hi, hj, hc⟩ := hcode_inj i₁ j₁ i₂ j₂ c₁.val c₂.val hc₁q hc₂q (by omega)
      exact ⟨hi, hj, Fin.ext hc⟩
    · exfalso; exact hXU_ne _ _ heq
    · exfalso; exact hXU_ne _ _ heq.symm
    · have hv := congrArg Fin.val (hφU_inj heq)
      dsimp only at hv
      obtain ⟨hi, hj, hc⟩ := hcode_inj i₁ j₁ i₂ j₂ c₁.val c₂.val hc₁q hc₂q hv
      exact ⟨hi, hj, Fin.ext hc⟩
  have hW_bad : ∀ i j (c : Fin q), IsEllBad G L ℓ (W i j c.castSucc) (W i j c.succ) := by
    intro i j c
    by_cases hqp : q % 2 = 0
    · have hq2 : 2 ≤ q := by omega
      by_cases hc0 : c.val = 0
      · have hcast0 : c.castSucc = 0 := Fin.ext hc0
        have hsucc1 : c.succ.val = 1 := by simp only [Fin.val_succ]; omega
        rw [hcast0, hW_zero i j]
        simp only [W, dif_neg (by omega : c.succ.val ≠ 0), dif_pos (by omega : c.succ.val < q),
          if_pos (by omega : c.succ.val % 2 = 1), a, if_pos hqp]
        exact isEllBad_symm ((hEven_a hqp).2.2 _ (hX₃_subX₁ (hφX_mem _)) i)
      · by_cases hcp : c.val % 2 = 1
        · simp only [W, Fin.val_castSucc, dif_neg hc0, dif_pos c.isLt, if_pos hqp, if_pos hcp]
          by_cases hnext : c.val + 1 < q
          · have hns : c.succ.val < q := by simp only [Fin.val_succ]; omega
            simp only [dif_neg (by simp only [Fin.val_succ]; omega : c.succ.val ≠ 0),
              dif_pos hns, if_neg (by simp only [Fin.val_succ]; omega : c.succ.val % 2 ≠ 1)]
            exact hX₃_badU _ (hφX_mem _) _ (hφU_mem _)
          · have hlast : c.succ = Fin.last q := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
            rw [hlast]
            simp only [Fin.val_last, dif_neg (by omega : q ≠ 0), dif_neg (by omega : ¬ q < q)]
            exact hX₂_bad _ (hX₃_subX₂ (hφX_mem _)) j i
        · have hnext : c.succ.val < q := by simp only [Fin.val_succ]; omega
          simp only [W, Fin.val_castSucc, dif_neg hc0, dif_pos c.isLt, if_pos hqp, if_neg hcp,
            dif_neg (by simp only [Fin.val_succ]; omega : c.succ.val ≠ 0),
            dif_pos hnext, if_pos (by simp only [Fin.val_succ]; omega : c.succ.val % 2 = 1)]
          exact isEllBad_symm (hX₃_badU _ (hφX_mem _) _ (hφU_mem _))
    · have hqodd : q % 2 = 1 := by omega
      by_cases hcp : c.val % 2 = 0
      · have hcastX : W i j c.castSucc ∈ X₃ := by
          by_cases hc0 : c.val = 0
          · have hcast0 : c.castSucc = 0 := Fin.ext hc0
            rw [hcast0, hW_zero i j]
            simp only [a, if_neg hqp]
            exact hφX_mem _
          · simp only [W, Fin.val_castSucc, dif_neg hc0, dif_pos c.isLt, if_neg hqp, if_pos hcp]
            exact hφX_mem _
        by_cases hnext : c.val + 1 < q
        · have hns : c.succ.val < q := by simp only [Fin.val_succ]; omega
          have hsuccU : W i j c.succ ∈ U := by
            simp only [W, dif_neg (by simp only [Fin.val_succ]; omega : c.succ.val ≠ 0),
              dif_pos hns, if_neg hqp, if_neg (by simp only [Fin.val_succ]; omega : c.succ.val % 2 ≠ 0)]
            exact hφU_mem _
          exact hX₃_badU _ hcastX _ hsuccU
        · have hlast : c.succ = Fin.last q := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
          rw [hlast, hW_last i j]
          exact hX₂_bad _ (hX₃_subX₂ hcastX) j i
      · have hc0 : c.val ≠ 0 := by omega
        have hnext : c.succ.val < q := by simp only [Fin.val_succ]; omega
        simp only [W, Fin.val_castSucc, dif_neg hc0, dif_pos c.isLt, if_neg hqp, if_neg hcp,
          dif_neg (by simp only [Fin.val_succ]; omega : c.succ.val ≠ 0),
          dif_pos hnext, if_pos (by simp only [Fin.val_succ]; omega : c.succ.val % 2 = 0)]
        exact isEllBad_symm (hX₃_badU _ (hφX_mem _) _ (hφU_mem _))
  set Forb : Finset V := Z₂ ∪ U ∪ Finset.univ.image φX
  have hForb_bound : Forb.card + (M ^ 2 * q) * (ℓ - 1) < (cjlF L (ℓ - 1)) ^ 16 := by
    have h1 : Forb.card ≤ (Z₂ ∪ U).card + (Finset.univ.image φX).card := Finset.card_union_le _ _
    have h2 : (Z₂ ∪ U).card ≤ Z₂.card + U.card := Finset.card_union_le _ _
    have h3 : (Finset.univ.image φX).card ≤ M + M ^ 2 * q := by
      calc
        (Finset.univ.image φX).card ≤ (Finset.univ : Finset (Fin (M + M ^ 2 * q))).card :=
          Finset.card_image_le
        _ = M + M ^ 2 * q := by simp
    omega
  let decI : Fin (M ^ 2 * q) → Fin M := fun t =>
    ⟨(t.val / q) / M, by
      have h1 : t.val / q < M ^ 2 := (Nat.div_lt_iff_lt_mul hq_pos).mpr t.isLt
      have h2 : t.val / q < M * M := by rwa [← sq]
      exact (Nat.div_lt_iff_lt_mul hM_pos).mpr h2⟩
  let decJ : Fin (M ^ 2 * q) → Fin M := fun t => ⟨(t.val / q) % M, Nat.mod_lt _ hM_pos⟩
  let decC : Fin (M ^ 2 * q) → Fin q := fun t => ⟨t.val % q, Nat.mod_lt _ hq_pos⟩
  let enc : Fin M → Fin M → Fin q → Fin (M ^ 2 * q) := fun i j c =>
    ⟨(i.val * M + j.val) * q + c.val, hcode_lt i j c.val c.isLt⟩
  have henc_dec : ∀ i j c,
      decI (enc i j c) = i ∧ decJ (enc i j c) = j ∧ decC (enc i j c) = c := by
    intro i j c
    have hdivq : ((i.val * M + j.val) * q + c.val) / q = i.val * M + j.val := by
      rw [mul_comm _ q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt c.isLt, add_zero]
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
    · dsimp only [decI, enc]
      rw [hdivq, mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt j.isLt, add_zero]
    · dsimp only [decJ, enc]
      rw [hdivq, mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    · dsimp only [decC, enc]
      rw [mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  obtain ⟨Qflat, hQflat_path, hQflat_forb, hQflat_disj⟩ :=
    greedy_connect_ellBad G hℓ2 Forb (M ^ 2 * q)
      (fun t => W (decI t) (decJ t) (decC t).castSucc)
      (fun t => W (decI t) (decJ t) (decC t).succ)
      (fun t => hW_bad (decI t) (decJ t) (decC t))
      hForb_bound
  let Q : Fin M → Fin M → Fin q → Fin (ℓ + 1) → V := fun i j c => Qflat (enc i j c)
  have hQ_path : ∀ i j (c : Fin q),
      IsSimplePath G ℓ (Q i j c) ∧ Q i j c 0 = W i j c.castSucc ∧ Q i j c (Fin.last ℓ) = W i j c.succ := by
    intro i j c
    have hp := hQflat_path (enc i j c)
    obtain ⟨hI, hJ, hC⟩ := henc_dec i j c
    simpa only [Q, hI, hJ, hC] using hp
  have hQ_avoid : ∀ i j (c : Fin q) (s : Fin (ℓ + 1)), 0 < s.val → s.val < ℓ →
      Q i j c s ≠ w₁ ∧ Q i j c s ≠ w₂ ∧ (∀ i', Q i j c s ≠ a i') ∧ (∀ j', Q i j c s ≠ b j') ∧
      (∀ j' i' (s' : Fin (r + 1)), 0 < s'.val → Q i j c s ≠ T j' i' s') ∧
      (∀ i' j' (c' : Fin (q + 1)), 0 < c'.val → c'.val < q → Q i j c s ≠ W i' j' c') := by
    intro i j c s hs0 hsl
    have hnotF : Q i j c s ∉ Forb := hQflat_forb (enc i j c) s hs0 hsl
    have hnotZ₂ : Q i j c s ∉ Z₂ := fun h => hnotF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnotU : Q i j c s ∉ U := fun h => hnotF (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnotφX : ∀ idx, Q i j c s ≠ φX idx := fun idx h =>
      hnotF (Finset.mem_union_right _ (h ▸ Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩))
    refine ⟨fun h => hnotZ₂ (h ▸ hZ₁_Z₂ hw₁_Z₁), fun h => hnotZ₂ (h ▸ hw₂_Z₂), ?_,
      fun j' h => hnotZ₂ (h ▸ (hb_prop j').2.1),
      fun j' i' s' _ h => hnotZ₂ (h ▸ (hT_Z j' i' s').1), ?_⟩
    · intro i'
      by_cases hqp : q % 2 = 0
      · simp only [a, if_pos hqp]
        exact fun h => hnotZ₂ (h ▸ hZ₁_Z₂ ((hEven_a hqp).2.1 i').1)
      · simp only [a, if_neg hqp]
        exact hnotφX _
    · intro i' j' c' hc'0 hc'q
      simp only [W, dif_neg (by omega : c'.val ≠ 0), dif_pos hc'q]
      split_ifs
      · exact hnotφX _
      · exact fun h => hnotU (h ▸ hφU_mem _)
      · exact hnotφX _
      · exact fun h => hnotU (h ▸ hφU_mem _)
  have hQ_inj : ∀ i₁ j₁ i₂ j₂ (c₁ c₂ : Fin q) (s₁ s₂ : Fin (ℓ + 1)),
      0 < s₁.val → s₁.val < ℓ → 0 < s₂.val → s₂.val < ℓ →
      Q i₁ j₁ c₁ s₁ = Q i₂ j₂ c₂ s₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ c₁ = c₂ ∧ s₁ = s₂ := by
    intro i₁ j₁ i₂ j₂ c₁ c₂ s₁ s₂ hs₁0 hs₁l hs₂0 hs₂l heq
    by_cases he : enc i₁ j₁ c₁ = enc i₂ j₂ c₂
    · have hv := congrArg Fin.val he
      dsimp only [enc] at hv
      obtain ⟨hi, hj, hc⟩ := hcode_inj i₁ j₁ i₂ j₂ c₁.val c₂.val c₁.isLt c₂.isLt hv
      have hc' : c₁ = c₂ := Fin.ext hc
      subst hi; subst hj; subst hc'
      exact ⟨rfl, rfl, rfl, (hQ_path i₁ j₁ c₁).1.1 heq⟩
    · exfalso
      exact hQflat_disj (enc i₁ j₁ c₁) (enc i₂ j₂ c₂) s₁ s₂ he hs₁0 hs₁l hs₂0 hs₂l heq
  exact build_psiKComplete_from_chain G hkq hq1 hℓ2 hrl w₁ w₂ a b T W Q
    hw12 ha_inj hb_inj ha_prop hb_prop' hab hT_path hT_avoid' hT_inj
    hW_zero hW_last hW_avoid hW_inj hQ_path hQ_avoid hQ_inj

open Classical in
/-- Lemma 5 (CJL21 Lemma 667): in a `Ψ^{(k)}(K_{M, M})`-free graph with maximum degree `≤ K * δ`,
for `L ≥ cjlL0 k M K` and `δ ≥ cjlDelta0 k M L`, every vertex `v` is the second vertex of at most
`2 * (K * δ) ^ ℓ / cjlF L (ℓ - 1)` `L`-admissible non-`L`-good `ℓ`-paths (`2 ≤ ℓ ≤ k`). -/
private lemma card_admissible_notGood_centered_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k M K L ℓ δ : ℕ}
    (hk : 2 ≤ k) (hM : 1 ≤ M) (hK : 1 ≤ K) (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hL : cjlL0 k M K ≤ L) (hδ : cjlDelta0 k M L ≤ δ)
    (hfree : ¬ HasPsiKComplete G k M)
    (hdeg : ∀ v : V, G.degree v ≤ K * δ) (v : V) :
    cjlF L (ℓ - 1) * (Finset.univ.filter (fun P : Fin (ℓ + 1) → V =>
      IsAdmissiblePath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P ∧ P 1 = v)).card ≤
      2 * (K * δ) ^ ℓ := by
  by_contra hgt
  push Not at hgt
  apply hfree
  have hL_unfold : 4 * cjlZmax k M * k * K ^ k + 8 * k ^ 2 * K ^ k + 64 * (M + M ^ 2 * k) +
      cjlZmax k M + M + 3 * M ^ 2 * k + 1 ≤ L := hL
  have hL1 : 1 ≤ L := by omega
  have hδ1 : 1 ≤ δ := le_trans (le_max_left _ _) hδ
  have hf_ge_L : L ≤ cjlF L (ℓ - 1) := cjlF_ge_L hL1 (by omega)
  have hf_pos : 0 < cjlF L (ℓ - 1) := by omega
  have hf_le_F : cjlF L (ℓ - 1) ≤ cjlF L k := cjlF_mono hL1 (by omega) (by omega)
  have hF_pos : 0 < cjlF L k := lt_of_lt_of_le hf_pos hf_le_F
  have hf_pow : ∀ p : ℕ, 1 ≤ p → cjlF L (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ p := fun p hp => by
    calc
      cjlF L (ℓ - 1) = (cjlF L (ℓ - 1)) ^ 1 := (pow_one _).symm
      _ ≤ (cjlF L (ℓ - 1)) ^ p := Nat.pow_le_pow_right hf_pos hp
  -- Extract X ⊆ N(v) and Y
  obtain ⟨X, Y, hX_sub, hY_lb, hX_lb, hbad_X⟩ :=
    admissible_notGood_dense_XY G hL1 hℓ2 hK hδ1 hdeg v hgt
  let C₁ := 2 * (8 * (cjlF L k) ^ 2) ^ M
  let C₂ := 2 * (16 * (cjlF L k) ^ 2) ^ M * (32 * (cjlF L k) ^ 2) ^ (M ^ 2)
  let C₃ := 2 * (8 * (cjlF L k) ^ 2) ^ (M ^ 2 * k)
  let Nneed := 2 * cjlZmax k M + M + M ^ 2 * k + 1
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  have hC₃_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  have hδ_big : (cjlF L k) ^ 2 * C₁ * C₂ * C₃ * Nneed ≤ δ := le_trans (le_max_right _ _) hδ
  -- Parameter bounds for Stages 1–4
  have hZf_of_le : ∀ n : ℕ, n ≤ cjlZmax k M → 4 * n * ℓ * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 12 := by
    intro n hn
    have hKpow : K ^ (ℓ - 1) ≤ K ^ k := Nat.pow_le_pow_right hK (by omega)
    have h1 : 4 * n * ℓ * K ^ (ℓ - 1) ≤ 4 * cjlZmax k M * k * K ^ k := by gcongr
    exact le_trans h1 (le_trans (by omega : 4 * cjlZmax k M * k * K ^ k ≤ L)
      (le_trans hf_ge_L (hf_pow 12 (by omega))))
  have hKf3 : 8 * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 3 := by
    have hKpow : K ^ (ℓ - 1) ≤ K ^ k := Nat.pow_le_pow_right hK (by omega)
    have hk1 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
    have h1 : 8 * K ^ (ℓ - 1) ≤ 8 * k ^ 2 * K ^ k := by
      calc
        8 * K ^ (ℓ - 1) = 8 * 1 * K ^ (ℓ - 1) := by ring
        _ ≤ 8 * k ^ 2 * K ^ k := by gcongr
    exact le_trans h1 (le_trans (by omega : 8 * k ^ 2 * K ^ k ≤ L)
      (le_trans hf_ge_L (hf_pow 3 (by omega))))
  have hKf4 : 4 * K ^ (ℓ - 1) ≤ (cjlF L (ℓ - 1)) ^ 4 := by
    calc
      4 * K ^ (ℓ - 1) ≤ 8 * K ^ (ℓ - 1) := by omega
      _ ≤ (cjlF L (ℓ - 1)) ^ 3 := hKf3
      _ ≤ (cjlF L (ℓ - 1)) ^ 4 := Nat.pow_le_pow_right hf_pos (by omega)
  have hMt : 8 * M ≤ (cjlF L (ℓ - 1)) ^ 6 := by
    have h1 : 8 * M ≤ 64 * (M + M ^ 2 * k) := by omega
    exact le_trans h1 (le_trans (by omega : 64 * (M + M ^ 2 * k) ≤ L)
      (le_trans hf_ge_L (hf_pow 6 (by omega))))
  set q := k / ℓ
  set r := k % ℓ
  have hkq : k = q * ℓ + r := by rw [mul_comm]; exact (Nat.div_add_mod k ℓ).symm
  have hq1 : 1 ≤ q := Nat.div_pos hℓk (by omega)
  have hqk : q ≤ k := Nat.div_le_self k ℓ
  have hrl : r < ℓ := Nat.mod_lt k (by omega)
  have hrf : r ^ 2 * K ^ (r - 1) ≤ (cjlF L (ℓ - 1)) ^ 2 := by
    have hrk : r ≤ k := by omega
    have hKpow : K ^ (r - 1) ≤ K ^ k := Nat.pow_le_pow_right hK (by omega)
    have h1 : r ^ 2 * K ^ (r - 1) ≤ 8 * k ^ 2 * K ^ k := by
      calc
        r ^ 2 * K ^ (r - 1) = 1 * r ^ 2 * K ^ (r - 1) := by ring
        _ ≤ 8 * k ^ 2 * K ^ k := by gcongr; omega
    exact le_trans h1 (le_trans (by omega : 8 * k ^ 2 * K ^ k ≤ L)
      (le_trans hf_ge_L (hf_pow 2 (by omega))))
  have hMf : 64 * (M + M ^ 2 * (r + 1)) ≤ (cjlF L (ℓ - 1)) ^ 5 := by
    have hr1k : r + 1 ≤ k := by omega
    have h1 : 64 * (M + M ^ 2 * (r + 1)) ≤ 64 * (M + M ^ 2 * k) := by gcongr
    exact le_trans h1 (le_trans (by omega : 64 * (M + M ^ 2 * k) ≤ L)
      (le_trans hf_ge_L (hf_pow 5 (by omega))))
  have htU_f : 8 * (M ^ 2 * q) ≤ (cjlF L (ℓ - 1)) ^ 6 := by
    have h1 : 8 * (M ^ 2 * q) ≤ 64 * (M + M ^ 2 * k) := by
      have : M ^ 2 * q ≤ M ^ 2 * k := Nat.mul_le_mul_left _ hqk
      omega
    exact le_trans h1 (le_trans (by omega : 64 * (M + M ^ 2 * k) ≤ L)
      (le_trans hf_ge_L (hf_pow 6 (by omega))))
  -- Stage 1
  have hX_ge : Nneed ≤ X.card := by
    have hC123 : 1 ≤ C₁ * C₂ * C₃ := Nat.mul_pos (Nat.mul_pos hC₁_pos hC₂_pos) hC₃_pos
    have h1 : (cjlF L k) ^ 2 * Nneed ≤ (cjlF L k) ^ 2 * X.card := by
      calc
        (cjlF L k) ^ 2 * Nneed ≤ (cjlF L k) ^ 2 * Nneed * (C₁ * C₂ * C₃) :=
          Nat.le_mul_of_pos_right _ hC123
        _ = (cjlF L k) ^ 2 * C₁ * C₂ * C₃ * Nneed := by ring
        _ ≤ δ := hδ_big
        _ ≤ (cjlF L (ℓ - 1)) ^ 2 * X.card := hX_lb
        _ ≤ (cjlF L k) ^ 2 * X.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf_le_F 2)
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos hF_pos 2)
  have h1_le_Zmax : 1 ≤ cjlZmax k M := by dsimp only [cjlZmax]; omega
  obtain ⟨w₁, a_even, Z₁, X₁, _, hw₁_Z₁, hZ₁_card, hX₁_subX, hX_X₁_raw, hEven_a, hOdd_w₁⟩ :=
    stage1_find_w1 (q := q) G hL1 hℓ2 hK hδ1 hM hdeg v X Y (by dsimp only [Nneed] at hX_ge; omega)
      hY_lb hbad_X (hZf_of_le 1 h1_le_Zmax) hKf4 hMt
  have hX_X₁ : X.card ≤ C₁ * X₁.card := by
    calc
      X.card ≤ 2 * (8 * (cjlF L (ℓ - 1)) ^ 2) ^ M * X₁.card := hX_X₁_raw
      _ ≤ C₁ * X₁.card := by dsimp only [C₁]; gcongr
  have hX₁_ge : Nneed ≤ X₁.card := by
    have hC23 : 1 ≤ C₂ * C₃ := Nat.mul_pos hC₂_pos hC₃_pos
    have h1 : (cjlF L k) ^ 2 * C₁ * Nneed ≤ (cjlF L k) ^ 2 * C₁ * X₁.card := by
      calc
        (cjlF L k) ^ 2 * C₁ * Nneed ≤ (cjlF L k) ^ 2 * C₁ * Nneed * (C₂ * C₃) :=
          Nat.le_mul_of_pos_right _ hC23
        _ = (cjlF L k) ^ 2 * C₁ * C₂ * C₃ * Nneed := by ring
        _ ≤ δ := hδ_big
        _ ≤ (cjlF L (ℓ - 1)) ^ 2 * X.card := hX_lb
        _ ≤ (cjlF L k) ^ 2 * (C₁ * X₁.card) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hf_le_F 2) hX_X₁
        _ = (cjlF L k) ^ 2 * C₁ * X₁.card := by ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (pow_pos hF_pos 2) hC₁_pos)
  -- Stage 2
  have hZ₁_le : Z₁.card ≤ cjlZmax k M := by dsimp only [cjlZmax]; omega
  obtain ⟨w₂, b, T, Z₂, X₂, hw₂_notZ₁, hZ₁_Z₂, hw₂_Z₂, hZ₂_card, hb_inj, hb_prop,
    hT_path, hT_Z, hT_neb, hT_inj, hX₂_subX₁, hX₁_X₂_raw, hX₂_bad⟩ :=
    stage2_find_w2_T G hL1 hℓ2 hrl hℓk hK hδ1 hM hdeg Z₁ X₁ Y hZ₁_card
      (by dsimp only [Nneed] at hX₁_ge; omega)
      (Finset.card_pos.mp (by dsimp only [Nneed] at hX₁_ge; omega))
      hY_lb (fun x hx => hbad_X x (hX₁_subX hx))
      (hZf_of_le Z₁.card hZ₁_le) hKf4 hKf3 hMt hrf hMf
  have hX₁_X₂ : X₁.card ≤ C₂ * X₂.card := by
    calc
      X₁.card ≤ 2 * (16 * (cjlF L (ℓ - 1)) ^ 2) ^ M *
          (32 * (cjlF L (ℓ - 1)) ^ 2) ^ (M ^ 2) * X₂.card := hX₁_X₂_raw
      _ ≤ C₂ * X₂.card := by dsimp only [C₂]; gcongr
  have hX₂_ge : Nneed ≤ X₂.card := by
    have h1 : (cjlF L k) ^ 2 * C₁ * C₂ * Nneed ≤ (cjlF L k) ^ 2 * C₁ * C₂ * X₂.card := by
      calc
        (cjlF L k) ^ 2 * C₁ * C₂ * Nneed ≤ (cjlF L k) ^ 2 * C₁ * C₂ * Nneed * C₃ :=
          Nat.le_mul_of_pos_right _ hC₃_pos
        _ = (cjlF L k) ^ 2 * C₁ * C₂ * C₃ * Nneed := by ring
        _ ≤ δ := hδ_big
        _ ≤ (cjlF L (ℓ - 1)) ^ 2 * X.card := hX_lb
        _ ≤ (cjlF L k) ^ 2 * (C₁ * (C₂ * X₂.card)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hf_le_F 2)
            (le_trans hX_X₁ (Nat.mul_le_mul_left C₁ hX₁_X₂))
        _ = (cjlF L k) ^ 2 * C₁ * C₂ * X₂.card := by ring
    exact Nat.le_of_mul_le_mul_left h1
      (Nat.mul_pos (Nat.mul_pos (pow_pos hF_pos 2) hC₁_pos) hC₂_pos)
  -- Stage 3
  have htU_pos : 1 ≤ M ^ 2 * q := Nat.mul_pos (pow_pos hM 2) hq1
  obtain ⟨_, U, X₃, _, _, hU_disjZ₂, _, hU_card, _, hX₃_sub, hX₃_badU, hX₂_X₃_raw⟩ :=
    find_star_in_Y G hL1 hℓ2 hK hδ1 htU_pos hdeg Z₂ X₂ Y
      (by dsimp only [Nneed] at hX₂_ge; omega)
      (Finset.card_pos.mp (by dsimp only [Nneed] at hX₂_ge; omega))
      hY_lb (fun x hx => hbad_X x (hX₁_subX (hX₂_subX₁ hx)))
      (hZf_of_le Z₂.card hZ₂_card) hKf4 htU_f
  have hX₂_X₃ : X₂.card ≤ C₃ * X₃.card := by
    have h8pos : 0 < 8 * (cjlF L k) ^ 2 := by positivity
    have hC3_le : 2 * (8 * (cjlF L (ℓ - 1)) ^ 2) ^ (M ^ 2 * q) ≤ C₃ := by
      dsimp only [C₃]
      calc
        2 * (8 * (cjlF L (ℓ - 1)) ^ 2) ^ (M ^ 2 * q)
            ≤ 2 * (8 * (cjlF L k) ^ 2) ^ (M ^ 2 * q) := by gcongr
        _ ≤ 2 * (8 * (cjlF L k) ^ 2) ^ (M ^ 2 * k) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right h8pos (Nat.mul_le_mul_left _ hqk))
    exact le_trans hX₂_X₃_raw (Nat.mul_le_mul_right _ hC3_le)
  have hX₃_ge : Nneed ≤ X₃.card := by
    have h1 : (cjlF L k) ^ 2 * C₁ * C₂ * C₃ * Nneed ≤ (cjlF L k) ^ 2 * C₁ * C₂ * C₃ * X₃.card := by
      calc
        (cjlF L k) ^ 2 * C₁ * C₂ * C₃ * Nneed ≤ δ := hδ_big
        _ ≤ (cjlF L (ℓ - 1)) ^ 2 * X.card := hX_lb
        _ ≤ (cjlF L k) ^ 2 * (C₁ * (C₂ * (C₃ * X₃.card))) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hf_le_F 2)
            (le_trans hX_X₁ (Nat.mul_le_mul_left C₁
              (le_trans hX₁_X₂ (Nat.mul_le_mul_left C₂ hX₂_X₃))))
        _ = (cjlF L k) ^ 2 * C₁ * C₂ * C₃ * X₃.card := by ring
    exact Nat.le_of_mul_le_mul_left h1
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hF_pos 2) hC₁_pos) hC₂_pos) hC₃_pos)
  have hX₃_subX₂ : X₃ ⊆ X₂ := Finset.Subset.trans hX₃_sub Finset.sdiff_subset
  have hX₃_subX₁ : X₃ ⊆ X₁ := Finset.Subset.trans hX₃_subX₂ hX₂_subX₁
  have hX₃_subN : X₃ ⊆ G.neighborFinset v :=
    Finset.Subset.trans (Finset.Subset.trans hX₃_subX₁ hX₁_subX) hX_sub
  have hX₃_card : M + M ^ 2 * q ≤ X₃.card := by
    have : M ^ 2 * q ≤ M ^ 2 * k := Nat.mul_le_mul_left _ hqk
    dsimp only [Nneed] at hX₃_ge
    omega
  have hForb_lt : Z₂.card + M ^ 2 * q + (M + M ^ 2 * q) + (M ^ 2 * q) * (ℓ - 1) <
      (cjlF L (ℓ - 1)) ^ 16 := by
    have hq_le : M ^ 2 * q ≤ M ^ 2 * k := Nat.mul_le_mul_left _ hqk
    have hql_le : (M ^ 2 * q) * (ℓ - 1) ≤ M ^ 2 * k := by
      have h1 : q * (ℓ - 1) ≤ k := by
        calc
          q * (ℓ - 1) ≤ q * ℓ := Nat.mul_le_mul_left q (Nat.sub_le ℓ 1)
          _ ≤ q * ℓ + r := Nat.le_add_right _ _
          _ = k := hkq.symm
      calc
        (M ^ 2 * q) * (ℓ - 1) = M ^ 2 * (q * (ℓ - 1)) := by ring
        _ ≤ M ^ 2 * k := Nat.mul_le_mul_left _ h1
    have hlt_L : Z₂.card + M ^ 2 * q + (M + M ^ 2 * q) + (M ^ 2 * q) * (ℓ - 1) < L := by omega
    exact lt_of_lt_of_le hlt_L (le_trans hf_ge_L (hf_pow 16 (by omega)))
  exact assemble_waypoints_and_connect G hkq hq1 hℓ2 hrl hM v w₁ w₂ a_even b T Z₁ Z₂ X₁ X₂ X₃ U
    hw₁_Z₁ hw₂_notZ₁ hZ₁_Z₂ hw₂_Z₂ hb_inj hb_prop hT_path hT_Z hT_neb hT_inj
    hEven_a hOdd_w₁ hX₃_subN hX₃_subX₁ hX₃_subX₂
    (fun x hx => (Finset.mem_sdiff.mp (hX₃_sub hx)).2)
    hX₂_bad hU_disjZ₂ hU_card hX₃_badU hX₃_card hForb_lt

/- ## Section 9: Main Theorem (`card_notGood_kPaths_le`) -/

open Classical in
/-- In a graph of maximum degree `≤ D`, for fixed `i < j ≤ k` and a fixed `(j - i)`-path `Q`,
at most `D ^ (k - (j - i))` simple `k`-paths `P` satisfy `subPath P i j = Q`. -/
private lemma card_simplePaths_extending_subPath_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D k i j : ℕ}
    (hD : ∀ v : V, G.degree v ≤ D) (hij : i < j) (hj : j ≤ k)
    (Q : Fin (j - i + 1) → V) :
    (Finset.univ.filter (fun P : Fin (k + 1) → V =>
      IsSimplePath G k P ∧ subPath P i j (le_of_lt hij) hj = Q)).card ≤
      D ^ (k - (j - i)) := by
  set S₁ := Finset.univ.filter (fun P₁ : Fin (i + 1) → V => IsSimplePath G i P₁ ∧ P₁ 0 = Q 0)
  set S₂ := Finset.univ.filter (fun P₂ : Fin (k - j + 1) → V =>
    IsSimplePath G (k - j) P₂ ∧ P₂ 0 = Q (Fin.last (j - i)))
  let split : (Fin (k + 1) → V) → (Fin (i + 1) → V) × (Fin (k - j + 1) → V) := fun P =>
    (revPath (subPath P 0 i (Nat.zero_le i) (by omega)), subPath P j k hj le_rfl)
  calc
    (Finset.univ.filter (fun P : Fin (k + 1) → V =>
        IsSimplePath G k P ∧ subPath P i j (le_of_lt hij) hj = Q)).card
        ≤ (S₁ ×ˢ S₂).card := by
      refine Finset.card_le_card_of_injOn split ?_ ?_
      · intro P hP
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        simp only [Finset.mem_coe, Finset.mem_product, S₁, S₂, Finset.mem_filter, Finset.mem_univ,
          true_and, split]
        refine ⟨⟨isSimplePath_revPath (isSimplePath_subPath hP.1 0 i (Nat.zero_le i) (by omega)), ?_⟩,
          ⟨isSimplePath_subPath hP.1 j k hj le_rfl, ?_⟩⟩
        · rw [revPath_zero, ← hP.2]
          simp only [subPath]
          congr 1
          exact Fin.ext (by simp only [Fin.val_last, Fin.val_zero]; omega)
        · rw [← hP.2]
          simp only [subPath]
          congr 1
          exact Fin.ext (by simp only [Fin.val_last, Fin.val_zero]; omega)
      · intro P₁ hP₁ P₂ hP₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
        simp only [split, Prod.mk.injEq] at heq
        funext r
        by_cases hr1 : r.val ≤ i
        · have h1 := congrFun heq.1 ⟨i - r.val, by omega⟩
          simp only [revPath, subPath] at h1
          convert h1 using 2 <;> exact Fin.ext (by dsimp only; omega)
        · by_cases hr2 : r.val ≤ j
          · have hq : subPath P₁ i j (le_of_lt hij) hj = subPath P₂ i j (le_of_lt hij) hj :=
              hP₁.2.trans hP₂.2.symm
            have h2 := congrFun hq ⟨r.val - i, by omega⟩
            simp only [subPath] at h2
            convert h2 using 2 <;> exact Fin.ext (by dsimp only; omega)
          · have h3 := congrFun heq.2 ⟨r.val - j, by omega⟩
            simp only [subPath] at h3
            convert h3 using 2 <;> exact Fin.ext (by dsimp only; omega)
    _ = S₁.card * S₂.card := Finset.card_product S₁ S₂
    _ ≤ D ^ i * D ^ (k - j) :=
      Nat.mul_le_mul (card_simplePaths_from_le G hD (Q 0) i)
        (card_simplePaths_from_le G hD (Q (Fin.last (j - i))) (k - j))
    _ = D ^ (i + (k - j)) := (pow_add D i (k - j)).symm
    _ = D ^ (k - (j - i)) := by congr 1; omega

open Classical in
/-- In any `Ψ^{(k)}(K_{M, M})`-free `K`-almost-regular graph with sufficiently large minimum degree `δ`,
for every sufficiently large `L` the number of simple `k`-paths that are not `L`-good is at most
`2 * (k + 1)^2 * K^k / L * |V| * δ^k`. -/
theorem card_notGood_kPaths_le (k M K : ℕ) (hk : 2 ≤ k) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ δ₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ),
        ¬ HasPsiKComplete G k M →
        δ₀ ≤ δ →
        (∀ v : V, δ ≤ G.degree v ∧ G.degree v ≤ K * δ) →
        L * (Finset.univ.filter (fun P : Fin (k + 1) → V =>
          IsSimplePath G k P ∧ ¬ IsGoodPath G L k P)).card ≤
          2 * (k + 1) ^ 2 * K ^ k * Fintype.card V * δ ^ k := by
  refine ⟨cjlL0 k M K, by dsimp only [cjlL0]; omega, fun L hL => ⟨cjlDelta0 k M L, ?_⟩⟩
  intro V _ _ G _ δ hfree hδ hdeg_both
  have hdeg : ∀ v : V, G.degree v ≤ K * δ := fun v => (hdeg_both v).2
  have hL1 : 1 ≤ L := by
    have : 1 ≤ cjlL0 k M K := by dsimp only [cjlL0]; omega
    omega
  -- Bound total admissible non-good ℓ-paths for every 2 ≤ ℓ ≤ k
  have hAdm_total : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ k →
      L * (Finset.univ.filter (fun Q : Fin (ℓ + 1) → V =>
        IsAdmissiblePath G L ℓ Q ∧ ¬ IsGoodPath G L ℓ Q)).card ≤
        2 * (K * δ) ^ ℓ * Fintype.card V := by
    intro ℓ hℓ2 hℓk
    set A := Finset.univ.filter (fun Q : Fin (ℓ + 1) → V =>
      IsAdmissiblePath G L ℓ Q ∧ ¬ IsGoodPath G L ℓ Q)
    have hA_sum : A.card = ∑ v : V, (Finset.univ.filter (fun Q : Fin (ℓ + 1) → V =>
        IsAdmissiblePath G L ℓ Q ∧ ¬ IsGoodPath G L ℓ Q ∧ Q 1 = v)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun Q : Fin (ℓ + 1) → V => Q 1)
        (s := A) (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.card_bij (fun Q _ => Q) ?_ (fun _ _ _ _ h => h) ?_
      · intro Q hQ
        simp only [Finset.mem_filter, A, Finset.mem_univ, true_and] at hQ ⊢
        exact ⟨hQ.1.1, hQ.1.2, hQ.2⟩
      · intro Q hQ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        exact ⟨Q, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ.1, hQ.2.1⟩, hQ.2.2⟩, rfl⟩
    have hf_ge : L ≤ cjlF L (ℓ - 1) := cjlF_ge_L hL1 (by omega)
    calc
      L * A.card ≤ cjlF L (ℓ - 1) * A.card := Nat.mul_le_mul_right _ hf_ge
      _ = ∑ v : V, cjlF L (ℓ - 1) * (Finset.univ.filter (fun Q : Fin (ℓ + 1) → V =>
            IsAdmissiblePath G L ℓ Q ∧ ¬ IsGoodPath G L ℓ Q ∧ Q 1 = v)).card := by
        rw [hA_sum, Finset.mul_sum]
      _ ≤ ∑ _v : V, (2 * (K * δ) ^ ℓ) := Finset.sum_le_sum fun v _ =>
        card_admissible_notGood_centered_le G hk hM hK hℓ2 hℓk hL hδ hfree hdeg v
      _ = Fintype.card V * (2 * (K * δ) ^ ℓ) := by simp
      _ = 2 * (K * δ) ^ ℓ * Fintype.card V := by ring
  -- Cover all simple non-good k-paths by their minimal non-good subpath (i, j)
  let S : Fin (k + 1) × Fin (k + 1) → Finset (Fin (k + 1) → V) := fun p =>
    Finset.univ.filter (fun P : Fin (k + 1) → V =>
      IsSimplePath G k P ∧
      ∃ hlt : p.1.val < p.2.val,
        2 ≤ p.2.val - p.1.val ∧
        IsAdmissiblePath G L (p.2.val - p.1.val)
          (subPath P p.1.val p.2.val (le_of_lt hlt) (Nat.le_of_lt_succ p.2.isLt)) ∧
        ¬ IsGoodPath G L (p.2.val - p.1.val)
          (subPath P p.1.val p.2.val (le_of_lt hlt) (Nat.le_of_lt_succ p.2.isLt)))
  have hcover : Finset.univ.filter (fun P : Fin (k + 1) → V =>
      IsSimplePath G k P ∧ ¬ IsGoodPath G L k P) ⊆ Finset.univ.biUnion S := by
    intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    set BadSub := (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p =>
      ∃ hlt : p.1.val < p.2.val,
        ¬ IsGoodPath G L (p.2.val - p.1.val)
          (subPath P p.1.val p.2.val (le_of_lt hlt) (Nat.le_of_lt_succ p.2.isLt)))
    have hBad_ne : BadSub.Nonempty := by
      refine ⟨(0, Fin.last k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      refine ⟨by simp only [Fin.val_zero, Fin.val_last]; omega, ?_⟩
      intro hgood
      apply hP.2
      exact (isGoodPath_congr (by simp only [Fin.val_zero, Fin.val_last]; omega)
        (fun r s hrs => by
          simp only [subPath]
          congr 1
          exact Fin.ext (by simp only [Fin.val_zero, zero_add]; exact hrs))).mp hgood
    obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image BadSub (fun p => p.2.val - p.1.val) hBad_ne
    simp only [BadSub, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
    obtain ⟨hlt, hnotgood⟩ := hp_mem
    have hℓ2 : 2 ≤ p.2.val - p.1.val := by
      by_contra hlt2
      have hlen1 : p.2.val - p.1.val = 1 := by omega
      apply hnotgood
      let Q1 : Fin 2 → V := fun r =>
        subPath P p.1.val p.2.val (le_of_lt hlt) (Nat.le_of_lt_succ p.2.isLt) ⟨r.val, by omega⟩
      have hsimp : IsSimplePath G 1 Q1 :=
        (isSimplePath_congr hlen1 (fun r₁ r₂ h => by
          dsimp only [Q1]; congr 1; exact Fin.ext h)).mp
          (isSimplePath_subPath hP.1 p.1.val p.2.val (le_of_lt hlt) (Nat.le_of_lt_succ p.2.isLt))
      have hgood1 : IsGoodPath G L 1 Q1 := by rw [IsGoodPath]; exact hsimp
      exact (isGoodPath_congr hlen1 (fun r₁ r₂ h => by
        dsimp only [Q1]; congr 1; exact Fin.ext h)).mpr hgood1
    have hadm : IsAdmissiblePath G L (p.2.val - p.1.val)
        (subPath P p.1.val p.2.val (le_of_lt hlt) (Nat.le_of_lt_succ p.2.isLt)) := by
      refine ⟨isSimplePath_subPath hP.1 p.1.val p.2.val (le_of_lt hlt) (Nat.le_of_lt_succ p.2.isLt), ?_⟩
      intro i' j' hij' hj' hlt_len
      by_contra hbad'
      set q' : Fin (k + 1) × Fin (k + 1) :=
        (⟨p.1.val + i', by omega⟩, ⟨p.1.val + j', by omega⟩)
      have hq'_mem : q' ∈ BadSub := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [q']; omega, ?_⟩
        intro hgood'
        apply hbad'
        exact (isGoodPath_congr (by dsimp only [q']; omega)
          (fun r s hrs => by
            simp only [subPath]
            congr 1
            exact Fin.ext (by dsimp only [q']; omega))).mp hgood'
      have hle := hp_min q' hq'_mem
      dsimp only [q'] at hle
      omega
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.1, hlt, hℓ2, hadm, hnotgood⟩⟩
  -- Bound each piece L * (S p).card ≤ 2 * K ^ k * Fintype.card V * δ ^ k
  have hS_bound : ∀ p : Fin (k + 1) × Fin (k + 1),
      L * (S p).card ≤ 2 * K ^ k * Fintype.card V * δ ^ k := by
    intro p
    by_cases hp : p.1.val < p.2.val ∧ 2 ≤ p.2.val - p.1.val
    · obtain ⟨hlt, hℓ2⟩ := hp
      set ℓ := p.2.val - p.1.val
      have hℓk : ℓ ≤ k := by omega
      have hj : p.2.val ≤ k := Nat.le_of_lt_succ p.2.isLt
      set A := Finset.univ.filter (fun Q : Fin (ℓ + 1) → V =>
        IsAdmissiblePath G L ℓ Q ∧ ¬ IsGoodPath G L ℓ Q)
      have hmaps : ∀ P ∈ S p, subPath P p.1.val p.2.val (le_of_lt hlt) hj ∈ A := by
        intro P hP
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        obtain ⟨_, _, _, hadm, hng⟩ := hP
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm, hng⟩
      have hcard_Sp : (S p).card ≤ A.card * (K * δ) ^ (k - ℓ) := by
        calc
          (S p).card = ∑ Q ∈ A,
              ((S p).filter (fun P => subPath P p.1.val p.2.val (le_of_lt hlt) hj = Q)).card := by
            rw [← Finset.card_eq_sum_card_fiberwise hmaps]
          _ ≤ ∑ _Q ∈ A, (K * δ) ^ (k - ℓ) := by
            refine Finset.sum_le_sum fun Q _ => ?_
            calc
              ((S p).filter (fun P => subPath P p.1.val p.2.val (le_of_lt hlt) hj = Q)).card
                  ≤ (Finset.univ.filter (fun P : Fin (k + 1) → V =>
                      IsSimplePath G k P ∧ subPath P p.1.val p.2.val (le_of_lt hlt) hj = Q)).card := by
                refine Finset.card_le_card fun P hP => ?_
                simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hP ⊢
                exact ⟨hP.1.1, hP.2⟩
              _ ≤ (K * δ) ^ (k - ℓ) := card_simplePaths_extending_subPath_le G hdeg hlt hj Q
          _ = A.card * (K * δ) ^ (k - ℓ) := by simp
      calc
        L * (S p).card ≤ L * (A.card * (K * δ) ^ (k - ℓ)) := Nat.mul_le_mul_left L hcard_Sp
        _ = (L * A.card) * (K * δ) ^ (k - ℓ) := by ring
        _ ≤ (2 * (K * δ) ^ ℓ * Fintype.card V) * (K * δ) ^ (k - ℓ) :=
          Nat.mul_le_mul_right _ (hAdm_total ℓ hℓ2 hℓk)
        _ = 2 * ((K * δ) ^ ℓ * (K * δ) ^ (k - ℓ)) * Fintype.card V := by ring
        _ = 2 * (K * δ) ^ (ℓ + (k - ℓ)) * Fintype.card V := by rw [pow_add]
        _ = 2 * (K * δ) ^ k * Fintype.card V := by rw [show ℓ + (k - ℓ) = k by omega]
        _ = 2 * K ^ k * Fintype.card V * δ ^ k := by rw [mul_pow]; ring
    · have hempty : S p = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        obtain ⟨_, hlt, hℓ2, _, _⟩ := hP
        exact hp ⟨hlt, hℓ2⟩
      rw [hempty, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  -- Sum over all (k + 1)^2 pairs p
  calc
    L * (Finset.univ.filter (fun P : Fin (k + 1) → V =>
        IsSimplePath G k P ∧ ¬ IsGoodPath G L k P)).card
        ≤ L * (Finset.univ.biUnion S).card := Nat.mul_le_mul_left L (Finset.card_le_card hcover)
    _ ≤ L * ∑ p : Fin (k + 1) × Fin (k + 1), (S p).card :=
      Nat.mul_le_mul_left L Finset.card_biUnion_le
    _ = ∑ p : Fin (k + 1) × Fin (k + 1), L * (S p).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _p : Fin (k + 1) × Fin (k + 1), (2 * K ^ k * Fintype.card V * δ ^ k) :=
      Finset.sum_le_sum fun p _ => hS_bound p
    _ = (k + 1) ^ 2 * (2 * K ^ k * Fintype.card V * δ ^ k) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul, sq]
    _ = 2 * (k + 1) ^ 2 * K ^ k * Fintype.card V * δ ^ k := by ring

end Erdos571
