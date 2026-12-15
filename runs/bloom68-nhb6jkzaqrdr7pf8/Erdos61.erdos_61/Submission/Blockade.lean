import Submission.KappaCritical

/-!
# Signed Neighborhoods, Blockades, and Semi-Pure Pair Extraction

This file unifies the treatment of adjacency (`b = true`) and non-adjacency (`b = false`)
for blockades and semi-pure pairs, proving the union bound on signed neighborhoods and
the scale-free semi-pure vs. coverage dichotomy.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open Classical
open Finset
open SimpleGraph

namespace Erdos61

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Signed adjacency relation between `u` and `v` in `G` for sign `b : Bool`:
`G.Adj u v` when `b = true`, and `¬G.Adj u v` when `b = false`. -/
def adjSign (G : SimpleGraph V) (b : Bool) (u v : V) : Prop :=
  if b then G.Adj u v else ¬G.Adj u v

/-- The `b`-signed neighborhood of `u` in `B`. -/
noncomputable def neighSign (G : SimpleGraph V) (b : Bool) (B : Finset V) (u : V) : Finset V :=
  B.filter (fun v => adjSign G b u v)

/-- The `b`-signed neighborhood of a vertex set `I` in `B` (vertices in `B` having at least one
`b`-neighbor in `I`). -/
noncomputable def setNeighSign (G : SimpleGraph V) (b : Bool) (B I : Finset V) : Finset V :=
  B.filter (fun v => ∃ u ∈ I, adjSign G b u v)

/-- The `b`-signed anti-neighborhood of `I` in `B` (vertices in `B` having no `b`-neighbor in `I`). -/
noncomputable def setAntiSign (G : SimpleGraph V) (b : Bool) (B I : Finset V) : Finset V :=
  B.filter (fun v => ∀ u ∈ I, ¬adjSign G b u v)

/-- A set `I` is `b`-stable (has no internal `b`-edges) if it is an independent set (`b = true`)
or a clique (`b = false`). -/
def IsStableSign (G : SimpleGraph V) (b : Bool) (I : Finset V) : Prop :=
  if b then G.IsIndepSet (I : Set V) else G.IsClique (I : Set V)

/-- The maximum size of a `b`-stable subset of `A`: `alphaSet G A` for `b = true` and
`omegaSet G A` for `b = false`. -/
noncomputable def stableNumSign (G : SimpleGraph V) (b : Bool) (A : Finset V) : ℕ :=
  if b then alphaSet G A else omegaSet G A

lemma neighSign_subset (G : SimpleGraph V) (b : Bool) (B : Finset V) (u : V) :
    neighSign G b B u ⊆ B :=
  Finset.filter_subset _ _

lemma setNeighSign_subset (G : SimpleGraph V) (b : Bool) (B I : Finset V) :
    setNeighSign G b B I ⊆ B :=
  Finset.filter_subset _ _

lemma setAntiSign_subset (G : SimpleGraph V) (b : Bool) (B I : Finset V) :
    setAntiSign G b B I ⊆ B :=
  Finset.filter_subset _ _

lemma card_setNeighSign_add_card_setAntiSign (G : SimpleGraph V) (b : Bool) (B I : Finset V) :
    (setNeighSign G b B I).card + (setAntiSign G b B I).card = B.card := by
  unfold setNeighSign setAntiSign
  have hdisj : Disjoint
      (B.filter (fun v => ∃ u ∈ I, adjSign G b u v))
      (B.filter (fun v => ∀ u ∈ I, ¬adjSign G b u v)) := by
    rw [Finset.disjoint_filter]
    intro v _ ⟨u, hu, hadj⟩ hall
    exact hall u hu hadj
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext v
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases h : ∃ u ∈ I, adjSign G b u v
  · exact ⟨fun h1 => h1.elim And.left And.left, fun hvB => Or.inl ⟨hvB, h⟩⟩
  · push Not at h
    exact ⟨fun h1 => h1.elim And.left And.left, fun hvB => Or.inr ⟨hvB, h⟩⟩

lemma setNeighSign_subset_biUnion (G : SimpleGraph V) (b : Bool) (B I : Finset V) :
    setNeighSign G b B I ⊆ I.biUnion (fun u => neighSign G b B u) := by
  intro v hv
  unfold setNeighSign at hv
  obtain ⟨hvB, u, huI, hadj⟩ := Finset.mem_filter.mp hv
  rw [Finset.mem_biUnion]
  exact ⟨u, huI, Finset.mem_filter.mpr ⟨hvB, hadj⟩⟩

lemma card_setNeighSign_le_sum (G : SimpleGraph V) (b : Bool) (B I : Finset V) :
    (setNeighSign G b B I).card ≤ ∑ u ∈ I, (neighSign G b B u).card := by
  calc
    (setNeighSign G b B I).card
      ≤ (I.biUnion (fun u => neighSign G b B u)).card :=
        Finset.card_le_card (setNeighSign_subset_biUnion G b B I)
    _ ≤ ∑ u ∈ I, (neighSign G b B u).card := Finset.card_biUnion_le

lemma card_setNeighSign_le_mul {G : SimpleGraph V} {b : Bool} {B I : Finset V} {Δ : ℕ}
    (hΔ : ∀ u ∈ I, (neighSign G b B u).card ≤ Δ) :
    (setNeighSign G b B I).card ≤ I.card * Δ := by
  calc
    (setNeighSign G b B I).card
      ≤ ∑ u ∈ I, (neighSign G b B u).card := card_setNeighSign_le_sum G b B I
    _ ≤ ∑ _u ∈ I, Δ := Finset.sum_le_sum hΔ
    _ = I.card * Δ := by simp

lemma exists_isStableSign_card_eq (G : SimpleGraph V) (b : Bool) (A : Finset V) :
    ∃ I ⊆ A, IsStableSign G b I ∧ I.card = stableNumSign G b A := by
  cases b
  · simpa [IsStableSign, stableNumSign] using exists_clique_card_eq_omegaSet G A
  · simpa [IsStableSign, stableNumSign] using exists_indepSet_card_eq_alphaSet G A

lemma isSemiPure_setAntiSign {G : SimpleGraph V} {b : Bool} {A B I : Finset V}
    (hAB : Disjoint A B) (hIA : I ⊆ A) (hIst : IsStableSign G b I)
    (hIcard : I.card = stableNumSign G b A) :
    IsSemiPure G A (setAntiSign G b B I) := by
  have hdisj : Disjoint A (setAntiSign G b B I) := hAB.mono_right (setAntiSign_subset G b B I)
  cases b
  · right
    refine ⟨hdisj, I, hIA, ?_, ?_, ?_⟩
    · simpa [IsStableSign] using hIst
    · simpa [stableNumSign] using hIcard
    · intro u hu v hv
      have hv' := (Finset.mem_filter.mp hv).2 u hu
      simpa [adjSign] using hv'
  · left
    refine ⟨hdisj, I, hIA, ?_, ?_, ?_⟩
    · simpa [IsStableSign] using hIst
    · simpa [stableNumSign] using hIcard
    · intro u hu v hv
      have hv' := (Finset.mem_filter.mp hv).2 u hu
      simpa [adjSign] using hv'

lemma stableNumSign_lt_of_isTauCriticalSet {G : SimpleGraph V} {τ : ℝ} {Ustar A : Finset V}
    (hcrit : IsTauCriticalSet G τ Ustar) (hAU : A ⊆ Ustar) (b : Bool) :
    (stableNumSign G b A : ℝ) < (Ustar.card : ℝ) ^ τ := by
  cases b
  · simp only [stableNumSign, Bool.false_eq_true, ↓reduceIte]
    have hle : omegaSet G A ≤ omegaSet G Ustar := omegaSet_mono hAU
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (omegaSet_lt_of_isTauCriticalSet hcrit)
  · simp only [stableNumSign, ↓reduceIte]
    have hle : alphaSet G A ≤ alphaSet G Ustar := alphaSet_mono hAU
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (alphaSet_lt_of_isTauCriticalSet hcrit)

/-- Scale-free `SEMI-PURE-OR-COVER` lemma:
For any disjoint `A, B` and sign `b : Bool`, there exists a maximum `b`-stable set `I ⊆ A`
such that either `(A, setAntiSign G b B I)` is a semi-pure pair of size `≥ m`, or
`(setNeighSign G b B I).card > B.card - m`. -/
theorem semiPure_or_cover {G : SimpleGraph V} {A B : Finset V}
    (hAB : Disjoint A B) (b : Bool) (m : ℕ) :
    (∃ B' ⊆ B, m ≤ B'.card ∧ IsSemiPure G A B') ∨
    (∃ I ⊆ A, IsStableSign G b I ∧ I.card = stableNumSign G b A ∧
      B.card < (setNeighSign G b B I).card + m) := by
  obtain ⟨I, hIA, hIst, hIcard⟩ := exists_isStableSign_card_eq G b A
  by_cases hle : m ≤ (setAntiSign G b B I).card
  · left
    exact ⟨setAntiSign G b B I, setAntiSign_subset G b B I, hle,
      isSemiPure_setAntiSign hAB hIA hIst hIcard⟩
  · right
    refine ⟨I, hIA, hIst, hIcard, ?_⟩
    have hsum := card_setNeighSign_add_card_setAntiSign G b B I
    omega

/-- Consequence of `semiPure_or_cover` and the union bound:
If every vertex `u ∈ A` has `(neighSign G b B u).card ≤ Δ` and `stableNumSign G b A * Δ + m ≤ B.card`,
then there is a subset `B' ⊆ B` of size `≥ m` such that `(A, B')` is a semi-pure pair. -/
theorem exists_isSemiPure_of_maxDegree_le {G : SimpleGraph V} {A B : Finset V}
    (hAB : Disjoint A B) (b : Bool) {Δ m : ℕ}
    (hdeg : ∀ u ∈ A, (neighSign G b B u).card ≤ Δ)
    (hbound : stableNumSign G b A * Δ + m ≤ B.card) :
    ∃ B' ⊆ B, m ≤ B'.card ∧ IsSemiPure G A B' := by
  rcases semiPure_or_cover hAB b m with hsp | ⟨I, hIA, _, hIcard, hgt⟩
  · exact hsp
  · exfalso
    have hle : (setNeighSign G b B I).card ≤ I.card * Δ :=
      card_setNeighSign_le_mul (fun u hu => hdeg u (hIA hu))
    rw [hIcard] at hle
    omega

/-- An `r`-blockade in `Ustar` of width `W` is a family `B : Fin r → Finset V` of pairwise
disjoint subsets of `Ustar`, each of cardinality at least `W`. -/
def IsBlockade {r : ℕ} (Ustar : Finset V) (B : Fin r → Finset V) (W : ℕ) : Prop :=
  (∀ i : Fin r, B i ⊆ Ustar) ∧
  (∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j)) ∧
  (∀ i : Fin r, W ≤ (B i).card)

/-- Given a symmetric sign matrix `σ : Fin r → Fin r → Bool`, a blockade `B : Fin r → Finset V`
contains an ordered `σ`-rainbow copy if there exist `x i ∈ B i` (`i : Fin r`) such that
`adjSign G (σ i j) (x i) (x j)` holds for all `i < j`. -/
def HasRainbowCopy {r : ℕ} (G : SimpleGraph V) (σ : Fin r → Fin r → Bool)
    (B : Fin r → Finset V) : Prop :=
  ∃ x : Fin r → V, (∀ i : Fin r, x i ∈ B i) ∧
    ∀ i j : Fin r, i < j → adjSign G (σ i j) (x i) (x j)

lemma adjSign_symm {G : SimpleGraph V} {b : Bool} {u v : V} (h : adjSign G b u v) :
    adjSign G b v u := by
  cases b
  · intro hadj
    exact h hadj.symm
  · exact h.symm

lemma hasRainbowCopy_zero (G : SimpleGraph V) (σ : Fin 0 → Fin 0 → Bool)
    (B : Fin 0 → Finset V) : HasRainbowCopy G σ B := by
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

lemma hasRainbowCopy_one {G : SimpleGraph V} (σ : Fin 1 → Fin 1 → Bool)
    {B : Fin 1 → Finset V} (hB : (B 0).Nonempty) : HasRainbowCopy G σ B := by
  obtain ⟨v, hv⟩ := hB
  refine ⟨fun _ => v, ?_, ?_⟩
  · intro i
    rw [Subsingleton.elim i 0]
    exact hv
  · intro i j hij
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hij
    exact absurd hij (lt_irrefl 0)

/-- Inductive step for rainbow copies: if `B : Fin (r + 1) → Finset V` has no `σ`-rainbow copy,
and `u ∈ B (Fin.last r)`, then any `r`-tuple of blocks `B' i ⊆ neighSign G (σ i.castSucc (Fin.last r)) (B i.castSucc) u`
has no `(fun i j => σ i.castSucc j.castSucc)`-rainbow copy. -/
theorem not_hasRainbowCopy_of_subset_neighSign {r : ℕ} {G : SimpleGraph V}
    {σ : Fin (r + 1) → Fin (r + 1) → Bool} {B : Fin (r + 1) → Finset V}
    (hfree : ¬HasRainbowCopy G σ B)
    {u : V} (hu : u ∈ B (Fin.last r))
    {B' : Fin r → Finset V}
    (hB' : ∀ i : Fin r, B' i ⊆ neighSign G (σ i.castSucc (Fin.last r)) (B i.castSucc) u) :
    ¬HasRainbowCopy G (fun i j => σ i.castSucc j.castSucc) B' := by
  intro ⟨x, hxB', hhadj⟩
  apply hfree
  refine ⟨Fin.snoc x u, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa using hu
    · intro j
      have hmem := hB' j (hxB' j)
      simpa using (Finset.mem_filter.mp hmem).1
  · intro i j
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · intro hij
      exact absurd hij (not_lt_of_ge (Fin.le_last j))
    · refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · intro _
        have hmem := hB' i₀ (hxB' i₀)
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using
          adjSign_symm (Finset.mem_filter.mp hmem).2
      · intro hij
        have hij₀ : i₀ < j₀ := Fin.castSucc_lt_castSucc_iff.mp hij
        simpa [Fin.snoc_castSucc] using hhadj i₀ j₀ hij₀

/-- 2-line Argmin Pigeonhole Lemma:
Given `A : Finset V` and `f : Fin (r + 1) → V → ℕ`, there exists `i₀ : Fin (r + 1)` such that
the subset of `u ∈ A` where `i₀` minimizes `f · u` has cardinality at least `A.card / (r + 1)`
(written `A.card ≤ (r + 1) * P.card`). -/
theorem exists_argmin_fin {r : ℕ} (A : Finset V) (f : Fin (r + 1) → V → ℕ) :
    ∃ i₀ : Fin (r + 1),
      A.card ≤ (r + 1) * (A.filter (fun u => ∀ j : Fin (r + 1), f i₀ u ≤ f j u)).card := by
  by_contra hcontra
  push Not at hcontra
  have hcover : A ⊆ Finset.univ.biUnion
      (fun i₀ : Fin (r + 1) => A.filter (fun u => ∀ j : Fin (r + 1), f i₀ u ≤ f j u)) := by
    intro u hu
    rw [Finset.mem_biUnion]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (r + 1))) (fun j => f j u)
      Finset.univ_nonempty
    exact ⟨i₀, Finset.mem_univ i₀, Finset.mem_filter.mpr ⟨hu, fun j => hi₀ j (Finset.mem_univ j)⟩⟩
  have hle : A.card ≤ ∑ i₀ : Fin (r + 1),
      (A.filter (fun u => ∀ j : Fin (r + 1), f i₀ u ≤ f j u)).card := by
    calc
      A.card ≤ (Finset.univ.biUnion
        (fun i₀ : Fin (r + 1) => A.filter (fun u => ∀ j : Fin (r + 1), f i₀ u ≤ f j u))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ i₀ : Fin (r + 1),
        (A.filter (fun u => ∀ j : Fin (r + 1), f i₀ u ≤ f j u)).card := Finset.card_biUnion_le
  have hsum_lt : ∑ i₀ : Fin (r + 1),
      ((r + 1) * (A.filter (fun u => ∀ j : Fin (r + 1), f i₀ u ≤ f j u)).card) <
      ∑ _i₀ : Fin (r + 1), A.card := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
    intro i₀ _
    exact hcontra i₀
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
  have hmul : (r + 1) * A.card ≤ (r + 1) * ∑ i₀ : Fin (r + 1),
      (A.filter (fun u => ∀ j : Fin (r + 1), f i₀ u ≤ f j u)).card :=
    Nat.mul_le_mul_left (r + 1) hle
  omega

/-- Base case `r = 2`: In any `σ`-rainbow-free `2`-blockade `(B 0, B 1)`, `(B 0, B 1)` is already
a semi-pure pair! -/
theorem isSemiPure_of_not_hasRainbowCopy_two {G : SimpleGraph V}
    {σ : Fin 2 → Fin 2 → Bool} {B : Fin 2 → Finset V}
    (hdisj : Disjoint (B 0) (B 1)) (hfree : ¬HasRainbowCopy G σ B) :
    IsSemiPure G (B 0) (B 1) := by
  have hanti : ∀ u ∈ B 0, ∀ v ∈ B 1, ¬adjSign G (σ 0 1) u v := by
    intro u hu v hv hadj
    apply hfree
    refine ⟨![u, v], ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using hu
      · simpa using hv
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · simpa using hadj
      · exact absurd hij ( by decide )
      · exact absurd hij (lt_irrefl _)
  obtain ⟨I, hIB0, hIst, hIcard⟩ := exists_isStableSign_card_eq G (σ 0 1) (B 0)
  have hEq : setAntiSign G (σ 0 1) (B 1) I = B 1 := by
    ext v
    simp only [setAntiSign, Finset.mem_filter, and_iff_left_iff_imp]
    intro hv u hu
    exact hanti u (hIB0 hu) v hv
  rw [← hEq]
  exact isSemiPure_setAntiSign hdisj hIB0 hIst hIcard

/-- Single inductive step (`r + 2 → r + 1`):
Given an `(r + 2)`-blockade `B` of width `W` with no `σ`-rainbow copy, and any threshold `Δ`,
either:
1. There is a `σ'`-rainbow-free `(r + 1)`-blockade `B'` inside `B` of width `Δ`, OR
2. There is a subset `P ⊆ B (Fin.last (r + 1))` with `W ≤ (r + 1) * P.card` and an index
   `i₀ : Fin (r + 1)` such that every `u ∈ P` has `≤ Δ` neighbors of sign `σ i₀.castSucc (Fin.last (r + 1))`
   in `B i₀.castSucc`. -/
theorem subblockade_or_lowDegree_subset {r : ℕ} {G : SimpleGraph V} {Ustar : Finset V}
    {σ : Fin (r + 2) → Fin (r + 2) → Bool} {B : Fin (r + 2) → Finset V} {W : ℕ}
    (hB : IsBlockade Ustar B W) (hfree : ¬HasRainbowCopy G σ B) (Δ : ℕ) :
    (∃ B' : Fin (r + 1) → Finset V,
      (∀ i : Fin (r + 1), B' i ⊆ B i.castSucc) ∧
      IsBlockade Ustar B' Δ ∧
      ¬HasRainbowCopy G (fun i j => σ i.castSucc j.castSucc) B') ∨
    (∃ (i₀ : Fin (r + 1)) (P : Finset V),
      P ⊆ B (Fin.last (r + 1)) ∧
      W ≤ (r + 1) * P.card ∧
      ∀ u ∈ P, (neighSign G (σ i₀.castSucc (Fin.last (r + 1))) (B i₀.castSucc) u).card ≤ Δ) := by
  by_cases hex : ∃ u ∈ B (Fin.last (r + 1)), ∀ i : Fin (r + 1),
      Δ ≤ (neighSign G (σ i.castSucc (Fin.last (r + 1))) (B i.castSucc) u).card
  · left
    obtain ⟨u, hu, hdeg⟩ := hex
    let B' : Fin (r + 1) → Finset V := fun i =>
      neighSign G (σ i.castSucc (Fin.last (r + 1))) (B i.castSucc) u
    refine ⟨B', fun i => neighSign_subset _ _ _ _, ?_, ?_⟩
    · refine ⟨?_, ?_, hdeg⟩
      · intro i
        exact (neighSign_subset _ _ _ _).trans (hB.1 i.castSucc)
      · intro i j hij
        exact (hB.2.1 i.castSucc j.castSucc (Fin.castSucc_inj.not.mpr hij)).mono
          (neighSign_subset _ _ _ _) (neighSign_subset _ _ _ _)
    · exact not_hasRainbowCopy_of_subset_neighSign hfree hu (fun _ => Finset.Subset.rfl)
  · right
    push Not at hex
    let f : Fin (r + 1) → V → ℕ := fun i u =>
      (neighSign G (σ i.castSucc (Fin.last (r + 1))) (B i.castSucc) u).card
    obtain ⟨i₀, hi₀⟩ := exists_argmin_fin (B (Fin.last (r + 1))) f
    let P := (B (Fin.last (r + 1))).filter (fun u => ∀ j : Fin (r + 1), f i₀ u ≤ f j u)
    refine ⟨i₀, P, Finset.filter_subset _ _, (hB.2.2 (Fin.last (r + 1))).trans hi₀, ?_⟩
    intro u hu
    obtain ⟨huB, hmin⟩ := Finset.mem_filter.mp hu
    obtain ⟨j, hj⟩ := hex u huB
    exact (hmin j).trans (Nat.le_of_lt hj)

lemma stableNumSign_le_max_alpha_omega (G : SimpleGraph V) {Ustar A : Finset V}
    (hAU : A ⊆ Ustar) (b : Bool) :
    stableNumSign G b A ≤ max (alphaSet G Ustar) (omegaSet G Ustar) := by
  cases b
  · simp only [stableNumSign, Bool.false_eq_true, ↓reduceIte]
    exact (omegaSet_mono hAU).trans (le_max_right _ _)
  · simp only [stableNumSign, ↓reduceIte]
    exact (alphaSet_mono hAU).trans (le_max_left _ _)

/-- Single step combining `subblockade_or_lowDegree_subset` and `exists_isSemiPure_of_maxDegree_le`:
Given a `σ`-rainbow-free `(r + 2)`-blockade `B` in `Ustar` of width `W`, if
`max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + m ≤ W`, then either:
1. `B` contains a `σ'`-rainbow-free `(r + 1)`-blockade `B'` of width `Δ`, OR
2. `B` contains a semi-pure pair `(P, Q)` with `W ≤ (r + 1) * P.card` and `m ≤ Q.card`. -/
theorem subblockade_or_isSemiPure {r : ℕ} {G : SimpleGraph V} {Ustar : Finset V}
    {σ : Fin (r + 2) → Fin (r + 2) → Bool} {B : Fin (r + 2) → Finset V} {W Δ m : ℕ}
    (hB : IsBlockade Ustar B W) (hfree : ¬HasRainbowCopy G σ B)
    (hbound : max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + m ≤ W) :
    (∃ B' : Fin (r + 1) → Finset V,
      (∀ i : Fin (r + 1), B' i ⊆ B i.castSucc) ∧
      IsBlockade Ustar B' Δ ∧
      ¬HasRainbowCopy G (fun i j => σ i.castSucc j.castSucc) B') ∨
    (∃ P Q : Finset V,
      P ⊆ Finset.univ.biUnion B ∧ Q ⊆ Finset.univ.biUnion B ∧
      W ≤ (r + 1) * P.card ∧ m ≤ Q.card ∧
      IsSemiPure G P Q) := by
  rcases subblockade_or_lowDegree_subset hB hfree Δ with hsub | ⟨i₀, P, hPB, hPcard, hdeg⟩
  · exact Or.inl hsub
  · right
    have hPU : P ⊆ Ustar := hPB.trans (hB.1 (Fin.last (r + 1)))
    have hne : i₀.castSucc ≠ Fin.last (r + 1) := Fin.castSucc_ne_last i₀
    have hdisj : Disjoint P (B i₀.castSucc) :=
      (hB.2.1 (Fin.last (r + 1)) i₀.castSucc hne.symm).mono_left hPB
    have hst : stableNumSign G (σ i₀.castSucc (Fin.last (r + 1))) P * Δ + m ≤ (B i₀.castSucc).card := by
      calc
        stableNumSign G (σ i₀.castSucc (Fin.last (r + 1))) P * Δ + m
          ≤ max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + m :=
            Nat.add_le_add_right
              (Nat.mul_le_mul_right Δ (stableNumSign_le_max_alpha_omega G hPU _)) m
        _ ≤ W := hbound
        _ ≤ (B i₀.castSucc).card := hB.2.2 i₀.castSucc
    obtain ⟨Q, hQB, hQcard, hsp⟩ :=
      exists_isSemiPure_of_maxDegree_le hdisj (σ i₀.castSucc (Fin.last (r + 1))) hdeg hst
    exact ⟨P, Q, hPB.trans (Finset.subset_biUnion_of_mem B (Finset.mem_univ _)),
      hQB.trans (Finset.subset_biUnion_of_mem B (Finset.mem_univ _)), hPcard, hQcard, hsp⟩

/-- Exact division-free scaling factor for `exists_isSemiPure_of_not_hasRainbowCopy`. -/
def semiPureFactor (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (r + 2) * (K + 1) * semiPureFactor K r

lemma semiPureFactor_pos (K : ℕ) : ∀ r : ℕ, 1 ≤ semiPureFactor K r
  | 0 => le_rfl
  | r + 1 => by
    unfold semiPureFactor
    exact (semiPureFactor_pos K r).trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- By induction on `r : ℕ`, every `σ`-rainbow-free `(r + 2)`-blockade `B` in `Ustar` of width
`W ≥ semiPureFactor (max (alphaSet G Ustar) (omegaSet G Ustar)) r * w`
contains a semi-pure pair `(P, Q)` inside `⋃ i, B i` with `w ≤ P.card` and `w ≤ Q.card`. -/
theorem exists_isSemiPure_of_not_hasRainbowCopy :
    ∀ (r : ℕ) {G : SimpleGraph V} {Ustar : Finset V}
      {σ : Fin (r + 2) → Fin (r + 2) → Bool} {B : Fin (r + 2) → Finset V} {W w : ℕ},
      IsBlockade Ustar B W →
      ¬HasRainbowCopy G σ B →
      semiPureFactor (max (alphaSet G Ustar) (omegaSet G Ustar)) r * w ≤ W →
      ∃ P Q : Finset V,
        P ⊆ Finset.univ.biUnion B ∧
        Q ⊆ Finset.univ.biUnion B ∧
        w ≤ P.card ∧
        w ≤ Q.card ∧
        IsSemiPure G P Q
  | 0, G, Ustar, σ, B, W, w, hB, hfree, hw => by
    have hsp := isSemiPure_of_not_hasRainbowCopy_two (hB.2.1 0 1 (by decide)) hfree
    simp only [semiPureFactor, one_mul] at hw
    refine ⟨B 0, B 1,
      Finset.subset_biUnion_of_mem B (Finset.mem_univ 0),
      Finset.subset_biUnion_of_mem B (Finset.mem_univ 1),
      hw.trans (hB.2.2 0), hw.trans (hB.2.2 1), hsp⟩
  | r + 1, G, Ustar, σ, B, W, w, hB, hfree, hw => by
    let K := max (alphaSet G Ustar) (omegaSet G Ustar)
    let Δ := semiPureFactor K r * w
    have hpos : 1 ≤ semiPureFactor K r := semiPureFactor_pos K r
    have hwΔ : w ≤ Δ := Nat.le_mul_of_pos_left w hpos
    have hw' : (r + 2) * (K + 1) * Δ ≤ W := by
      simpa [semiPureFactor, K, Δ, Nat.mul_assoc] using hw
    have hbound : K * Δ + w ≤ W := by
      have h1 : K * Δ + w ≤ K * Δ + Δ := Nat.add_le_add_left hwΔ (K * Δ)
      have h2 : K * Δ + Δ = (K + 1) * Δ := by ring
      have h3 : (K + 1) * Δ ≤ (r + 2) * ((K + 1) * Δ) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      have h4 : (r + 2) * ((K + 1) * Δ) = (r + 2) * (K + 1) * Δ := by ring
      omega
    rcases subblockade_or_isSemiPure hB hfree hbound with
      ⟨B', hB'sub, hB'blk, hB'free⟩ | ⟨P, Q, hPB, hQB, hPcard, hQcard, hsp⟩
    · obtain ⟨P, Q, hPB', hQB', hP, hQ, hsp⟩ :=
        exists_isSemiPure_of_not_hasRainbowCopy r hB'blk hB'free le_rfl
      have hbi : Finset.univ.biUnion B' ⊆ Finset.univ.biUnion B := by
        intro v hv
        obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_biUnion.mpr ⟨i.castSucc, Finset.mem_univ _, hB'sub i hvi⟩
      exact ⟨P, Q, hPB'.trans hbi, hQB'.trans hbi, hP, hQ, hsp⟩
    · refine ⟨P, Q, hPB, hQB, ?_, hQcard, hsp⟩
      have h1 : (r + 2) * w ≤ (r + 2) * P.card := by
        have h2 : w ≤ (K + 1) * Δ := hwΔ.trans (Nat.le_mul_of_pos_left Δ (by positivity))
        have h3 : (r + 2) * w ≤ (r + 2) * ((K + 1) * Δ) := Nat.mul_le_mul_left (r + 2) h2
        have h4 : (r + 2) * ((K + 1) * Δ) = (r + 2) * (K + 1) * Δ := by ring
        exact (h3.trans (h4 ▸ hw')).trans hPcard
      exact Nat.le_of_mul_le_mul_left h1 (by omega)

end Erdos61
