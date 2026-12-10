import Mathlib

/-!
Two counting lemmas for dense bipartite relations.
-/

namespace E571

open Finset
open scoped Classical

variable {A B Z : Type*}

/-- Number of pairs in `X × Y` related by `R`. -/
noncomputable def pairCount (R : A → B → Prop) (X : Finset A) (Y : Finset B) : ℕ :=
  ∑ y ∈ Y, (X.filter fun x ↦ R x y).card

theorem pairCount_swap (R : A → B → Prop) (X : Finset A) (Y : Finset B) :
    pairCount R X Y = pairCount (fun y x ↦ R x y) Y X := by
  classical
  simp only [pairCount, card_filter]
  rw [sum_comm]

/-- A set of right vertices, each joined to many left vertices. Sizes may be
   compared against upper bounds `D` and `N` on the class sizes. -/
private theorem rich_rights (R : A → B → Prop) (X : Finset A) (Y : Finset B)
    {C D N : ℕ} (hD : 0 < D) (hX : X.card ≤ D) (hY : Y.card ≤ N)
    (hE : D * N ≤ C * pairCount R X Y) :
    ∃ T ⊆ Y, N ≤ 2 * C * T.card ∧
      ∀ y ∈ T, D ≤ 2 * C * (X.filter fun x ↦ R x y).card := by
  classical
  let deg (y : B) := (X.filter fun x ↦ R x y).card
  let T := Y.filter fun y ↦ D ≤ 2 * C * deg y
  have hT : T ⊆ Y := filter_subset _ _
  refine ⟨T, hT, ?_, fun y hy ↦ (mem_filter.mp hy).2⟩
  have hbad : (2 * C) * (∑ y ∈ Y \ T, deg y) ≤ D * N := by
    calc
      _ = ∑ y ∈ Y \ T, (2 * C) * deg y := mul_sum ..
      _ ≤ ∑ _ ∈ Y \ T, D := sum_le_sum fun y hy ↦ by
        by_contra! h
        exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, h.le⟩)
      _ ≤ D * N := by
        simpa [mul_comm] using Nat.mul_le_mul_right D ((card_le_card sdiff_subset).trans hY)
  have hgood : (2 * C) * (∑ y ∈ T, deg y) ≤ (2 * C * T.card) * D := by
    calc
      _ ≤ (2 * C) * ∑ _ ∈ T, D := Nat.mul_le_mul_left _ <| sum_le_sum fun _ _ ↦
        (card_filter_le ..).trans hX
      _ = _ := by simp [mul_assoc]
  have hsplit := Nat.add_le_add hbad hgood
  rw [← Nat.mul_add, sum_sdiff hT] at hsplit
  change 2 * C * pairCount R X Y ≤ _ at hsplit
  have hdbl : 2 * (D * N) ≤ 2 * C * pairCount R X Y := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hE
  apply Nat.le_of_mul_le_mul_left (c := D) _ hD
  rw [Nat.mul_comm D (2*C*T.card)]
  omega

/-- One greedy step in building a complete rectangle. Each remaining right
vertex sees a fixed proportion of `X` and loses at most `#S` choices. -/
private theorem enlarge_rect (R : A → B → Prop) (X S : Finset A) (T : Finset B)
    {D C : ℕ} (hD : 0 < D) (hX : X.card ≤ D) (hs : 4*C*S.card ≤ D)
    (ht : T.Nonempty) (hrich : ∀ y ∈ T, D ≤ 2*C*(X.filter fun x ↦ R x y).card) :
    ∃ x ∈ X \ S, T.card ≤ 4*C*(T.filter fun y ↦ R x y).card := by
  classical
  let U := X \ S
  have hU : U.card ≤ D := (card_le_card sdiff_subset).trans hX
  have ha (y : B) (hy : y ∈ T) : D ≤ 4*C*(U.filter fun x ↦ R x y).card := by
    have hspl : ((X.filter fun x ↦ R x y) \ S) = U.filter fun x ↦ R x y := by
      ext x; simp [U, and_assoc, and_comm]
    have h := card_le_card_sdiff_add_card (s := X.filter fun x ↦ R x y) (t := S)
    rw [hspl] at h
    have he := (hrich y hy).trans (Nat.mul_le_mul_left (2*C) h)
    nlinarith only [he, hs]
  have hnU : U.Nonempty := by
    by_contra! hempty
    obtain ⟨y, hy⟩ := ht
    have h := ha y hy
    rw [hempty] at h
    simp at h
    omega
  apply exists_le_of_sum_le hnU
  rw [← mul_sum, ← pairCount, ← pairCount_swap R]
  calc
    (∑ _ ∈ U, T.card) ≤ D * T.card := by simpa using Nat.mul_le_mul_right T.card hU
    _ = (∑ _ ∈ T, D) := by simp [mul_comm]
    _ ≤ ∑ y ∈ T, (4*C)*(U.filter fun x ↦ R x y).card := sum_le_sum ha
    _ = (4*C)*pairCount R U T := (mul_sum ..).symm

/-- A dense relation on `X × Y` contains `t` left vertices joined to a
positive, explicitly bounded proportion of the right vertices. -/
theorem complete_rect_large_right (R : A → B → Prop) (X : Finset A) (Y : Finset B)
    {C D N t : ℕ} (hD : 0 < D) (hN : 0 < N) (hX : X.card ≤ D) (hY : Y.card ≤ N)
    (hE : D * N ≤ C * pairCount R X Y) (hs : 4*C*t ≤ D) :
    ∃ S ⊆ X, S.card = t ∧ ∃ T ⊆ Y,
      N ≤ (2*C*(4*C)^t) * T.card ∧ ∀ x ∈ S, ∀ y ∈ T, R x y := by
  classical
  obtain ⟨T₀, hT₀, hcnt, hdeg⟩ := rich_rights R X Y hD hX hY hE
  suffices ∀ i ≤ t, ∃ S ⊆ X, S.card = i ∧ ∃ T ⊆ T₀,
      N ≤ (2*C*(4*C)^i)*T.card ∧ ∀ x ∈ S, ∀ y ∈ T, R x y by
    obtain ⟨S, hS, hsS, T, hT, hcnt, hadj⟩ := this t le_rfl
    exact ⟨S, hS, hsS, T, hT.trans hT₀, hcnt, hadj⟩
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨∅, empty_subset _, by simp, T₀, Subset.rfl, by simpa using hcnt, by simp⟩
  | succ i ih =>
    intro hit
    obtain ⟨S, hS, hSc, T, hT, hN₁, hAll⟩ := ih ((Nat.le_succ _).trans hit)
    have ht : T.Nonempty := by
      by_contra he
      simp [not_nonempty_iff_eq_empty.mp he] at hN₁
      omega
    obtain ⟨x, hx, hNx⟩ := enlarge_rect R X S T hD hX (by
      rw [hSc]; exact (Nat.mul_le_mul_left _ (by omega : i ≤ t)).trans hs) ht
        (fun y hy ↦ hdeg y (hT hy))
    refine ⟨insert x S, insert_subset (mem_sdiff.mp hx).1 hS,
      by rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hSc], T.filter fun y ↦ R x y,
      (filter_subset ..).trans hT, ?_, ?_⟩
    · simpa [pow_succ, Nat.mul_assoc] using hN₁.trans (Nat.mul_le_mul_left _ hNx)
    · intro x' hx' y hy
      obtain hx' | hx' := mem_insert.mp hx'
      · exact hx' ▸ (mem_filter.mp hy).2
      · exact hAll x' hx' y (mem_filter.mp hy).1

/-- Remove vertices of small relative degree on either side. -/
theorem bip_minDegree_core (R : A → B → Prop) (X : Finset A) (Y : Finset B)
    (m : ℕ) (hE : m*(X.card+Y.card) < pairCount R X Y) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.Nonempty ∧ Y'.Nonempty ∧
      (∀ x ∈ X', m ≤ (Y'.filter fun y ↦ R x y).card) ∧
      (∀ y ∈ Y', m ≤ (X'.filter fun x ↦ R x y).card) := by
  classical
  by_cases hX : ∀ x ∈ X, m ≤ (Y.filter fun y ↦ R x y).card
  · by_cases hY : ∀ y ∈ Y, m ≤ (X.filter fun x ↦ R x y).card
    · refine ⟨X, Subset.rfl, Y, Subset.rfl, ?_, ?_, hX, hY⟩
      · by_contra hn
        simp [not_nonempty_iff_eq_empty.mp hn, pairCount] at hE
      · by_contra hn
        simp [not_nonempty_iff_eq_empty.mp hn, pairCount] at hE
    · push Not at hY
      obtain ⟨y, hy, hc⟩ := hY
      have hsum : pairCount R X (Y.erase y) + (X.filter fun x ↦ R x y).card = pairCount R X Y :=
        sum_erase_add Y _ hy
      have he : m*(X.card+(Y.erase y).card) < pairCount R X (Y.erase y) := by
        have hcY := card_erase_add_one hy
        rw [← hsum, ← hcY, ← Nat.add_assoc, Nat.mul_add] at hE
        omega
      obtain ⟨X', hX', Y', hY', h⟩ := bip_minDegree_core R X (Y.erase y) m he
      exact ⟨X', hX', Y', hY'.trans (erase_subset ..), h⟩
  · push Not at hX
    obtain ⟨x, hx, hc⟩ := hX
    have hsum : pairCount R (X.erase x) Y + (Y.filter fun y ↦ R x y).card = pairCount R X Y := by
      rw [pairCount_swap R (X.erase x), pairCount_swap R X]
      exact sum_erase_add X _ hx
    have he : m*((X.erase x).card+Y.card) < pairCount R (X.erase x) Y := by
      have hcX := card_erase_add_one hx
      rw [← hsum, ← hcX] at hE
      rw [show (X.erase x).card + 1 + Y.card = ((X.erase x).card + Y.card) + 1 by omega,
        Nat.mul_add] at hE
      omega
    obtain ⟨X', hX', Y', hY', h⟩ := bip_minDegree_core R (X.erase x) Y m he
    exact ⟨X', hX'.trans (erase_subset ..), Y', hY', h⟩
termination_by X.card + Y.card
decreasing_by
  · apply Nat.add_lt_add_left; exact Finset.card_erase_lt_of_mem hy
  · apply Nat.add_lt_add_right; exact Finset.card_erase_lt_of_mem hx

/-- Given many rich endpoint pairs, choose a fixed set of left endpoints and
find arbitrarily high minimum degree on a pair of pools, one consisting of
right endpoints rich to every selected left endpoint. The other pool comprises
penultimate vertices, accessible from any one chosen left endpoint. -/
theorem rich_rect_core (R : A → B → Prop) (Adj : Z → B → Prop)
    (X : Finset A) (Y : Finset B) (pool : A → Finset Z) {C D N t m : ℕ}
    (hD : 0 < D) (hN : 0 < N) (ht : 0 < t) (hX : X.card ≤ D) (hY : Y.card ≤ N)
    (hE : D * N ≤ C * pairCount R X Y) (hs : 4*C*t ≤ D)
    (hp : ∀ x ∈ X, (pool x).card ≤ N)
    (hAdj : ∀ x ∈ X, ∀ y ∈ Y, R x y →
      m*(2*C*(4*C)^t+1)+1 ≤ ((pool x).filter fun z ↦ Adj z y).card) :
    ∃ S ⊆ X, S.card = t ∧ ∃ U : Finset Z, ∃ V ⊆ Y, U.Nonempty ∧ V.Nonempty ∧
      (∀ x ∈ S, ∀ y ∈ V, R x y) ∧
      (∀ z ∈ U, m ≤ (V.filter fun y ↦ Adj z y).card) ∧
      (∀ y ∈ V, m ≤ (U.filter fun z ↦ Adj z y).card) := by
  classical
  obtain ⟨S, hS, hSt, T, hT, hN₁, hR⟩ := complete_rect_large_right R X Y hD hN hX hY hE hs
  obtain ⟨x, hx⟩ := card_pos.mp (hSt ▸ ht : 0 < S.card)
  have hTpos : 0 < T.card := by
    by_contra! hh
    have hzero : T.card = 0 := by omega
    simp [hzero] at hN₁
    omega
  have hp' := (hp x (hS hx)).trans hN₁
  let P := 2*C*(4*C)^t
  have he : m*((pool x).card + T.card) < pairCount Adj (pool x) T := by
    calc
      m*((pool x).card + T.card) ≤ m*(P*T.card + T.card) := by
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hp' _)
      _ < (m*(P+1)+1)*T.card := by nlinarith only [hTpos]
      _ = ∑ _ ∈ T, (m*(P+1)+1) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun y hy ↦ hAdj x (hS hx) y (hT hy) (hR x hx y hy)
  obtain ⟨U, hU, V, hV, hUn, hVn, hadj, hadj'⟩ := bip_minDegree_core Adj (pool x) T m he
  exact ⟨S, hS, hSt, U, V, hV.trans hT, hUn, hVn, fun x hx y hy ↦ hR x hx y (hV hy), hadj, hadj'⟩

end E571
