import Submission.Grid
import Submission.Balance

/-!
# A coloring for grid paths

We impose balance on the sets of boxes traced by injective paths. At lengths
below the full length we only use paths whose length is a near period, so that
the degree at each box is bounded independently of the grid size.
-/

namespace E138
open Finset Filter

namespace Macro

variable {D B M k q : ℕ}

/-- Index a path by the cardinality of its image, so each of its boxes occurs once. -/
noncomputable def edges (D B M k : ℕ) : Finset (Finset (Fin D → ℤ)) := by
  classical
  let V := univ.image (fun u : Fin D → Fin M => fun j => ((u j).val : ℤ))
  exact {e ∈ V.powerset | B ≤ #e ∧ #e ≤ k ∧ ∃ x y : Fin D → ℝ,
    (#e = k ∨ nearPeriod M #e y) ∧ univ.image (gridPath M #e x y) = e}

lemma mem_edges (hM : 0 < M) {e : Finset (Fin D → ℤ)} :
    e ∈ edges D B M k ↔ B ≤ #e ∧ #e ≤ k ∧ ∃ x y : Fin D → ℝ,
      (#e = k ∨ nearPeriod M #e y) ∧ univ.image (gridPath M #e x y) = e := by
  simp only [edges, mem_filter, mem_powerset]
  apply and_iff_right_of_imp
  rintro ⟨_, _, x, y, _, he⟩ v hv
  rw [← he] at hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  obtain ⟨u, hu⟩ := Grid.box_fin hM (fun j => x j + (i.val : ℝ) * y j)
  exact mem_image.mpr ⟨u, mem_univ _, hu.symm⟩

/-- Cover the paths that can yield edges of size `q` incident to `v`. -/
lemma path_cover (D k n q : ℕ) (hq : 0 < q) (v : Fin D → ℤ) :
    ∃ A : Finset (Fin q → Fin D → ℤ),
      #A ≤ (q+1)^(100*(D+1)) * (if q = k then 2^(2*n*(D+1)) else 1) ∧
      ∀ x y, (q = k ∨ nearPeriod (2^n) q y) →
        (∃ i, gridPath (2^n) q x y i = v) → gridPath (2^n) q x y ∈ A := by
  have hp : (q+1)^(80*(D+1)) ≤ (q+1)^(100*(D+1)) :=
    Nat.pow_le_pow_right (Nat.succ_pos q) (by omega)
  by_cases he : q = k
  · obtain ⟨A, hA, cover⟩ := gridPath_bound D (2^n) q (by positivity) hq
    refine ⟨A, hA.trans ?_, fun x y _ _ => cover x y⟩
    rw [if_pos he, ← pow_mul]
    exact Nat.mul_le_mul hp (Nat.pow_le_pow_right (by decide) (by nlinarith))
  · obtain ⟨A, hA, cover⟩ := gridPath_near_bound D (2^n) q (by positivity) hq v
    refine ⟨A, ?_, fun x y h => cover x y (h.resolve_left he)⟩
    rw [if_neg he, mul_one]
    exact hA.trans hp

lemma degree_bound (D B k n : ℕ) (hB : 1 ≤ B) (v : Fin D → ℤ) (q : ℕ) :
    #{e ∈ edges D B (2^n) k | v ∈ e ∧ #e = q} ≤
      (q+1)^(100*(D+1)) * (if q = k then 2^(2*n*(D+1)) else 1) := by
  have hM : 0 < 2^n := by positivity
  by_cases hq : 0 < q
  · obtain ⟨A, hA, cover⟩ := path_cover D k n q hq v
    refine (card_le_card (t := A.image fun f => univ.image f) ?_).trans (card_image_le.trans hA)
    intro e he
    obtain ⟨he, hv, heq⟩ := mem_filter.mp he
    obtain ⟨_, _, x, y, hp, him⟩ := (mem_edges hM).mp he
    rw [heq] at hp him
    rw [← him] at hv
    obtain ⟨i, _, hi⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_, cover x y hp ⟨i, hi⟩, him⟩
  · rw [filter_eq_empty_iff.mpr ?_, card_empty]
    · exact Nat.zero_le _
    · rintro e he ⟨_, heq⟩
      have := ((mem_edges hM).mp he).1
      omega

/-- On an injective path the balance of its edge gives balance of the indices. -/
lemma block_bound (hM : 0 < M) {c : (Fin D → ℤ) → Fin 2}
    (hc : ∀ e ∈ edges D B M k, ∀ a : Fin 2, #e ≤ 16 * #{v ∈ e | c v = a})
    (hlo : B ≤ q) (hhi : q ≤ k) (x y : Fin D → ℝ) (hp : q = k ∨ nearPeriod M q y)
    (hinj : Function.Injective (gridPath M q x y)) (a : Fin 2) :
    q ≤ 16 * #{i : Fin q | c (gridPath M q x y i) = a} := by
  have hcard : #(univ.image (gridPath M q x y)) = q := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have he : univ.image (gridPath M q x y) ∈ edges D B M k := by
    rw [mem_edges hM, hcard]
    exact ⟨hlo, hhi, x, y, hp, rfl⟩
  have h := hc _ he a
  rw [hcard, filter_image, card_image_of_injective _ hinj] at h
  exact h

/-- Two visits to the same box give a near period equal to the time difference. -/
lemma near_of_eq {x y : Fin D → ℝ} {i j : Fin q} (hij : i.val < j.val)
    (h : gridPath M q x y i = gridPath M q x y j) :
    nearPeriod M (j.val - i.val) y := by
  intro t
  let u := x t + (i.val : ℝ) * y t
  let v := x t + (j.val : ℝ) * y t
  have he : ⌊(M : ℝ) * Int.fract v⌋ = ⌊(M : ℝ) * Int.fract u⌋ := congr_fun h.symm t
  refine ⟨⌊v⌋ - ⌊u⌋, ?_⟩
  calc
    _ = |Int.fract v - Int.fract u| * M := by
      rw [Nat.cast_sub hij.le, Int.cast_sub]
      congr 2
      unfold Int.fract u v
      ring
    _ = |(M : ℝ) * Int.fract v - (M : ℝ) * Int.fract u| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M), mul_comm]
    _ ≤ 1 := (Int.abs_sub_lt_one_of_floor_eq_floor he).le

lemma injective_of_min {y : Fin D → ℝ}
    (hmin : ∀ r : ℕ, 0 < r → r < q → ¬ nearPeriod M r y) (x : Fin D → ℝ) :
    Function.Injective (gridPath M q x y) := by
  have hne : ∀ i j : Fin q, i.val < j.val → gridPath M q x y i ≠ gridPath M q x y j := by
    intro i j hij he
    exact hmin _ (Nat.sub_pos_of_lt hij) ((Nat.sub_le _ _).trans_lt j.isLt) (near_of_eq hij he)
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (hne i j h he).elim
  · exact h
  · exact (hne j i h he.symm).elim

/-- Stop at the first positive near period, or at `k` if there is none sooner.
Unless the near period is short, this works for every starting point. -/
lemma find_length (hB : 1 ≤ B) (hk : B ≤ k) (M : ℕ) (y : Fin D → ℝ) :
    (∃ q : ℕ, B ≤ q ∧ q ≤ k ∧ (q = k ∨ nearPeriod M q y) ∧
      ∀ x, Function.Injective (gridPath M q x y)) ∨
    ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ nearPeriod M q y := by
  classical
  have hex : ∃ q : ℕ, 0 < q ∧ (q = k ∨ nearPeriod M q y) := ⟨k, hB.trans hk, Or.inl rfl⟩
  let q := Nat.find hex
  have hhi : q ≤ k := Nat.find_min' hex ⟨hB.trans hk, Or.inl rfl⟩
  obtain ⟨hq, hp⟩ := Nat.find_spec hex
  by_cases hlo : B ≤ q
  · refine Or.inl ⟨q, hlo, hhi, hp, injective_of_min ?_⟩
    intro r hr hrq h
    exact Nat.find_min hex hrq ⟨hr, Or.inr h⟩
  · exact Or.inr ⟨q, hq, by omega, hp.resolve_left (by omega)⟩

/-- Split the color count into a prefix and a path with shifted starting point. -/
lemma count_add (M m n : ℕ) (c : (Fin D → ℤ) → Fin 2) (x y : Fin D → ℝ) (a : Fin 2) :
    #{i : Fin (m+n) | c (gridPath M (m+n) x y i) = a} =
      #{i : Fin m | c (gridPath M m x y i) = a} +
      #{i : Fin n | c (gridPath M n (fun j => x j + (m : ℝ) * y j) y i) = a} := by
  rw [card_filter, card_filter, card_filter, Fin.sum_univ_add]
  simp only [gridPath, Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add, add_mul, add_assoc]
  rfl

/-- Peel off blocks of length `q` from the end. When the remaining prefix is
shorter than `q`, the last full block already covers at least half the indices. -/
lemma blocks_bound {c : (Fin D → ℤ) → Fin 2} {y : Fin D → ℝ} {a : Fin 2}
    (hq : 0 < q) (hk : q ≤ k)
    (h : ∀ x, q ≤ 16 * #{i : Fin q | c (gridPath M q x y i) = a}) (x : Fin D → ℝ) :
    k ≤ 32 * #{i : Fin k | c (gridPath M k x y i) = a} := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [count_add]
    have hlast := h (fun j => x j + (r : ℝ) * y j)
    by_cases hr : q ≤ r
    · have hfirst := ih r (by omega) hr
      omega
    · omega

end Macro

open Macro

/-- For large `n`, a coloring balances every length `K*n` path unless its
step has a near period bounded in terms of the dimension alone. -/
theorem macro_coloring (D : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ K : ℕ, 100000 * (D+1) ≤ K → ∀ᶠ n : ℕ in atTop,
      ∃ c : (Fin D → ℤ) → Fin 2, ∀ x y : Fin D → ℝ,
        (∀ a : Fin 2, K*n ≤ 32 * #{i : Fin (K*n) | c (gridPath (2^n) (K*n) x y i) = a}) ∨
          ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ nearPeriod (2^n) q y := by
  obtain ⟨B, hB, hbal⟩ := balanced_family D
  refine ⟨B, hB, ?_⟩
  intro K hK
  filter_upwards [hbal K hK, eventually_ge_atTop B] with n hn hnB
  have hk : B ≤ K*n := hnB.trans (Nat.le_mul_of_pos_left n (by omega))
  have hM : 0 < 2^n := by positivity
  have hsize : ∀ e ∈ edges D B (2^n) (K*n), B ≤ #e ∧ #e ≤ K*n := by
    intro e he
    obtain ⟨hlo, hhi, _⟩ := (mem_edges hM).mp he
    exact ⟨hlo, hhi⟩
  obtain ⟨c, hc⟩ := hn (Fin D → ℤ) _ hsize (degree_bound D B (K*n) n hB)
  refine ⟨c, fun x y => ?_⟩
  rcases find_length hB hk (2^n) y with ⟨q, hlo, hhi, hp, hinj⟩ | hs
  · left
    intro a
    exact blocks_bound (hB.trans hlo) hhi
      (fun z => block_bound hM hc hlo hhi z y hp (hinj z) a) x
  · exact Or.inr hs

end E138
