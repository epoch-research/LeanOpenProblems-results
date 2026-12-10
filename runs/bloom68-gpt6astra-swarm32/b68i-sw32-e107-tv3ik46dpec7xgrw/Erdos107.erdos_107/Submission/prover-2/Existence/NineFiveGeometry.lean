import Submission.Existence.NineFiveDefs

/-!
# Geometric certificates for the nine-to-five theorem

Increasing first coordinates force every four-packet to have at most one
sign change. The eight five-patterns have explicit positively oriented cyclic
orders and hence are convex independent.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107.Existence.NineFive

private theorem weighted_signs (a b c u v w : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hid : w * b = u * a + v * c) :
    ((0 < a) ∨ ¬(0 < b) ∨ (0 < c)) ∧
    (¬(0 < a) ∨ (0 < b) ∨ ¬(0 < c)) := by
  constructor
  · by_cases ha : 0 < a
    · exact Or.inl ha
    by_cases hc : 0 < c
    · exact Or.inr (Or.inr hc)
    right; left
    intro hb
    have hpos := mul_pos hw hb
    have hneg := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu) (le_of_not_gt ha))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv) (le_of_not_gt hc))
    linarith
  · by_cases ha : 0 < a
    · by_cases hc : 0 < c
      · right; left
        apply (mul_pos_iff_of_pos_left hw).mp
        rw [hid]
        exact add_pos (mul_pos hu ha) (mul_pos hv hc)
      · exact Or.inr (Or.inr hc)
    · exact Or.inl ha

/-- All eight alternating-subsequence exclusions for an x-increasing quartet.
No noncollinearity hypothesis is needed for these weak sign constraints. -/
theorem packet_of_increasing_x (a b c d : ℝ²)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0) :
    packet (0 < orient a b c) (0 < orient a b d)
      (0 < orient a c d) (0 < orient b c d) := by
  have hac := lt_trans hab hbc
  have hbd := lt_trans hbc hcd
  have had := lt_trans hac hcd
  have h₁ : (c 0 - a 0) * orient a b d =
      (d 0 - a 0) * orient a b c + (b 0 - a 0) * orient a c d := by
    dsimp [orient]; ring
  have h₂ : (c 0 - b 0) * orient a b d =
      (d 0 - b 0) * orient a b c + (b 0 - a 0) * orient b c d := by
    dsimp [orient]; ring
  have h₃ : (c 0 - b 0) * orient a c d =
      (d 0 - c 0) * orient a b c + (c 0 - a 0) * orient b c d := by
    dsimp [orient]; ring
  have h₄ : (d 0 - b 0) * orient a c d =
      (d 0 - c 0) * orient a b d + (d 0 - a 0) * orient b c d := by
    dsimp [orient]; ring
  have t₁ := weighted_signs _ _ _ _ _ _
    (sub_pos.mpr had) (sub_pos.mpr hab) (sub_pos.mpr hac) h₁
  have t₂ := weighted_signs _ _ _ _ _ _
    (sub_pos.mpr hbd) (sub_pos.mpr hab) (sub_pos.mpr hbc) h₂
  have t₃ := weighted_signs _ _ _ _ _ _
    (sub_pos.mpr hcd) (sub_pos.mpr hac) (sub_pos.mpr hbc) h₃
  have t₄ := weighted_signs _ _ _ _ _ _
    (sub_pos.mpr hcd) (sub_pos.mpr had) (sub_pos.mpr hbd) h₄
  exact ⟨t₁.1, t₁.2, t₂.1, t₂.2, t₃.1, t₃.2, t₄.1, t₄.2⟩

private theorem orient_perm021 (a b c : ℝ²) :
    orient a c b = -orient a b c := by
  dsimp [orient]; ring

private theorem orient_perm102 (a b c : ℝ²) :
    orient b a c = -orient a b c := by
  dsimp [orient]; ring

private theorem orient_perm120 (a b c : ℝ²) :
    orient b c a = orient a b c := by
  dsimp [orient]; ring

private theorem orient_perm201 (a b c : ℝ²) :
    orient c a b = orient a b c := by
  dsimp [orient]; ring

private theorem orient_perm210 (a b c : ℝ²) :
    orient c b a = -orient a b c := by
  dsimp [orient]; ring

private theorem convexIndep_five_of_positive (p : Fin 5 → ℝ²)
    (hp : Function.Injective p)
    (h : 0 < orient (p 0) (p 1) (p 2) ∧
      0 < orient (p 0) (p 1) (p 3) ∧
      0 < orient (p 0) (p 1) (p 4) ∧
      0 < orient (p 0) (p 2) (p 3) ∧
      0 < orient (p 0) (p 2) (p 4) ∧
      0 < orient (p 0) (p 3) (p 4) ∧
      0 < orient (p 1) (p 2) (p 3) ∧
      0 < orient (p 1) (p 2) (p 4) ∧
      0 < orient (p 1) (p 3) (p 4) ∧
      0 < orient (p 2) (p 3) (p 4)) :
    ConvexIndep (Set.range p) := by
  apply convexIndep_range_of_orient_pos (by decide) p hp
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Each of the eight five-patterns gives an explicit cyclic ordering.
The nonzero orientations convert negative sign tests to strict negative areas. -/
theorem convexIndep_of_fivePattern (p : Fin 5 → ℝ²)
    (hp : Function.Injective p)
    (hn : ∀ i j k : Fin 5, i < j → j < k → orient (p i) (p j) (p k) ≠ 0)
    (h : fivePattern
      (0 < orient (p 0) (p 1) (p 2))
      (0 < orient (p 0) (p 1) (p 3))
      (0 < orient (p 0) (p 1) (p 4))
      (0 < orient (p 0) (p 2) (p 3))
      (0 < orient (p 0) (p 2) (p 4))
      (0 < orient (p 0) (p 3) (p 4))
      (0 < orient (p 1) (p 2) (p 3))
      (0 < orient (p 1) (p 2) (p 4))
      (0 < orient (p 1) (p 3) (p 4))
      (0 < orient (p 2) (p 3) (p 4))) :
    ConvexIndep (Set.range p) := by
  rcases h with h | h | h | h | h | h | h | h
  · rcases h with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    have h012 : orient (p 0) (p 1) (p 2) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h012) (hn 0 1 2 (by decide) (by decide))
    have h013 : orient (p 0) (p 1) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h013) (hn 0 1 3 (by decide) (by decide))
    have h014 : orient (p 0) (p 1) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h014) (hn 0 1 4 (by decide) (by decide))
    have h023 : orient (p 0) (p 2) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h023) (hn 0 2 3 (by decide) (by decide))
    have h024 : orient (p 0) (p 2) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h024) (hn 0 2 4 (by decide) (by decide))
    have h034 : orient (p 0) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h034) (hn 0 3 4 (by decide) (by decide))
    have h123 : orient (p 1) (p 2) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h123) (hn 1 2 3 (by decide) (by decide))
    have h124 : orient (p 1) (p 2) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h124) (hn 1 2 4 (by decide) (by decide))
    have h134 : orient (p 1) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h134) (hn 1 3 4 (by decide) (by decide))
    have h234 : orient (p 2) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h234) (hn 2 3 4 (by decide) (by decide))
    let e : Fin 5 → Fin 5 := ![0, 4, 3, 2, 1]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_five_of_positive (p ∘ e) (hp.comp (by decide))
    change 0 < orient (p 0) (p 4) (p 3) ∧
      0 < orient (p 0) (p 4) (p 2) ∧
      0 < orient (p 0) (p 4) (p 1) ∧
      0 < orient (p 0) (p 3) (p 2) ∧
      0 < orient (p 0) (p 3) (p 1) ∧
      0 < orient (p 0) (p 2) (p 1) ∧
      0 < orient (p 4) (p 3) (p 2) ∧
      0 < orient (p 4) (p 3) (p 1) ∧
      0 < orient (p 4) (p 2) (p 1) ∧
      0 < orient (p 3) (p 2) (p 1)
    exact ⟨(by rw [orient_perm021]; exact (neg_pos.mpr h034)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h024)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h014)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h023)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h013)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h012)),
      (by rw [orient_perm210]; exact (neg_pos.mpr h234)),
      (by rw [orient_perm210]; exact (neg_pos.mpr h134)),
      (by rw [orient_perm210]; exact (neg_pos.mpr h124)),
      (by rw [orient_perm210]; exact (neg_pos.mpr h123))⟩
  · rcases h with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    have h012 : orient (p 0) (p 1) (p 2) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h012) (hn 0 1 2 (by decide) (by decide))
    have h013 : orient (p 0) (p 1) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h013) (hn 0 1 3 (by decide) (by decide))
    have h014 : orient (p 0) (p 1) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h014) (hn 0 1 4 (by decide) (by decide))
    have h023 : orient (p 0) (p 2) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h023) (hn 0 2 3 (by decide) (by decide))
    have h024 : orient (p 0) (p 2) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h024) (hn 0 2 4 (by decide) (by decide))
    have h123 : orient (p 1) (p 2) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h123) (hn 1 2 3 (by decide) (by decide))
    have h124 : orient (p 1) (p 2) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h124) (hn 1 2 4 (by decide) (by decide))
    let e : Fin 5 → Fin 5 := ![0, 3, 4, 2, 1]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_five_of_positive (p ∘ e) (hp.comp (by decide))
    change 0 < orient (p 0) (p 3) (p 4) ∧
      0 < orient (p 0) (p 3) (p 2) ∧
      0 < orient (p 0) (p 3) (p 1) ∧
      0 < orient (p 0) (p 4) (p 2) ∧
      0 < orient (p 0) (p 4) (p 1) ∧
      0 < orient (p 0) (p 2) (p 1) ∧
      0 < orient (p 3) (p 4) (p 2) ∧
      0 < orient (p 3) (p 4) (p 1) ∧
      0 < orient (p 3) (p 2) (p 1) ∧
      0 < orient (p 4) (p 2) (p 1)
    exact ⟨h034,
      (by rw [orient_perm021]; exact (neg_pos.mpr h023)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h013)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h024)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h014)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h012)),
      (by rw [orient_perm120]; exact h234),
      (by rw [orient_perm120]; exact h134),
      (by rw [orient_perm210]; exact (neg_pos.mpr h123)),
      (by rw [orient_perm210]; exact (neg_pos.mpr h124))⟩
  · rcases h with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    have h012 : orient (p 0) (p 1) (p 2) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h012) (hn 0 1 2 (by decide) (by decide))
    have h013 : orient (p 0) (p 1) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h013) (hn 0 1 3 (by decide) (by decide))
    have h014 : orient (p 0) (p 1) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h014) (hn 0 1 4 (by decide) (by decide))
    have h034 : orient (p 0) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h034) (hn 0 3 4 (by decide) (by decide))
    have h134 : orient (p 1) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h134) (hn 1 3 4 (by decide) (by decide))
    have h234 : orient (p 2) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h234) (hn 2 3 4 (by decide) (by decide))
    let e : Fin 5 → Fin 5 := ![0, 2, 4, 3, 1]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_five_of_positive (p ∘ e) (hp.comp (by decide))
    change 0 < orient (p 0) (p 2) (p 4) ∧
      0 < orient (p 0) (p 2) (p 3) ∧
      0 < orient (p 0) (p 2) (p 1) ∧
      0 < orient (p 0) (p 4) (p 3) ∧
      0 < orient (p 0) (p 4) (p 1) ∧
      0 < orient (p 0) (p 3) (p 1) ∧
      0 < orient (p 2) (p 4) (p 3) ∧
      0 < orient (p 2) (p 4) (p 1) ∧
      0 < orient (p 2) (p 3) (p 1) ∧
      0 < orient (p 4) (p 3) (p 1)
    exact ⟨h024,
      h023,
      (by rw [orient_perm021]; exact (neg_pos.mpr h012)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h034)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h014)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h013)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h234)),
      (by rw [orient_perm120]; exact h124),
      (by rw [orient_perm120]; exact h123),
      (by rw [orient_perm210]; exact (neg_pos.mpr h134))⟩
  · rcases h with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    have h012 : orient (p 0) (p 1) (p 2) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h012) (hn 0 1 2 (by decide) (by decide))
    have h013 : orient (p 0) (p 1) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h013) (hn 0 1 3 (by decide) (by decide))
    have h014 : orient (p 0) (p 1) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h014) (hn 0 1 4 (by decide) (by decide))
    let e : Fin 5 → Fin 5 := ![0, 2, 3, 4, 1]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_five_of_positive (p ∘ e) (hp.comp (by decide))
    change 0 < orient (p 0) (p 2) (p 3) ∧
      0 < orient (p 0) (p 2) (p 4) ∧
      0 < orient (p 0) (p 2) (p 1) ∧
      0 < orient (p 0) (p 3) (p 4) ∧
      0 < orient (p 0) (p 3) (p 1) ∧
      0 < orient (p 0) (p 4) (p 1) ∧
      0 < orient (p 2) (p 3) (p 4) ∧
      0 < orient (p 2) (p 3) (p 1) ∧
      0 < orient (p 2) (p 4) (p 1) ∧
      0 < orient (p 3) (p 4) (p 1)
    exact ⟨h023,
      h024,
      (by rw [orient_perm021]; exact (neg_pos.mpr h012)),
      h034,
      (by rw [orient_perm021]; exact (neg_pos.mpr h013)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h014)),
      h234,
      (by rw [orient_perm120]; exact h123),
      (by rw [orient_perm120]; exact h124),
      (by rw [orient_perm120]; exact h134)⟩
  · rcases h with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    have h023 : orient (p 0) (p 2) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h023) (hn 0 2 3 (by decide) (by decide))
    have h024 : orient (p 0) (p 2) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h024) (hn 0 2 4 (by decide) (by decide))
    have h034 : orient (p 0) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h034) (hn 0 3 4 (by decide) (by decide))
    have h123 : orient (p 1) (p 2) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h123) (hn 1 2 3 (by decide) (by decide))
    have h124 : orient (p 1) (p 2) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h124) (hn 1 2 4 (by decide) (by decide))
    have h134 : orient (p 1) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h134) (hn 1 3 4 (by decide) (by decide))
    have h234 : orient (p 2) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h234) (hn 2 3 4 (by decide) (by decide))
    let e : Fin 5 → Fin 5 := ![0, 1, 4, 3, 2]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_five_of_positive (p ∘ e) (hp.comp (by decide))
    change 0 < orient (p 0) (p 1) (p 4) ∧
      0 < orient (p 0) (p 1) (p 3) ∧
      0 < orient (p 0) (p 1) (p 2) ∧
      0 < orient (p 0) (p 4) (p 3) ∧
      0 < orient (p 0) (p 4) (p 2) ∧
      0 < orient (p 0) (p 3) (p 2) ∧
      0 < orient (p 1) (p 4) (p 3) ∧
      0 < orient (p 1) (p 4) (p 2) ∧
      0 < orient (p 1) (p 3) (p 2) ∧
      0 < orient (p 4) (p 3) (p 2)
    exact ⟨h014,
      h013,
      h012,
      (by rw [orient_perm021]; exact (neg_pos.mpr h034)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h024)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h023)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h134)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h124)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h123)),
      (by rw [orient_perm210]; exact (neg_pos.mpr h234))⟩
  · rcases h with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    have h023 : orient (p 0) (p 2) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h023) (hn 0 2 3 (by decide) (by decide))
    have h024 : orient (p 0) (p 2) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h024) (hn 0 2 4 (by decide) (by decide))
    have h123 : orient (p 1) (p 2) (p 3) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h123) (hn 1 2 3 (by decide) (by decide))
    have h124 : orient (p 1) (p 2) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h124) (hn 1 2 4 (by decide) (by decide))
    let e : Fin 5 → Fin 5 := ![0, 1, 3, 4, 2]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_five_of_positive (p ∘ e) (hp.comp (by decide))
    change 0 < orient (p 0) (p 1) (p 3) ∧
      0 < orient (p 0) (p 1) (p 4) ∧
      0 < orient (p 0) (p 1) (p 2) ∧
      0 < orient (p 0) (p 3) (p 4) ∧
      0 < orient (p 0) (p 3) (p 2) ∧
      0 < orient (p 0) (p 4) (p 2) ∧
      0 < orient (p 1) (p 3) (p 4) ∧
      0 < orient (p 1) (p 3) (p 2) ∧
      0 < orient (p 1) (p 4) (p 2) ∧
      0 < orient (p 3) (p 4) (p 2)
    exact ⟨h013,
      h014,
      h012,
      h034,
      (by rw [orient_perm021]; exact (neg_pos.mpr h023)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h024)),
      h134,
      (by rw [orient_perm021]; exact (neg_pos.mpr h123)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h124)),
      (by rw [orient_perm120]; exact h234)⟩
  · rcases h with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    have h034 : orient (p 0) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h034) (hn 0 3 4 (by decide) (by decide))
    have h134 : orient (p 1) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h134) (hn 1 3 4 (by decide) (by decide))
    have h234 : orient (p 2) (p 3) (p 4) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h234) (hn 2 3 4 (by decide) (by decide))
    let e : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_five_of_positive (p ∘ e) (hp.comp (by decide))
    change 0 < orient (p 0) (p 1) (p 2) ∧
      0 < orient (p 0) (p 1) (p 4) ∧
      0 < orient (p 0) (p 1) (p 3) ∧
      0 < orient (p 0) (p 2) (p 4) ∧
      0 < orient (p 0) (p 2) (p 3) ∧
      0 < orient (p 0) (p 4) (p 3) ∧
      0 < orient (p 1) (p 2) (p 4) ∧
      0 < orient (p 1) (p 2) (p 3) ∧
      0 < orient (p 1) (p 4) (p 3) ∧
      0 < orient (p 2) (p 4) (p 3)
    exact ⟨h012,
      h014,
      h013,
      h024,
      h023,
      (by rw [orient_perm021]; exact (neg_pos.mpr h034)),
      h124,
      h123,
      (by rw [orient_perm021]; exact (neg_pos.mpr h134)),
      (by rw [orient_perm021]; exact (neg_pos.mpr h234))⟩
  · rcases h with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    let e : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_five_of_positive (p ∘ e) (hp.comp (by decide))
    change 0 < orient (p 0) (p 1) (p 2) ∧
      0 < orient (p 0) (p 1) (p 3) ∧
      0 < orient (p 0) (p 1) (p 4) ∧
      0 < orient (p 0) (p 2) (p 3) ∧
      0 < orient (p 0) (p 2) (p 4) ∧
      0 < orient (p 0) (p 3) (p 4) ∧
      0 < orient (p 1) (p 2) (p 3) ∧
      0 < orient (p 1) (p 2) (p 4) ∧
      0 < orient (p 1) (p 3) (p 4) ∧
      0 < orient (p 2) (p 3) (p 4)
    exact ⟨h012,
      h013,
      h014,
      h023,
      h024,
      h034,
      h123,
      h124,
      h134,
      h234⟩

end Erdos107.Existence.NineFive
