import Submission.AllocateSlots

/-! Count endpoint demands, charge rod weights, and bound the number of heavy vertices. -/

namespace EG

open Finset
open scoped Classical

namespace Allocation

private theorem tip_arc {p : Rod} {x : ℕ} (hx : x ∈ p.tips) : (x, p.b) ∈ p.arcs := by
  simp only [Rod.tips, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [Rod.arcs]

/-- For a fixed endpoint, different rods use demands to different heads. -/
theorem loadAt_le_outN {P : Finset Rod} {A : Arcs} (valid : ∀ p ∈ P, p.arcs ⊆ A)
    (fresh : (P : Set Rod).PairwiseDisjoint Rod.arcs) (x : ℕ) :
    loadAt P x ≤ (outN A x).card := by
  let S := P.filter (fun p => x ∈ p.tips)
  have arc {p} (hp : p ∈ S) : (x, p.b) ∈ p.arcs := tip_arc (mem_filter.mp hp).2
  apply card_le_card_of_injOn (s := S) Rod.b
  · intro p hp
    exact mem_image.mpr ⟨(x, p.b), mem_filter.mpr ⟨valid p (mem_filter.mp hp).1 (arc hp), rfl⟩, rfl⟩
  · intro p hp q hq he
    exact fresh.elim_finset (mem_filter.mp hp).1 (mem_filter.mp hq).1 (x, p.b)
      (arc hp) (by rw [he]; exact arc hq)

private def chargedTail (d : ℕ → ℕ) (p : Rod) : ℕ := if d p.a ≤ d p.c then p.a else p.c

private theorem charged_mem (d : ℕ → ℕ) (p : Rod) : chargedTail d p ∈ p.tips := by
  by_cases h : d p.a ≤ d p.c <;> simp [chargedTail, h, Rod.tips]

private theorem charged_level (d : ℕ → ℕ) (p : Rod) : d (chargedTail d p) = p.level d := by
  by_cases h : d p.a ≤ d p.c
  · simp [chargedTail, h, Rod.level]
  · simp [chargedTail, h, Rod.level, min_eq_right (le_of_not_ge h)]

variable {V : Finset ℕ} {E : Edges} {t : Targets V E} {P : Finset Rod}

/-- Charge each rod to its tip of smaller parameter (to `a` on a tie). Each tail then
pays at most `1/8`, since each of its charges consumes a different outgoing demand. -/
theorem weight_bound (valid : ∀ p ∈ P, p.arcs ⊆ t.A)
    (fresh : (P : Set Rod).PairwiseDisjoint Rod.arcs) :
    (∑ p ∈ P, 1 / (p.level t.d : ℝ)) ≤ (t.T.card : ℝ) / 8 := by
  let tail := chargedTail t.d
  have ht (p : Rod) (hp : p ∈ P) : tail p ∈ t.T :=
    (t.ori.1 (tail p) p.b (valid p hp (tip_arc (charged_mem t.d p)))).1
  calc
    (∑ p ∈ P, 1 / (p.level t.d : ℝ)) = ∑ p ∈ P, 1 / (t.d (tail p) : ℝ) := by
      simp only [tail, charged_level]
    _ = ∑ x ∈ t.T, ∑ _p ∈ P with tail _p = x, 1 / (t.d x : ℝ) :=
      (sum_fiberwise_of_maps_to' ht (fun x => (1 : ℝ) / t.d x)).symm
    _ ≤ ∑ _x ∈ t.T, (1 / 8 : ℝ) := by
      apply sum_le_sum
      intro x hx
      let C := P.filter fun p => tail p = x
      have sub : C ⊆ P.filter (fun p => x ∈ p.tips) := by
        intro p hp
        obtain ⟨hP, he⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hP, he ▸ charged_mem t.d p⟩
      have hc : C.card ≤ (outN t.A x).card := (card_le_card sub).trans (loadAt_le_outN valid fresh x)
      have hl := (Nat.mul_le_mul_left 8 hc).trans (t.load x hx)
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]
      change (C.card : ℝ) / (t.d x : ℝ) ≤ 1 / 8
      rcases Nat.eq_zero_or_pos (t.d x) with h0 | hpos
      · simp [h0]
      · apply (div_le_div_iff₀ (by exact_mod_cast hpos) (by norm_num)).mpr
        simpa [mul_comm] using (show (8 : ℝ) * C.card ≤ t.d x by exact_mod_cast hl)
    _ = (t.T.card : ℝ) / 8 := by rw [sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]

/-- Count the weights carried by the marked vertices in the opposite order.
Each rod contributes to at most three marks. -/
theorem heavy_card_le (P : Finset Rod) (d : ℕ → ℕ) (B : Finset ℕ)
    (heavy : ∀ x ∈ B, 1 ≤ incidentWeight P d x) :
    (B.card : ℝ) ≤ 3 * ∑ p ∈ P, 1 / (p.level d : ℝ) := calc
  (B.card : ℝ) = ∑ _x ∈ B, (1 : ℝ) := by simp
  _ ≤ ∑ x ∈ B, incidentWeight P d x := sum_le_sum heavy
  _ = ∑ p ∈ P, ∑ x ∈ B with x ∈ p.verts, 1 / (p.level d : ℝ) := by
    simp only [incidentWeight, sum_filter]
    exact sum_comm
  _ ≤ ∑ p ∈ P, 3 * (1 / (p.level d : ℝ)) := by
    apply sum_le_sum
    intro p _
    have sub : (B.filter fun x => x ∈ p.verts) ⊆ p.verts := fun _ h => (mem_filter.mp h).2
    have hc := (card_le_card sub).trans (show p.verts.card ≤ 3 from card_le_three)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  _ = _ := (mul_sum ..).symm

/-- Removing all heavy targets retains at least five eighths of `T`. -/
theorem light_part (valid : ∀ p ∈ P, p.arcs ⊆ t.A)
    (fresh : (P : Set Rod).PairwiseDisjoint Rod.arcs) :
    ∃ R ⊆ t.T, 5 * t.T.card ≤ 8 * R.card ∧ ∀ x ∈ R, incidentWeight P t.d x < 1 := by
  classical
  let B := t.T.filter fun x => 1 ≤ incidentWeight P t.d x
  have hb := heavy_card_le P t.d B fun _ hx => (mem_filter.mp hx).2
  have hw := weight_bound valid fresh
  have h : (8 : ℝ) * B.card ≤ 3 * t.T.card := by linarith
  have hn : 8 * B.card ≤ 3 * t.T.card := by exact_mod_cast h
  have sub : B ⊆ t.T := filter_subset ..
  have hs := card_sdiff_add_card_eq_card sub
  refine ⟨t.T \ B, sdiff_subset, by omega, ?_⟩
  intro x hx
  obtain ⟨hT, hout⟩ := mem_sdiff.mp hx
  exact lt_of_not_ge fun hge => hout (mem_filter.mpr ⟨hT, hge⟩)

end Allocation

variable {V : Finset ℕ} {E : Edges} {t : Targets V E}

/-- Reusable endpoint budget for any placement, independently of its particular slots. -/
theorem Placed.loadAt_le_outN (z : Placed t) (x : ℕ) : loadAt z.P x ≤ (outN t.A x).card :=
  Allocation.loadAt_le_outN (fun p hp => (z.valid p hp).1) z.fresh x

/-- Total reciprocal-level weight of any placement. -/
theorem Placed.weight_bound (z : Placed t) :
    (∑ p ∈ z.P, 1 / (p.level t.d : ℝ)) ≤ (t.T.card : ℝ) / 8 :=
  Allocation.weight_bound (fun p hp => (z.valid p hp).1) z.fresh

end EG
