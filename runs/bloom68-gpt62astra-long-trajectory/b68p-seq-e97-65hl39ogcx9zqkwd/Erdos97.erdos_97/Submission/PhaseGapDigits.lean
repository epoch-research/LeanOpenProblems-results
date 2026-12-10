import Submission.PhaseBase

/-! Base-1024 separation for the leading angle register. Only the parity of a
register is used to recover the label; a register need not determine a state. -/

namespace Erdos97.Counter.PhaseGapData

private def reg (d : I → ℕ) : ℕ := ∑ j, d j * z j

private theorem pos_u : 0 < u := by unfold u; positivity

set_option exponentiation.threshold 400 in
/-- A uniform bound for every allowed digit vector, including the error in the bearing. -/
theorem angle_bound {p : Occ} (hp : HasDigits p) : |p.2| < 1 / 100 := by
  obtain ⟨d, hd, he⟩ := hp
  change |p.2 / u - (reg d : ℝ)| < 114 * err at he
  have hreg : reg d ≤ 2 ^ 80 := calc
    _ ≤ ∑ j : I, 57 * z j := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hd j).1
    _ ≤ _ := by decide
  have hb : (reg d : ℝ) ≤ 2 ^ 80 := by exact_mod_cast hreg
  have hc : (2 : ℝ)^80 + 114 * err < (1 / 100) / u := by norm_num [err, u]
  have h : |p.2 / u| < (1 / 100) / u := by
    rw [abs_lt] at he ⊢
    constructor <;> linarith only [he.1, he.2, hb, hc, Nat.cast_nonneg (α := ℝ) (reg d)]
  rwa [abs_div, abs_of_pos pos_u, div_lt_div_iff_of_pos_right pos_u] at h

/-- On either bank the digit support determines the label. Weak labels use
ordered endpoints, so equal two-element supports cannot represent different edges. -/
private theorem label_eq {a b : Label} (hs : rich a = rich b)
    (hd : ∀ j, digit a j = digit b j) : a = b := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      by_cases hij : i = j
      · rw [hij]
      · have h := hd i
        simp [digit, hij] at h
    | inr f => cases hs
  | inr e =>
    cases b with
    | inl j => cases hs
    | inr f =>
      have support (j : I) : (j = lo e ∨ j = hi e) ↔ (j = lo f ∨ j = hi f) := by
        have h := hd j
        by_cases he : j = lo e ∨ j = hi e <;> by_cases hf : j = lo f ∨ j = hi f <;>
          simp [digit, he, hf] at h ⊢
      have hl := (support (lo e)).mp (Or.inl rfl)
      have hu := (support (hi e)).mp (Or.inr rfl)
      have he : lo e < hi e := e.property
      have hf : lo f < hi f := f.property
      have hh : lo e = lo f ∧ hi e = hi f := by
        rcases hl with hl | hl <;> rcases hu with hu | hu <;> constructor <;> order
      exact congrArg Sum.inr (Subtype.ext (Prod.ext hh.1 hh.2))

private theorem last_diff {d f : I → ℕ} (hx : ∃ j, d j ≠ f j) :
    ∃ h, d h ≠ f h ∧ ∀ j, h < j → d j = f j := by
  let D := Finset.univ.filter (fun j => d j ≠ f j)
  obtain ⟨j, hj⟩ := hx
  have hD : D.Nonempty := ⟨j, by simpa [D] using hj⟩
  refine ⟨D.max' hD, (Finset.mem_filter.mp (D.max'_mem hD)).2, fun k hk => ?_⟩
  by_contra hn
  exact (not_le.mpr hk) (D.le_max' k (by simpa [D] using hn))

private def low (h : I) : ℕ := ∑ j : I, if j < h then z j else 0

private theorem low_geom : ∀ h : I, 1023 * low h ≤ z h := by decide

/-- At the first unequal place (reading downwards) the larger register gains
at least one unit of that place. Only lower places can count against the gain. -/
private theorem reg_gap {d f : I → ℕ} {h : I} (hd : ∀ j, d j ≤ 57)
    (hlt : d h < f h) (higher : ∀ j, h < j → d j = f j) :
    reg d + z h ≤ reg f + 57 * low h := calc
  _ = ∑ j : I, (d j * z j + if j = h then z h else 0) := by
    simp [reg, Finset.sum_add_distrib]
  _ ≤ ∑ j : I, (f j * z j + 57 * (if j < h then z j else 0)) := by
    apply Finset.sum_le_sum
    intro j _
    rcases lt_trichotomy j h with hj | rfl | hj
    · simp only [if_neg hj.ne, if_pos hj, add_zero]
      exact (Nat.mul_le_mul_right _ (hd j)).trans (Nat.le_add_left _ _)
    · simpa [Nat.succ_mul] using Nat.mul_le_mul_right (z j) hlt
    · simp [hj.ne', not_lt.mpr hj.le, higher j hj]
  _ = _ := by simp [reg, low, Finset.sum_add_distrib, Finset.mul_sum]

private theorem ordered_gap {x y : ℝ} {d f : I → ℕ} {h : I}
    (hd : ∀ j, d j ≤ 57) (hlt : d h < f h) (higher : ∀ j, h < j → d j = f j)
    (hx : |x - (reg d : ℝ)| < 114 * err) (hy : |y - (reg f : ℝ)| < 114 * err) :
    94 / 100 * (z h : ℝ) < y - x := by
  have hreg : (reg d : ℝ) + z h ≤ reg f + 57 * (low h : ℝ) := by
    exact_mod_cast reg_gap hd hlt higher
  have hg : 1023 * (low h : ℝ) ≤ z h := by exact_mod_cast low_geom h
  have hmain : (1 - 57 / 1023) * (z h : ℝ) ≤ (reg f : ℝ) - reg d := by
    linarith only [hreg, hg]
  have hz : (1 : ℝ) ≤ z h := by exact_mod_cast Nat.one_le_pow h.val 1024 (by decide)
  have he : 228 * err < 1 / 1000 := by norm_num [err]
  linarith only [hmain, (abs_lt.mp hx).2, (abs_lt.mp hy).1, he, hz]

/-- A witness place `h` simultaneously controls angular separation and bounds
all changes of the active support. Equal higher digits have equal parity. -/
theorem separation_index {p q : Occ} (hp : HasDigits p) (hq : HasDigits q)
    (hside : rich p.1 = rich q.1) (hlabel : p.1 ≠ q.1) :
    ∃ h : I, (∀ j, h < j → digit p.1 j = digit q.1 j) ∧
      94 / 100 * (u * (z h : ℝ)) < |q.2 - p.2| := by
  obtain ⟨d, hd, he⟩ := hp
  obtain ⟨f, hf, he'⟩ := hq
  have hx : ∃ j, d j ≠ f j := by
    by_contra! hall
    apply hlabel (label_eq hside ?_)
    intro j
    rw [← (hd j).2, ← (hf j).2, hall j]
  obtain ⟨h, hh, higher⟩ := last_diff hx
  refine ⟨h, fun j hj => ?_, ?_⟩
  · rw [← (hd j).2, ← (hf j).2, higher j hj]
  · have hsep : 94 / 100 * (z h : ℝ) < |q.2 / u - p.2 / u| := by
      rcases lt_or_gt_of_ne hh with hlt | hlt
      · exact (ordered_gap (fun j => (hd j).1) hlt higher he he').trans_le (le_abs_self _)
      · rw [abs_sub_comm]
        exact (ordered_gap (fun j => (hf j).1) hlt (fun j hj => (higher j hj).symm) he' he).trans_le
          (le_abs_self _)
    rw [← sub_div, abs_div, abs_of_pos pos_u, lt_div_iff₀ pos_u] at hsep
    linarith only [hsep]

end Erdos97.Counter.PhaseGapData
