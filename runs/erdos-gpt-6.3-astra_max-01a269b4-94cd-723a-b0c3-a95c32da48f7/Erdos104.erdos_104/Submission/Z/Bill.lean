import Submission.Z.Plane

noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology Finset

/-- Select one point at each time while keeping every individual cost bounded. -/
lemma select_paid {α : Type} [Nonempty α] {t : T.Time} (s : ℕ → Finset α) (w : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) {δ : ℝ} (hd : 0 < δ) (hs : ∀ᶠ i in t.U, δ*w i ≤ (s i).card)
    (f : ℕ → ℕ → α → ℝ)
    (hf : ∀ j, ∃ B, ∀ᶠ i in t.U, ∑ x ∈ s i, |f j i x| ≤ B*w i) :
    ∃ x : ℕ → α, (∀ᶠ i in t.U, x i ∈ s i) ∧ ∀ j, Bd t (fun i => f j i (x i)) := by
  classical
  choose B hB using hf
  let a (j : ℕ) := (1 / 2 : ℝ)^j / max 1 (B j)
  have hm (j : ℕ) : 0 < max 1 (B j) := zero_lt_one.trans_le (le_max_left _ _)
  have ha (j : ℕ) : 0 < a j := div_pos (by positivity) (hm j)
  -- Each charge respects its allowance at every time, even off its eventual set.
  let g (j i : ℕ) (x : α) :=
    if (∑ y ∈ s i, |f j i y|) ≤ B j * w i then a j * |f j i x| else 0
  have hg (j i : ℕ) (x : α) : 0 ≤ g j i x := by
    unfold g
    split
    · exact mul_nonneg (ha j).le (abs_nonneg _)
    · exact le_rfl
  have budget (j i : ℕ) : (∑ x ∈ s i, g j i x) ≤ (1 / 2 : ℝ)^j * w i := by
    by_cases h : (∑ x ∈ s i, |f j i x|) ≤ B j * w i
    · simp only [g, if_pos h, ← mul_sum]
      calc
        _ ≤ a j * (max 1 (B j) * w i) := mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw i).le)) (ha j).le
        _ = _ := by rw [← mul_assoc, show a j * max 1 (B j) = _ from
          div_mul_cancel₀ ((1 / 2 : ℝ)^j) (hm j).ne']
    · simp only [g, if_neg h, sum_const_zero]
      exact mul_nonneg (by positivity) (hw i).le
  let G (i : ℕ) (x : α) := ∑ j ∈ range (i+1), g j i x
  have pick : ∀ᶠ i in t.U, ∃ x ∈ s i, G i x ≤ 2 / δ := by
    filter_upwards [hs] with i hi
    have hne : (s i).Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hd (hw i)).trans_le hi)
    refine exists_le_of_sum_le (f := G i) (g := fun _ => 2 / δ) hne ?_
    unfold G
    rw [sum_comm, sum_const, nsmul_eq_mul]
    calc
      _ ≤ ∑ j ∈ range (i+1), (1 / 2 : ℝ)^j * w i := sum_le_sum fun j _ => budget j i
      _ ≤ 2 * w i := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (hw i).le
      _ = δ * w i * (2 / δ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)
  obtain ⟨x,hx⟩ := T.Time.choose pick
  refine ⟨x, hx.mono fun _ h => h.1, fun j => ⟨(2 / δ) / a j, ?_⟩⟩
  -- For fixed j the charge is eventually both present and uncut.
  filter_upwards [hx, hB j, (eventually_ge_atTop j).filter_mono t.top] with i hi hb hji
  rw [Real.norm_eq_abs, le_div_iff₀' (ha j)]
  have hle : g j i (x i) ≤ G i (x i) := single_le_sum (f := fun k => g k i (x i))
    (fun k _ => hg k i (x i)) (mem_range.mpr (Nat.lt_succ_of_le hji))
  simpa only [g, if_pos hb] using hle.trans hi.2

end Erdos104.Z
