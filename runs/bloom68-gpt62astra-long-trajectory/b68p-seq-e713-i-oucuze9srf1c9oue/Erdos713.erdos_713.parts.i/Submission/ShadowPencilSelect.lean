import Submission.ShadowPencilFrame

/-! # Finite capacity test for selection of a chart pencil

Up to the two explicit loss terms, `|P|⁴` successful tests have to fit in
`|L| D⁶` slots. This single comparison selects a frame with a small combined
hole-and-switch cost, not different frames for the two estimates.
-/

namespace Shadow713.Pencil

open Finset Detour713
open scoped Classical
noncomputable section

variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop} {D : ℕ}

theorem hits_cover (hp : ∀ p, degree I p ≤ D) (hl : ∀ l, degree (dual I) l ≤ D) :
    Fintype.card P ^ 4 ≤ (∑ f : Frame I, (hits (board hp f).table).card) + failures I + discard I D :=
  (clean_count hp hl).trans (Nat.add_le_add_right (Nat.add_le_add_right (clean_le_total_hits hp) _) _)

/-- Deterministic finite table selection for arbitrary two-sorted incidence. -/
theorem select_table (hp : ∀ p, degree I p ≤ D) (hl : ∀ l, degree (dual I) l ≤ D)
    {ε : ℝ} (he : ε ≤ 2)
    (hmass : (1-ε/2) * (Fintype.card L : ℝ) * (D : ℝ)^6 + failures I + discard I D < (Fintype.card P : ℝ)^4) :
    ∃ f : Frame I, let T := (board hp f).table
      (T.error : ℝ) + D*T.holes ≤ ε*(D : ℝ)^3 := by
  let T (f : Frame I) := (board hp f).table
  by_contra! hn
  have bound (f : Frame I) : ((hits (T f)).card : ℝ) ≤ (1-ε/2)*(D:ℝ)^3 := by
    have hc : ((T f).error : ℝ) + D*(T f).holes + 2*(hits (T f)).card ≤ 2*(D:ℝ)^3 := by
      exact_mod_cast cost_of_hits (T f)
    have hf : ε*(D:ℝ)^3 < (T f).error + (D : ℝ)*(T f).holes := lt_of_not_ge (hn f)
    linarith only [hc, hf]
  have hF : (Fintype.card (Frame I) : ℝ) ≤ (Fintype.card L : ℝ)*(D:ℝ)^3 := by exact_mod_cast card_frame_le hl
  have hx : 0 ≤ (1-ε/2)*(D:ℝ)^3 := mul_nonneg (by linarith only [he]) (by positivity)
  have htotal : (∑ f : Frame I, ((hits (T f)).card : ℝ)) ≤ (1-ε/2)*(Fintype.card L : ℝ)*(D:ℝ)^6 := by
    calc
      _ ≤ ∑ _f : Frame I, (1-ε/2)*(D:ℝ)^3 := sum_le_sum fun f _ ↦ bound f
      _ = (Fintype.card (Frame I) : ℝ)*((1-ε/2)*(D:ℝ)^3) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hF hx).trans_eq (by ring)
  have hcover : (Fintype.card P : ℝ)^4 ≤ (∑ f : Frame I, ((hits (T f)).card : ℝ)) + failures I + discard I D := by
    exact_mod_cast hits_cover hp hl
  linarith only [hcover, htotal, hmass]

end
end Shadow713.Pencil
