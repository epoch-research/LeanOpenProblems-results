import Submission.RunWorld
import Submission.RunBudgets
import Submission.WorldBranch

/-! # Uniform caps for scheduled frame pairs

Only common active slots can branch. The run bounds the trimmed row at **every** slot,
including preliminary slots, so the shorter of the two windows controls the weight.
At a bounded target, a nonzero weight itself bounds both eras; membership in a finite
frame universe is used only for validity, not as a bound on the era by the target's site.
-/

namespace Erdos66.RunFrames
open Filter Window DesignSchedule RunBudgets

private theorem edge_le_of_frameWeight_le {G : World} {v w : Raw} {n B : ℕ}
    (h : ∀ k l, G.frameWeight n v w k l ≤ B)
    (k : Option (G.Palette v)) (l : Option (G.Palette w)) : G.edge n v w k l ≤ B := by
  cases k <;> cases l <;> simp [World.edge, h]

section Pointwise
variable {C : ℝ} {tol : ℕ → ℝ} {H : ℕ → ℕ} (R : Run C tol H)

/-- A binary row bound, with no eventual `Good` assumption on either window. -/
theorem frameWeight_le_pow_min {v w : Raw} (hv : R.world.layout.valid v)
    (hw : R.world.layout.valid w) (n : ℕ) (k : R.world.Palette v) (l : R.world.Palette w) :
    R.world.frameWeight n v w k l ≤ 2 ^ min (R.world.len v.era) (R.world.len w.era) := by
  refine R.world.layout.weight_le_pow_len (fun _ ↦ R.world.tab v k)
    (fun _ ↦ R.world.tab w l) v w n hv hw ?_
  intro j hj i
  rw [R.world.localRow_eq k l hj]
  exact R.all_trimRow j _ _ _ _ _ i

/-- Each endpoint of a positive weight is the actual context of a summand at most `n`. -/
theorem eras_le_site_of_frameWeight_pos {v w : Raw} (hv : R.world.layout.valid v)
    (hw : R.world.layout.valid w) {n : ℕ} {k : R.world.Palette v} {l : R.world.Palette w}
    (h : 0 < R.world.frameWeight n v w k l) : v.era ≤ R.G.site n ∧ w.era ≤ R.G.site n := by
  rw [R.world.frameWeight_eq_card] at h
  obtain ⟨⟨x, y⟩, hm⟩ := Finset.card_pos.mp h
  obtain ⟨⟨hx, hy⟩, hxy⟩ := (Finset.mem_filter.mp hm).imp_left Finset.mem_product.mp
  have vx := (R.world.layout.fiber_identifies_ctx (fun _ ↦ R.world.tab v k) hv hx).2
  have wy := (R.world.layout.fiber_identifies_ctx (fun _ ↦ R.world.tab w l) hw hy).2
  change x + y = n at hxy
  rw [← vx, ← wy, R.world_ctx_era, R.world_ctx_era, ← hxy]
  exact ⟨R.G.site_mono (Nat.le_add_right ..), R.G.site_mono (Nat.le_add_left ..)⟩

end Pointwise

section Site
variable {tol : ℕ → ℝ} {H : ℕ → ℕ} (R : Run 32 tol H)

/-- One era through `J` suffices; the target and the other era are unrestricted. -/
theorem frameWeight_le_cap_site : ∀ᶠ J : ℕ in atTop, ∀ (v w : Raw) (n : ℕ),
    R.world.layout.valid v → R.world.layout.valid w → (v.era ≤ J ∨ w.era ≤ J) →
    ∀ k l, R.world.frameWeight n v w k l ≤ cap (R.G.e J) := by
  filter_upwards [all_caps R] with J hJ v w n hv hw hera k l
  apply (frameWeight_le_pow_min R hv hw n k l).trans
  rcases hera with h | h
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left _ _)).trans (hJ _ h)
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans (hJ _ h)

/-- The same cap for observable edges, including inactive endpoints. -/
theorem edge_le_cap_site : ∀ᶠ J : ℕ in atTop, ∀ (v w : Raw) (n : ℕ),
    R.world.layout.valid v → R.world.layout.valid w → (v.era ≤ J ∨ w.era ≤ J) →
    ∀ k l, R.world.edge n v w k l ≤ cap (R.G.e J) := by
  filter_upwards [frameWeight_le_cap_site R] with J hJ v w n hv hw hera
  exact edge_le_of_frameWeight_le (hJ v w n hv hw hera)

end Site

section Dyadic
variable {extra : ℕ → ℕ} (R : Scheduled extra)

/-- Dyadic cap for arbitrary targets and one bounded era. -/
theorem frameWeight_le_cap_dyadic : ∀ᶠ b : ℕ in atTop, ∀ (v w : Raw) (n : ℕ),
    R.world.layout.valid v → R.world.layout.valid w →
    (v.era ≤ dyadicSite R.G b ∨ w.era ≤ dyadicSite R.G b) →
    ∀ k l, R.world.frameWeight n v w k l ≤ cap (R.G.e (dyadicSite R.G b)) :=
  (dyadicSite_tendsto R.G).eventually (frameWeight_le_cap_site R)

theorem edge_le_cap_dyadic : ∀ᶠ b : ℕ in atTop, ∀ (v w : Raw) (n : ℕ),
    R.world.layout.valid v → R.world.layout.valid w →
    (v.era ≤ dyadicSite R.G b ∨ w.era ≤ dyadicSite R.G b) →
    ∀ k l, R.world.edge n v w k l ≤ cap (R.G.e (dyadicSite R.G b)) :=
  (dyadicSite_tendsto R.G).eventually (edge_le_cap_site R)

/-- For a target through the upper endpoint of the slab, validity alone suffices. -/
theorem frameWeight_le_cap_dyadic_of_le : ∀ᶠ b : ℕ in atTop, ∀ n, n ≤ 2^(b+1) →
    ∀ (v w : Raw), R.world.layout.valid v → R.world.layout.valid w →
    ∀ k l, R.world.frameWeight n v w k l ≤ cap (R.G.e (dyadicSite R.G b)) := by
  filter_upwards [frameWeight_le_cap_dyadic R] with b hb n hn v w hv hw k l
  by_cases h : R.world.frameWeight n v w k l = 0
  · exact h.trans_le (Nat.zero_le _)
  · have hvn := (eras_le_site_of_frameWeight_pos R hv hw (Nat.pos_of_ne_zero h)).1
    exact hb v w n hv hw (.inl (hvn.trans (R.G.site_mono hn))) k l

theorem edge_le_cap_dyadic_of_le : ∀ᶠ b : ℕ in atTop, ∀ n, n ≤ 2^(b+1) →
    ∀ (v w : Raw), R.world.layout.valid v → R.world.layout.valid w →
    ∀ k l, R.world.edge n v w k l ≤ cap (R.G.e (dyadicSite R.G b)) := by
  filter_upwards [frameWeight_le_cap_dyadic_of_le R] with b hb n hn v w hv hw
  exact edge_le_of_frameWeight_le (hb n hn v w hv hw)

/-- Bounds on the finite universe used in `World.sumRep_A`. -/
theorem frameWeight_le_cap_frames : ∀ᶠ b : ℕ in atTop, ∀ n, n ≤ 2^(b+1) →
    ∀ v ∈ R.world.layout.frames (2^(b+1)), ∀ w ∈ R.world.layout.frames (2^(b+1)),
    ∀ k l, R.world.frameWeight n v w k l ≤ cap (R.G.e (dyadicSite R.G b)) := by
  filter_upwards [frameWeight_le_cap_dyadic_of_le R] with b hb n hn v hv w hw
  exact hb n hn v w (R.world.layout.mem_frames.mp hv).2.2.2 (R.world.layout.mem_frames.mp hw).2.2.2

theorem edge_le_cap_frames : ∀ᶠ b : ℕ in atTop, ∀ n, n ≤ 2^(b+1) →
    ∀ v ∈ R.world.layout.frames (2^(b+1)), ∀ w ∈ R.world.layout.frames (2^(b+1)),
    ∀ k l, R.world.edge n v w k l ≤ cap (R.G.e (dyadicSite R.G b)) := by
  filter_upwards [frameWeight_le_cap_frames R] with b hb n hn v hv w hw
  exact edge_le_of_frameWeight_le (hb n hn v hv w hw)

end Dyadic
end Erdos66.RunFrames
