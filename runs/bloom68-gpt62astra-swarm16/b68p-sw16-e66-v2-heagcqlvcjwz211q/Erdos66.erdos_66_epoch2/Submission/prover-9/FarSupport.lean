import Submission.E66World
import Submission.DigitOccupancy

/-! # Outcome-independent digit support for the far summand graph

The raw tag may vary with each operand's context. Taking the union over tags once
per field costs at most `6 * t` in square-root occupancy. An unrestricted early
field instead costs `2 * sqrt (p²)`; on a good window its cost is never used.
-/

namespace Erdos66.FarSupport

open Finset Filter Digit

/-- The common support at a field, independent of both the raw context and its palette. -/
def allRaw (D : Layer.Family) : Finset ℕ := univ.biUnion D.raw

@[simp] lemma mem_allRaw {D : Layer.Family} {x : ℕ} :
    x ∈ allRaw D ↔ ∃ r : Fin D.t, x ∈ D.raw r := by simp [allRaw]

lemma raw_subset_allRaw (D : Layer.Family) (r : Fin D.t) : D.raw r ⊆ allRaw D :=
  fun _ hx ↦ mem_allRaw.mpr ⟨r, hx⟩

lemma allRaw_lt (D : Layer.Family) (x : ℕ) (hx : x ∈ allRaw D) : x < D.p ^ 2 := by
  obtain ⟨r, hr⟩ := mem_allRaw.mp hx
  exact D.raw_lt r x hr

lemma card_allRaw_le {D : Layer.Family} {err rare : ℝ} (hD : D.Good err rare) :
    (allRaw D).card ≤ D.t * D.p := by
  simpa [allRaw] using card_biUnion_le_card_mul univ D.raw D.p (fun r _ ↦ (hD.card_raw r).le)

/-- The rows of the union need not be disjoint between tags. -/
lemma row_allRaw_le {D : Layer.Family} {err rare : ℝ} (hD : D.Good err rare) (b : ℕ) :
    ((allRaw D).filter fun x ↦ x / D.p = b).card ≤ D.t * 2 := by
  rw [allRaw, filter_biUnion]
  simpa using card_biUnion_le_card_mul univ (fun r ↦ (D.raw r).filter fun x ↦ x / D.p = b)
    2 (fun r _ ↦ hD.rowY r b)

lemma rootBound_allRaw {D : Layer.Family} {err rare : ℝ} (hD : D.Good err rare) :
    RootBound (allRaw D) (6 * (D.t : ℝ)) := by
  have h := rootBound_square (p := D.p) (b := D.t * 2) (Nat.zero_lt_of_lt D.hp)
    (fun x hx ↦ by simpa only [sq] using allRaw_lt D x hx) (row_allRaw_le hD)
  convert h using 1
  push_cast
  ring

lemma one_le_six_mul_t (D : Layer.Family) : 1 ≤ 6 * (D.t : ℝ) := by
  have ht : (1 : ℝ) ≤ D.t := by exact_mod_cast (show 1 ≤ D.t from D.ht)
  linarith

/-- Even without row sparsity, a slice of `[0,m)` contains at most `min m R`
points, hence at most `sqrt m * sqrt R` points. -/
private lemma rootBound_of_lt {A : Finset ℕ} {m : ℕ} (hA : ∀ x ∈ A, x < m) :
    RootBound A (Real.sqrt m) := by
  intro a R
  have hs : slice A a R ⊆ range m := fun x hx ↦ mem_range.mpr (hA x (mem_slice.mp hx).1)
  have hm : (slice A a R).card ≤ m := by simpa using card_le_card hs
  have hm' : ((slice A a R).card : ℝ) ≤ m := by exact_mod_cast hm
  have hR : ((slice A a R).card : ℝ) ≤ R := by exact_mod_cast card_slice_le A a R
  rw [← Real.sqrt_mul (Nat.cast_nonneg m), Real.le_sqrt (by positivity) (by positivity), sq]
  exact mul_le_mul hm' hR (by positivity) (by positivity)

/-- A coefficient valid on every field, even if the design guarantee is only eventual. -/
noncomputable def slotC (D : Layer.Family) (err rare : ℝ) : ℝ := by
  classical
  exact if D.Good err rare then 6 * (D.t : ℝ) else 2 * Real.sqrt (D.p ^ 2 : ℕ)

lemma slotC_of_good {D : Layer.Family} {err rare : ℝ} (hg : D.Good err rare) :
    slotC D err rare = 6 * (D.t : ℝ) := if_pos hg

lemma slotC_of_not_good {D : Layer.Family} {err rare : ℝ} (hg : ¬ D.Good err rare) :
    slotC D err rare = 2 * Real.sqrt (D.p ^ 2 : ℕ) := if_neg hg

/-- The global `hC` argument for far-window bounds; no `Good` assumption here. -/
theorem slotC_spec (D : Layer.Family) (err rare : ℝ) :
    1 ≤ slotC D err rare ∧ RootBound (allRaw D) (slotC D err rare) := by
  by_cases hg : D.Good err rare
  · rw [slotC_of_good hg]
    exact ⟨one_le_six_mul_t D, rootBound_allRaw hg⟩
  · rw [slotC_of_not_good hg]
    constructor
    · rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg D.p)]
      have hp : (2 : ℝ) ≤ D.p := by exact_mod_cast D.hp
      linarith
    · intro a R
      exact (rootBound_of_lt (allRaw_lt D) a R).trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.sqrt_nonneg (D.p ^ 2 : ℕ)]) (Real.sqrt_nonneg _))

lemma eventually_slotC_eq {D : ℕ → Layer.Family} {err rare : ℕ → ℝ}
    (hgood : ∀ᶠ j in atTop, (D j).Good (err j) (rare j)) :
    (fun j ↦ slotC (D j) (err j) (rare j)) =ᶠ[atTop] (fun j ↦ 6 * ((D j).t : ℝ)) :=
  hgood.mono fun _ hj ↦ slotC_of_good hj

/-- Specialize to `Ico` for the low or high seam in `FarWindow.overhead`.
Only slots of the chosen window must be good, including when it is empty. -/
lemma prod_slotC_of_good {D : ℕ → Layer.Family} {err rare : ℕ → ℝ} (I : Finset ℕ)
    (hgood : ∀ j ∈ I, (D j).Good (err j) (rare j)) :
    ∏ j ∈ I, (2 * slotC (D j) (err j) (rare j)) = ∏ j ∈ I, (2 * (6 * ((D j).t : ℝ))) :=
  prod_congr rfl (fun j hj ↦ by rw [slotC_of_good (hgood j hj)])

section World
variable {G : World}

/-- Relate World's digit convention to one using `FarWindow.per` and `FarWindow.dig`,
without importing the far graph or duplicating its digit sets. -/
lemma period_eq_prod (G : World) (j : ℕ) : G.P j = ∏ k ∈ range j, G.radix.base k := by
  simp only [World.P, Window.Radix.period, Window.Radix.width, zero_add]

lemma digit_eq_div_prod_mod (G : World) (x j : ℕ) :
    G.digit x j = (x / ∏ k ∈ range j, G.radix.base k) % G.radix.base j := by
  change x / G.P j % G.radix.base j = _
  rw [period_eq_prod]

lemma digit_mem_allRaw_of_passes {v : Window.Raw} {x j : ℕ} (hx : G.passes v x)
    (hj : j ∈ G.activeSlots v.era) : G.digit x j ∈ allRaw (G.D j) :=
  raw_subset_allRaw _ _ (hx j hj)

lemma digit_mem_allRaw_of_mem_A {ω : G.Ω} {x j : ℕ} (hx : x ∈ G.A ω)
    (hj : j ∈ G.activeSlots (G.ctx x).era) : G.digit x j ∈ allRaw (G.D j) :=
  digit_mem_allRaw_of_passes ((G.mem_A ω x).mp hx).2.1 hj

/-- Dropping the required palette equality gives the endpoint activation event. -/
lemma isSome_of_mem_A {ω : G.Ω} {x : ℕ} (hx : x ∈ G.A ω) :
    (ω (G.ctx x)).isSome = true := by
  rw [((G.mem_A ω x).mp hx).2.2]; rfl

/-- All possible first summands of a positive pair before sampling palettes. Filter
this deterministic finset further by operand range and eras for a far graph piece. -/
noncomputable def candidates (G : World) (n : ℕ) : Finset ℕ := by
  classical
  exact (Ioo 0 n).filter fun x ↦ G.passes (G.ctx x) x ∧ G.passes (G.ctx (n-x)) (n-x)

@[simp] lemma mem_candidates {n x : ℕ} : x ∈ candidates G n ↔
    0 < x ∧ x < n ∧ G.passes (G.ctx x) x ∧ G.passes (G.ctx (n-x)) (n-x) := by
  classical
  simp [candidates, and_assoc]

/-- Realization of a candidate requires *both* observed colors, not just two active
vertices. For an upper bound one may drop colors by `isSome_of_mem_A`. -/
lemma mem_A_pair_iff (ω : G.Ω) (n x : ℕ) :
    x ∈ G.A ω ∧ n-x ∈ G.A ω ↔ x ∈ candidates G n ∧
      ω (G.ctx x) = some (G.observed (G.ctx x) x) ∧
      ω (G.ctx (n-x)) = some (G.observed (G.ctx (n-x)) (n-x)) := by
  rw [G.mem_A, G.mem_A, mem_candidates, Nat.sub_pos_iff_lt]
  tauto

lemma candidate_digits {n x : ℕ} (hx : x ∈ candidates G n) :
    (∀ j ∈ G.activeSlots (G.ctx x).era, G.digit x j ∈ allRaw (G.D j)) ∧
      ∀ j ∈ G.activeSlots (G.ctx (n-x)).era, G.digit (n-x) j ∈ allRaw (G.D j) := by
  obtain ⟨_, _, h₁, h₂⟩ := mem_candidates.mp hx
  exact ⟨fun _ hj ↦ digit_mem_allRaw_of_passes h₁ hj, fun _ hj ↦ digit_mem_allRaw_of_passes h₂ hj⟩

end World
end Erdos66.FarSupport
