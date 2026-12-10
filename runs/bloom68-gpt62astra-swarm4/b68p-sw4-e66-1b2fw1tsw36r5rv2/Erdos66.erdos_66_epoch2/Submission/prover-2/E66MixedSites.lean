import Submission.E66MixedBad
import Submission.E66NativeInput

/-! # Handoff on the native `Covers`/maximum-period grid

The `f90` site mask is the zero-offset pass indicator times the entire inactive
prime product. The f59-only native receiver uses this very expression, so this
module does not import the full mean calculation to make the comparison.
-/
noncomputable section
namespace E66MixedBad
open E66Layout E66NativeInput Finset

variable {P : SitePlan} {s t n : ℕ}

/-- The physical comparison grid, taking the right layout on a period tie. -/
def grid (P : SitePlan) (s t : ℕ) :=
  if (P.layout s).period ≤ (P.layout t).period then P.layout t else P.layout s

abbrev pitch (P : SitePlan) (s t : ℕ) := max (P.tagMod s) (P.tagMod t)

theorem grid_period : (grid P s t).period = pairQ P s t := by
  unfold grid pairQ; split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

theorem normalized_eq_input (P : SitePlan) (s a : ℕ) : normalized P s a = mask P s a := by
  unfold mask; apply normalized_eq_indicator; rfl

/-- Instantiate the counting geometry from the literal fields of the f90
`Alignment`, `Covers`, coarse regularity and a per-coarse-slot width check. -/
theorem geometry_of_covers (hc : Covered P s t) (hr : (grid P s t).Regular)
    (low : (grid P s t).slots) (start : low.val.start=0) (small : 0 < min (P.tagMod s) (P.tagMod t))
    (nested : min (P.tagMod s) (P.tagMod t) ∣ pitch P s t)
    (guard : pitch P s t ∣ P.guard low.val.bits) (radix : pitch P s t ∣ low.val.radix)
    (wide : ∀ u ∈ (grid P s t).slots, P.guard u.bits * P.prime u.bits ≤ u.radix) :
    Geometry P (grid P s t) s t (pitch P s t) := by
  change inactive P s ⊆ (grid P s t).links ∧ inactive P t ⊆ (grid P s t).links at hc
  have hdiv : P.tagMod s ∣ pitch P s t ∧ P.tagMod t ∣ pitch P s t := by
    rcases le_total (P.tagMod s) (P.tagMod t) with hs|ht
    · exact ⟨(min_eq_left hs) ▸ nested,by simp [pitch,hs]⟩
    · exact ⟨by simp [pitch,ht],(min_eq_right ht) ▸ nested⟩
  exact ⟨hr,hc.1,hc.2,small.trans_le ((min_le_left ..).trans (le_max_left ..)),hdiv.1,hdiv.2,
    ⟨low.val,low.property,start,guard,radix⟩,wide⟩

/-- Precisely the native maximum-period range and normalized masks, restricted
by flags. A native full-mean or discrepancy bound is not a hypothesis. -/
theorem range_input_le (g : Geometry P (grid P s t) s t (pitch P s t)) (hu : Units P s t (pitch P s t) n)
    (hn : pairQ P s t ≤ n) (B G : Flags (grid P s t)) (hB : B.tags ⊆ range (pitch P s t))
    (hG : G.tags ⊆ range (pitch P s t)) (A : Finset ℕ) (sub : A ⊆ range (pairQ P s t))
    (bad : ∀ a ∈ A, B.Hit P (pitch P s t) a ∨ G.Hit P (pitch P s t) (n-a)) :
    ∑ a ∈ A, mask P s a * mask P t (n-a) ≤ pairQ P s t * overhead (grid P s t) *
      (B.cost P (pitch P s t) + 2*G.cost P (pitch P s t)) := by
  simpa only [normalized_eq_input,grid_period] using range_normalized_le g hu (grid_period.trans_le hn) B G hB hG A
    (by simpa only [grid_period] using sub) bad

/-- Direct joint-import caller: `range_of_eq_mask E66MacroMean.Sites.normalized
E66NativeMean.normalized_eq_mask` is the f90 statement, with no mask or price
premises remaining. The named equality (f117) is just the propositional unfolding
at f90's own decision procedure, *not* a mean estimate. -/
theorem range_of_eq_mask (N : SitePlan → ℕ → ℕ → ℝ) (agree : ∀ P s a, N P s a = mask P s a)
    (g : Geometry P (grid P s t) s t (pitch P s t)) (hu : Units P s t (pitch P s t) n)
    (hn : pairQ P s t ≤ n) (B G : Flags (grid P s t)) (hB : B.tags ⊆ range (pitch P s t))
    (hG : G.tags ⊆ range (pitch P s t)) (A : Finset ℕ) (sub : A ⊆ range (pairQ P s t))
    (bad : ∀ a ∈ A, B.Hit P (pitch P s t) a ∨ G.Hit P (pitch P s t) (n-a)) :
    ∑ a ∈ A, N P s a * N P t (n-a) ≤ pairQ P s t * overhead (grid P s t) *
      (B.cost P (pitch P s t) + 2*G.cost P (pitch P s t)) := by
  simpa only [agree] using range_input_le g hu hn B G hB hG A sub bad

end E66MixedBad
