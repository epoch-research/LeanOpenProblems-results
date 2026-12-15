import Submission.Base
import Submission.RSmallDef

/-!
# Comparing a strip with a prime interval

Both ends are clipped to the dyadic block. Unlike `pr`, the strip test on
`r * n` includes equality on the left; isolate that possible extra prime.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol.Hit
open Real Finset

/-- The possibly empty interval has length `R * width`. In the degenerate
case we use coincident endpoints, still allowing one prime in the strip. -/
private lemma strip_clamp {R : ℝ} (hR : 0 < R) (l h : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ x y : ℝ, R ≤ x ∧ x ≤ y ∧ y ≤ 2*R ∧ R * width l h n = y - x ∧
      pr x y ⊆ strip R l h n ∧ ∀ r ∈ strip R l h n, r ∈ pr x y ∨ (r:ℝ) = x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := max R (R*l/n)
  let b := min (2*R) (R*h/n)
  let y := max R b
  let x := min y a
  have hRa : R ≤ a := le_max_left _ _
  have hRx : R ≤ x := le_min (le_max_left _ _) hRa
  have hxy : x ≤ y := min_le_left _ _
  have hy : y ≤ 2*R := max_le (by linarith) (min_le_left _ _)
  refine ⟨x, y, hRx, hxy, hy, ?_, ?_, ?_⟩
  · have hw : R * width l h n = max 0 (b - a) := by
      rw [width, mul_max_of_nonneg _ _ hR.le, mul_zero, mul_sub,
          mul_min_of_nonneg _ _ hR.le, mul_max_of_nonneg _ _ hR.le, mul_one,
          mul_comm R (2:ℝ), ← mul_div_assoc, ← mul_div_assoc]
    rw [hw]
    rcases le_total b a with hba | hab
    · have hya : y ≤ a := max_le hRa hba
      rw [max_eq_left (sub_nonpos.mpr hba), show x = y from min_eq_left hya, sub_self]
    · have hyb : y = b := max_eq_right (hRa.trans hab)
      have hxa : x = a := min_eq_right (hab.trans (le_max_right _ _))
      rw [max_eq_right (sub_nonneg.mpr hab), hxa, hyb]
  · intro r hr
    obtain ⟨hp, hxr, hry⟩ := mem_pr.mp hr
    have hRr := hRx.trans_lt hxr
    have hrb : (r:ℝ) ≤ b := (le_max_iff.mp hry).resolve_left (not_le.mpr hRr)
    have har : a < r := (min_lt_iff.mp hxr).resolve_left (not_lt.mpr hry)
    obtain ⟨hr2, hrh⟩ := le_min_iff.mp hrb
    exact mem_filter.mpr ⟨mem_pr.mpr ⟨hp, hRr, hr2⟩,
      (div_le_iff₀ hn').mp (max_lt_iff.mp har).2.le, (le_div_iff₀ hn').mp hrh⟩
  · intro r hr
    obtain ⟨hr', hl, hh⟩ := mem_filter.mp hr
    obtain ⟨hp, hRr, hr2⟩ := mem_pr.mp hr'
    have har : a ≤ r := max_le hRr.le ((div_le_iff₀ hn').mpr hl)
    have hrb : (r:ℝ) ≤ b := le_min hr2 ((le_div_iff₀ hn').mpr hh)
    have hxr : x ≤ (r:ℝ) := (min_le_right _ _).trans har
    rcases lt_or_eq_of_le hxr with hlt | heq
    · exact Or.inl (mem_pr.mpr ⟨hp, hlt, hrb.trans (le_max_right _ _)⟩)
    · exact Or.inr heq.symm

/-- Even with a further congruence test, the logarithmic sums differ by at
most the weight of the lower endpoint. -/
lemma strip_compare {R : ℝ} (hR : 1 ≤ R) (l h : ℝ) {n : ℕ} (hn : 0 < n)
    (P : ℕ → Prop) [DecidablePred P] :
    ∃ x y : ℝ, R ≤ x ∧ x ≤ y ∧ y ≤ 2*R ∧ R * width l h n = y - x ∧
      |(∑ r ∈ strip R l h n with P r, log r) - ∑ r ∈ pr x y with P r, log r| ≤ log (2*R) := by
  obtain ⟨x, y, hx, hxy, hy, hw, hs, he⟩ := strip_clamp (zero_lt_one.trans_le hR) l h hn
  refine ⟨x, y, hx, hxy, hy, hw, ?_⟩
  have hsub : (pr x y).filter P ⊆ (strip R l h n).filter P := fun r hr ↦
    mem_filter.mpr ⟨hs (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  let T := (strip R l h n).filter P \ (pr x y).filter P
  have hT : ∀ r ∈ T, (r:ℝ) = x := by
    intro r hr
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hr
    obtain ⟨hr', hP⟩ := mem_filter.mp ht
    exact (he r hr').resolve_left fun hp ↦ hn (mem_filter.mpr ⟨hp, hP⟩)
  have hcard : T.card ≤ 1 := card_le_one.mpr fun r hr s hs ↦
    Nat.cast_injective ((hT r hr).trans (hT s hs).symm)
  rw [← sum_sdiff_eq_sub hsub, abs_of_nonneg (sum_nonneg fun r _ ↦ log_natCast_nonneg r)]
  calc
    _ ≤ T.card • log (2*R) := sum_le_card_nsmul T (fun r ↦ log r) _ fun r hr ↦ by
      rw [hT r hr]
      exact log_le_log (zero_lt_one.trans_le (hR.trans hx)) (hxy.trans hy)
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (log_nonneg (by linarith)) (by exact_mod_cast hcard)

end E970.RatCol.Hit
