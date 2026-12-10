import FormalConjecturesUtil

/-! Generic finite median inequality. No topology or metric-space instance is used. -/
namespace E126Architecture
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma exists_finite_median [Nonempty I] (d : I → I → ℝ) :
    ∃ t : I, ∀ x, (∑ y, d t y) ≤ ∑ y, d x y := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image Finset.univ (fun x ↦ ∑ y, d x y) Finset.univ_nonempty
  exact ⟨t, fun x ↦ hmin x (Finset.mem_univ x)⟩

lemma median_subset (d : I → I → ℝ) (t x : I) (B : Finset I)
    (hmin : (∑ y, d t y) ≤ ∑ y, d x y)
    (hupper : ∀ y, d x y ≤ d t x + d t y)
    (hreverse : ∀ y, d t x ≤ d x y + d t y) :
    (2 * (B.card : ℝ) - (Fintype.card I : ℝ)) * d t x ≤ 2 * ∑ y ∈ B, d x y := by
  have hup : (∑ y ∈ Bᶜ, d x y) ≤ (Bᶜ.card : ℝ) * d t x + ∑ y ∈ Bᶜ, d t y := by
    calc
      _ ≤ ∑ y ∈ Bᶜ, (d t x + d t y) := Finset.sum_le_sum (fun y _ ↦ hupper y)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hlo : (B.card : ℝ) * d t x ≤ (∑ y ∈ B, d x y) + ∑ y ∈ B, d t y := by
    calc
      _ = ∑ y ∈ B, d t x := by simp
      _ ≤ ∑ y ∈ B, (d x y + d t y) := Finset.sum_le_sum (fun y _ ↦ hreverse y)
      _ = _ := Finset.sum_add_distrib
  have hs1 := Finset.sum_add_sum_compl B (fun y ↦ d t y)
  have hs2 := Finset.sum_add_sum_compl B (fun y ↦ d x y)
  have hc : (B.card : ℝ) + (Bᶜ.card : ℝ) = Fintype.card I := by
    exact_mod_cast Finset.card_add_card_compl B
  have hcx := congrArg (fun r : ℝ ↦ r * d t x) hc
  nlinarith only [hmin, hup, hlo, hs1, hs2, hcx]

end E126Architecture
