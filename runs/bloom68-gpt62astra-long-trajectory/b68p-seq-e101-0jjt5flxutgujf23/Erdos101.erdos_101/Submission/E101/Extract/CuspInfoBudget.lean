import Mathlib
import Submission.E101.Extract.CuspInfoTree

/-!
# Finite Gibbs bound and the initial information budget

The two marginal laws need not be uniform. Joint row injectivity is used only for
the initial density bound. Both the tree identity and nonnegativity hold without it.
-/

namespace E101.CuspInfo

noncomputable section
open Finset Real
open scoped Classical

variable {ρ α β : Type*}

lemma card_mul_rowMean (s : Finset ρ) (f : ρ → ℝ) : s.card * rowMean s f = ∑ r ∈ s, f r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [rowMean]
  · unfold rowMean; field_simp [Nat.cast_ne_zero.mpr hs.card_pos.ne']

lemma entropyMass_eq_sum_law (s : Finset ρ) (X : ρ → α) (A : Finset α)
    (hA : ∀ r ∈ s, X r ∈ A) : entropyMass s X = s.card * ∑ a ∈ A, negMulLog (law s X a) := by
  simp only [negMulLog, neg_mul, ← mul_neg]
  rw [sum_law_mul s X A hA, card_mul_rowMean]
  exact sum_congr rfl fun _ hr => surprise_eq_neg_log_law X hr

/-- Finite cross-entropy inequality. A comparison law may waste mass on unused labels. -/
lemma entropyMass_le_crossEntropy [DecidableEq α] {s : Finset ρ} (hs : s.Nonempty)
    (X : ρ → α) (q : α → ℝ) (hq : ∀ a ∈ s.image X, 0 < q a) (hqsum : ∑ a ∈ s.image X, q a ≤ 1) :
    entropyMass s X ≤ ∑ r ∈ s, -log (q (X r)) := by
  let A := s.image X
  have hA : ∀ r ∈ s, X r ∈ A := fun _ => mem_image_of_mem X
  have hpoint (a) (ha : a ∈ A) : negMulLog (law s X a) ≤
      law s X a * (-log (q a)) + (q a - law s X a) := by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    have hp := law_pos (X := X) hr
    have hq' := hq _ (hA _ hr)
    have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hq' hp)) hp.le
    simp only [log_div hq'.ne' hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
    unfold negMulLog; linarith
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib, sum_sub_distrib, sum_law hs X A hA] at hsum
  have hg : ∑ a ∈ A, negMulLog (law s X a) ≤ ∑ a ∈ A, law s X a * (-log (q a)) := by
    change ∑ a ∈ A, q a ≤ 1 at hqsum
    linarith
  rw [entropyMass_eq_sum_law s X A hA, ← card_mul_rowMean s (fun r => -log (q (X r))),
    ← sum_law_mul s X A hA (fun a => -log (q a))]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

/-- Nonnegativity also on partial tables and tables with repeated joint readings. -/
theorem infoMass_nonneg (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : 0 ≤ infoMass s X Y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [infoMass, entropyMass]
  let A := s.image X
  let B := s.image Y
  let q := fun z : α × β => law s X z.1 * law s Y z.2
  have hsum : ∑ z ∈ s.image (joint X Y), q z ≤ 1 := calc
    _ ≤ ∑ z ∈ A ×ˢ B, q z := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨mem_image_of_mem X hr, mem_image_of_mem Y hr⟩
      · exact fun z _ _ => mul_nonneg (law_nonneg s X z.1) (law_nonneg s Y z.2)
    _ = (∑ a ∈ A, law s X a) * (∑ b ∈ B, law s Y b) := by rw [sum_product, sum_mul_sum]
    _ = 1 := by rw [sum_law hs X A (fun _ => mem_image_of_mem X),
                    sum_law hs Y B (fun _ => mem_image_of_mem Y), one_mul]
  have hq : ∀ z ∈ s.image (joint X Y), 0 < q z := by
    rintro _ hz; obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    exact mul_pos (law_pos hr) (law_pos hr)
  apply sub_nonneg.mpr
  calc
    entropyMass s (joint X Y) ≤ _ := entropyMass_le_crossEntropy hs (joint X Y) q hq hsum
    _ = entropyMass s X + entropyMass s Y := by
      rw [entropyMass, entropyMass, ← sum_add_distrib]
      apply sum_congr rfl; intro r hr
      rw [surprise_eq_neg_log_law X hr, surprise_eq_neg_log_law Y hr]
      dsimp only [q, joint]
      rw [log_mul (law_pos hr).ne' (law_pos hr).ne']; ring

theorem mutualInfo_nonneg (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : 0 ≤ mutualInfo s X Y :=
  div_nonneg (infoMass_nonneg s X Y) (by positivity)

lemma entropyMass_le_card_mul_log [DecidableEq α] {s : Finset ρ} (hs : s.Nonempty)
    (X : ρ → α) {n : ℕ} (hn : (s.image X).card ≤ n) : entropyMass s X ≤ s.card * log n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr ((hs.image X).card_pos.trans_le hn)
  have hsum : ∑ _a ∈ s.image X, (n : ℝ)⁻¹ ≤ 1 := by
    simp only [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_le_one hp).mpr (Nat.cast_le.mpr hn)
  simpa [nsmul_eq_mul] using
    entropyMass_le_crossEntropy hs X (fun _ => (n : ℝ)⁻¹) (fun _ _ => inv_pos.mpr hp) hsum

lemma entropyMass_of_injOn {s : Finset ρ} {X : ρ → α} (h : Set.InjOn X s) :
    entropyMass s X = s.card * log s.card := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl; intro r hr
  have hf : fiber s X (X r) = {r} := by
    ext i; simp only [mem_fiber, mem_singleton]
    exact ⟨fun ⟨hi, he⟩ => h hi hr he, by rintro rfl; exact ⟨hr, rfl⟩⟩
  simp [surprise, hf]

/-- A uniform pair-linear table with at most `a,b` labels has joint entropy `log #s`. -/
theorem mutualInfo_le_log_capacity [DecidableEq α] [DecidableEq β] {s : Finset ρ}
    (hs : s.Nonempty) (X : ρ → α) (Y : ρ → β) (hinj : Set.InjOn (joint X Y) s)
    {a b : ℕ} (hx : (s.image X).card ≤ a) (hy : (s.image Y).card ≤ b) :
    mutualInfo s X Y ≤ log ((a : ℝ) * b / s.card) := by
  have ha : (0:ℝ) < a := Nat.cast_pos.mpr ((hs.image X).card_pos.trans_le hx)
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr ((hs.image Y).card_pos.trans_le hy)
  have hm : (0:ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  apply (div_le_iff₀ hm).2
  rw [infoMass, entropyMass_of_injOn hinj, log_div (mul_pos ha hb).ne' hm.ne', log_mul ha.ne' hb.ne']
  linarith only [entropyMass_le_card_mul_log hs X hx, entropyMass_le_card_mul_log hs Y hy]

lemma Tree.sumLeaves_nonneg (t : Tree ρ) (s : Finset ρ) {f : Finset ρ → ℝ} (h : ∀ u, 0 ≤ f u) :
    0 ≤ t.sumLeaves s f := by
  induction t generalizing s with
  | leaf => exact h s
  | cut d T lo hi hl hr => exact add_nonneg (hl _) (hr _)

theorem Tree.weightedCost_le (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β)
    (h : t.Readable s X Y) : t.weightedCost s X Y ≤ mutualInfo s X Y := by
  rw [← t.telescope s X Y h, le_add_iff_nonneg_right]
  exact t.sumLeaves_nonneg s fun u => mul_nonneg (by positivity) (mutualInfo_nonneg u X Y)

/-- The common square capacity in the two-bank application. -/
def density (s : Finset ρ) (N : ℕ) : ℝ := s.card / (N : ℝ)^2

theorem Tree.cost_le_log_inv_density [DecidableEq α] [DecidableEq β] (t : Tree ρ)
    {s : Finset ρ} (hs : s.Nonempty) (X : ρ → α) (Y : ρ → β) (h : t.Readable s X Y)
    (hinj : Set.InjOn (joint X Y) s) {N : ℕ} (hx : (s.image X).card ≤ N) (hy : (s.image Y).card ≤ N) :
    t.weightedCost s X Y ≤ log (1 / density s N) := by
  refine (t.weightedCost_le s X Y h).trans ?_
  simpa [density, sq, one_div_div] using mutualInfo_le_log_capacity hs X Y hinj hx hy

/-- Both diagonal cross pairs on one tree, with no independence between the four slots. -/
theorem Tree.diagonal_budget {α' β' : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq α'] [DecidableEq β'] (t : Tree ρ) {s : Finset ρ} (hs : s.Nonempty)
    (X₀ : ρ → α) (Y₀ : ρ → β) (X₁ : ρ → α') (Y₁ : ρ → β')
    (h₀ : t.Readable s X₀ Y₀) (h₁ : t.Readable s X₁ Y₁)
    (i₀ : Set.InjOn (joint X₀ Y₀) s) (i₁ : Set.InjOn (joint X₁ Y₁) s) {N : ℕ}
    (hx₀ : (s.image X₀).card ≤ N) (hy₀ : (s.image Y₀).card ≤ N)
    (hx₁ : (s.image X₁).card ≤ N) (hy₁ : (s.image Y₁).card ≤ N) :
    t.weightedCost s X₀ Y₀ + t.weightedCost s X₁ Y₁ ≤ 2 * log (1 / density s N) := by
  rw [two_mul]; exact add_le_add (t.cost_le_log_inv_density hs X₀ Y₀ h₀ i₀ hx₀ hy₀)
    (t.cost_le_log_inv_density hs X₁ Y₁ h₁ i₁ hx₁ hy₁)

end
end E101.CuspInfo
