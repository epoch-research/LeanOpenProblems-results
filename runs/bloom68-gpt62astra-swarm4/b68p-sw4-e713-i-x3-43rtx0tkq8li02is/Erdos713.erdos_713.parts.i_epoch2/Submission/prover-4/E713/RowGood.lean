import Submission.E713.RowDecode
import Submission.E713.GroupRound

/-! Extracting good multipliers and applying the group rounding theorem. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin.RowRounding
noncomputable section

/-- Finite Markov bound, phrased as a lower bound on the good filter. -/
theorem many_below {A : Type*} [Fintype A] [Nonempty A] {f : A → ℝ} {t ε : ℝ}
    (ht : 0 < t) (hn : ∀ a, 0 ≤ f a) (h : av f ≤ ε*t) :
    (1-ε)*sz A ≤ (univ.filter (fun a => f a ≤ t)).card := by
  have hpoint (a : A) : t * (if ¬ f a ≤ t then (1:ℝ) else 0) ≤ f a := by
    by_cases hh : f a ≤ t
    · simpa only [if_neg (not_not_intro hh), mul_zero] using hn a
    · simpa only [if_pos hh, mul_one] using (lt_of_not_ge hh).le
  have hsum := sum_le_sum (s := univ) (fun a _ => hpoint a)
  rw [← mul_sum, sum_boole] at hsum
  have hav : (∑ a, f a) ≤ (ε*t)*sz A := (div_le_iff₀ (sz_pos A)).mp h
  have hbad : ((univ.filter (fun a => ¬ f a ≤ t)).card : ℝ) ≤ ε*sz A := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hsum, hav]
  have hparts : ((univ.filter (fun a => f a ≤ t)).card : ℝ) +
      ((univ.filter (fun a => ¬ f a ≤ t)).card : ℝ) = sz A := by
    exact_mod_cast (show _ = Fintype.card A from (card_filter_add_card_filter_not (s := univ)
      (fun a => f a ≤ t)).trans card_univ)
  linarith only [hparts,hbad]

variable {R X : Type*} [Fintype R] [Fintype X] [Nonempty R] [Nonempty X]

/-- In an indexed family the cost is defined using an attaining nearest row.
The mean bound `η³` pays for Markov at both row and product levels. -/
theorem round_of_cost (p : R → Equiv.Perm X) (q : R) (hq : p q = 1)
    (η : ℝ) (he : 0 < η) (he' : η < 1/1000)
    (hsep : ∀ r s, r ≠ s → 1-η ≤ dh (p r) (p s))
    (hmean : av (fun r => dh ((p r)^2) 1) + av (fun r => av (cost p r)) ≤ η^3) :
    ∃ k : ℕ, (1-10*η)*sz R ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (1+10*η)*sz R := by
  let W (r : R) := dh ((p r)^2) 1 + av (cost p r)
  let D := univ.filter fun r => W r ≤ η^2
  let S := univ.image p
  let B := D.image p
  have hinj : Function.Injective p := by
    intro a b hab
    by_contra hn
    have h := hsep a b hn
    rw [hab, dh_self] at h
    linarith only [h,he']
  have hS : S.card = Fintype.card R := (card_image_of_injective univ hinj).trans card_univ
  have hB : B.card = D.card := card_image_of_injective D hinj
  have memS (r : R) : p r ∈ S := mem_image_of_mem _ (mem_univ _)
  have hcost (r s : R) : 0 ≤ cost p r s := dh_nn _ _
  have hW (r : R) : 0 ≤ W r := add_nonneg (dh_nn _ _) (av_nonneg (hcost r))
  have hqcost (s : R) : cost p q s = 0 := by
    apply le_antisymm _ (hcost q s)
    simpa only [hq, one_mul, dh_self] using cost_le p q s s
  have hqW : W q = 0 := by simp [W, hq, av_congr hqcost]
  have h1 : (1 : Equiv.Perm X) ∈ B := mem_image.mpr
    ⟨q, mem_filter.mpr ⟨mem_univ _, hqW ▸ sq_nonneg _⟩, hq⟩
  have hsub : B ⊆ S := image_subset_image (filter_subset _ _)
  have hmany : (1-η)*(S.card : ℝ) ≤ B.card := by
    rw [hS,hB]
    apply many_below (sq_pos_of_pos he) hW
    calc
      av W = _ := av_add _ _
      _ ≤ η^3 := hmean
      _ = η * η^2 := by ring
  have hsepS : ∀ a∈S, ∀ b∈S, a≠b → 1-η ≤ dh a b := by
    intro a ha b hb hne
    obtain ⟨r,_,rfl⟩ := mem_image.mp ha
    obtain ⟨s,_,rfl⟩ := mem_image.mp hb
    exact hsep r s (fun h => hne (congrArg p h))
  have hsq : ∀ b∈B, dh (b^2) 1 ≤ η := by
    intro b hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hb
    have hrow : W r ≤ η^2 := (mem_filter.mp hr).2
    have hle : dh ((p r)^2) 1 ≤ W r := le_add_of_nonneg_right (av_nonneg (hcost r))
    exact (hle.trans hrow).trans (by nlinarith only [mul_nonneg he.le (by linarith only [he'] : 0 ≤ 1-η)])
  have hcl : ∀ b∈B, (1-η)*(S.card:ℝ) ≤ (S.filter (fun a => ∃ c∈S, dh (b*a) c ≤ η)).card := by
    intro b hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hb
    have hrow : W r ≤ η^2 := (mem_filter.mp hr).2
    have hle : av (cost p r) ≤ W r := le_add_of_nonneg_left (dh_nn _ _)
    have hh := many_below he (hcost r) (by simpa only [pow_two] using hle.trans hrow)
    let Z := univ.filter fun s => cost p r s ≤ η
    have hZ : Z.image p ⊆ S.filter (fun a => ∃ c∈S, dh (p r*a) c ≤ η) := by
      intro a ha
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨memS s, p (nearIndex p r s), memS _, (mem_filter.mp hs).2⟩
    rw [hS]
    apply hh.trans
    have hn := card_le_card hZ
    rw [card_image_of_injective _ hinj] at hn
    exact_mod_cast hn
  simpa only [hS] using roundGroup S B η he he' h1 hsub hmany hsepS hsq hcl

end
end E713.Latin.RowRounding
