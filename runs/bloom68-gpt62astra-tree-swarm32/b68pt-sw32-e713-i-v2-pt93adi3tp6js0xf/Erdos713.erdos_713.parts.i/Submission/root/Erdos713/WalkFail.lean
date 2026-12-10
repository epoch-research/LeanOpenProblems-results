import Submission.Erdos713.RegularWalks

/-! Uniform-pair and uniform-two-walk consequences of the stability residual. -/
open Finset SimpleGraph
open scoped BigOperators Classical
namespace Lac713.Stability
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}

noncomputable def pairDev (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : ℝ :=
  ∑ x, ∑ z, |((cn G x z).card:ℝ)-t|

lemma pairDev_bound (P : Profile G L) (t r : ℝ) (hr : 0 ≤ r) :
    2*r*pairDev G t ≤ (Fintype.card V:ℝ)^2*r^2 + cleanVar P t + 2*r*badMass G P.clean := by
  classical
  have h (x z : V) : 2*r*|((cn G x z).card:ℝ)-t| ≤ r^2+(g P x z-t)^2+
      2*r*(if P.clean x z then 0 else ((cn G x z).card:ℝ)) := by
    have hsq := sq_nonneg (|g P x z-t|-r)
    rw [sub_sq, sq_abs] at hsq
    by_cases hp : P.clean x z
    · simp only [g, cleanC, hp, ↓reduceIte, mul_zero, add_zero] at hsq ⊢; linarith
    · simp only [g, cleanC, hp, ↓reduceIte, card_empty, Nat.cast_zero] at hsq ⊢
      have htri' : |((cn G x z).card:ℝ)-t| ≤ ((cn G x z).card:ℝ)+|0-t| := by
        simpa using abs_sub_le ((cn G x z).card:ℝ) 0 t
      linarith only [hsq, mul_le_mul_of_nonneg_left htri' (show 0≤2*r by positivity)]
  have H := Finset.sum_le_sum (s := (univ : Finset V)) fun x _ =>
    Finset.sum_le_sum (s := (univ : Finset V)) fun z _ => h x z
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at H
  unfold pairDev cleanVar badMass; linarith only [H]

/-- An ordered walk fails if its prospective local clone tube is atypical or loses too much
at its other endpoint. -/
def fail (P : Profile G L) (t s : ℕ) (y x z : V) : Prop :=
  ¬ (t ≤ (P.tube y z).card + s ∧ (P.tube y z).card ≤ t+s ∧
    ((P.tube y z) \ G.neighborFinset x).card ≤ s)

noncomputable def failMass (P : Profile G L) (t s : ℕ) : ℝ := open scoped Classical in
  ∑ y, ∑ z ∈ G.neighborFinset y, ∑ x ∈ G.neighborFinset y, if fail P t s y x z then 1 else 0

private lemma tail_walk {c t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hbad : s ≤ 2*|c-t|) :
    s^2*c ≤ (4*t+2*s)*(c-t)^2 := by
  have h1 := mul_self_le_mul_self hs hbad
  have h2 : c ≤ t+|c-t| := by linarith only [le_abs_self (c-t)]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
  have h4 := mul_le_mul_of_nonneg_left h1 ht
  have h5 := mul_le_mul_of_nonneg_left hbad (mul_nonneg hs (abs_nonneg (c-t)))
  have h6 := sq_abs (c-t)
  nlinarith only [h3,h4,h5,congrArg (fun a : ℝ => t*a) h6,congrArg (fun a : ℝ => s*a) h6]

private lemma fail_budget_pair (P : Profile G L) (t s : ℕ) (x z : V) :
      (s:ℝ)^2 * (∑ y ∈ cn G x z, if fail P t s y x z then (1:ℝ) else 0) ≤
        (4*(t:ℝ)+2*s)*(g P x z - t)^2 +
        2*(s:ℝ)*∑ y ∈ cleanC P x z, (((P.tube y z).card:ℝ)-g P x z) +
        (s:ℝ)^2*(open scoped Classical in if P.clean x z then 0 else ((cn G x z).card:ℝ)) := by
  classical
  let c : ℕ := (cn G x z).card
  have hcnt : (∑ y ∈ cn G x z, if fail P t s y x z then (1:ℝ) else 0) ≤ (c:ℝ) := by
    simpa only [c, sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum (s := cn G x z)
      (fun y _ => show (if fail P t s y x z then (1:ℝ) else 0) ≤ 1 by split <;> norm_num)
  have hx : 0 ≤ (4*(t:ℝ)+2*s)*(g P x z-(t:ℝ))^2 := by positivity
  have hgap : 0 ≤ ∑ y ∈ cleanC P x z, (((P.tube y z).card:ℝ)-g P x z) :=
    Finset.sum_nonneg fun y hy => sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card (cleanC_subset_tube P hy))
  by_cases hp : P.clean x z
  · have he : cleanC P x z = cn G x z := by simp [cleanC, hp]
    have hg : g P x z = (c:ℝ) := by simp [g, he, c]
    simp only [hp, ↓reduceIte, mul_zero, add_zero, hg, he] at hgap hx ⊢
    by_cases hm : (s:ℝ) ≤ 2*|(c:ℝ)-t|
    · have ht := tail_walk (by positivity) (by positivity) hm
      linarith only [mul_le_mul_of_nonneg_left hcnt (sq_nonneg (s:ℝ)), ht,
        mul_nonneg (show (0:ℝ) ≤ 2*s by positivity) hgap]
    · simp only [not_le] at hm
      rw [Finset.mul_sum, Finset.mul_sum]
      apply le_add_of_nonneg_of_le hx
      apply Finset.sum_le_sum
      intro y hy
      have hsub : cn G x z ⊆ P.tube y z := he ▸ cleanC_subset_tube P (he ▸ hy : y ∈ cleanC P x z)
      have hc : c ≤ (P.tube y z).card := Finset.card_le_card hsub
      have hc' : (c:ℝ) ≤ (P.tube y z).card := by exact_mod_cast hc
      have hcut : ((P.tube y z) \ G.neighborFinset x).card + c ≤ (P.tube y z).card := by
        have hbin := Finset.card_sdiff_add_card_inter (P.tube y z) (G.neighborFinset x)
        have hsub' : cn G x z ⊆ P.tube y z ∩ G.neighborFinset x := fun w hw =>
          Finset.mem_inter.mpr ⟨hsub hw, (Finset.mem_inter.mp hw).1⟩
        have := Finset.card_le_card hsub'
        dsimp [c]; omega
      have hδn : 0 ≤ 2*(s:ℝ)*(((P.tube y z).card : ℝ)-c) := by positivity
      by_cases hf : fail P t s y x z
      · simp only [hf, ↓reduceIte, mul_one]
        apply le_of_not_gt
        intro hcontra
        have heT : 2*(((P.tube y z).card:ℝ)-c) < (s:ℝ) := by
          apply lt_of_not_ge; intro h
          linarith only [hcontra, mul_le_mul_of_nonneg_left h (show 0≤(s:ℝ) by positivity)]
        have hsub1 := le_abs_self ((c:ℝ)-t)
        have hsub2 := neg_abs_le ((c:ℝ)-t)
        apply hf
        refine ⟨?_, ?_, ?_⟩
        · exact_mod_cast (show (t:ℝ) ≤ (P.tube y z).card+(s:ℝ) by linarith only [hsub2, hm, hc', Nat.cast_nonneg (α:=ℝ) s])
        · exact_mod_cast (show ((P.tube y z).card : ℝ) ≤ (t:ℝ)+s by linarith only [heT, hsub1, hm])
        · have hcut' : (((P.tube y z) \ G.neighborFinset x).card:ℝ) + c ≤ (P.tube y z).card := by exact_mod_cast hcut
          exact_mod_cast (show (((P.tube y z) \ G.neighborFinset x).card : ℝ) ≤ s by linarith only [heT, hcut', Nat.cast_nonneg (α:=ℝ) s])
      · simpa [hf] using hδn
  · simp only [hp, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left hcnt (sq_nonneg (s:ℝ))).trans
      (le_add_of_nonneg_left (add_nonneg hx (mul_nonneg (show (0:ℝ) ≤ 2*s by positivity) hgap)))

lemma failMass_bound (P : Profile G L) (t s : ℕ) :
    (s:ℝ)^2 * failMass P t s ≤ (4*(t:ℝ)+2*s)*cleanVar P t +
      2*(s:ℝ)*tubeGap P + (s:ℝ)^2*badMass G P.clean := by
  classical
  have H := Finset.sum_le_sum (s := (univ : Finset V)) fun x _ =>
    Finset.sum_le_sum (s := (univ : Finset V)) fun z _ => fail_budget_pair P t s x z
  simp only [sum_add_distrib, ← mul_sum] at H
  rw [cn_swap (f := fun x y z => if fail P t s y x z then 1 else 0)] at H
  have hcenter (y : V) : (∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y,
      if fail P t s y x z then (1:ℝ) else 0) =
      ∑ z ∈ G.neighborFinset y, ∑ x ∈ G.neighborFinset y, if fail P t s y x z then 1 else 0 := sum_comm
  simpa only [hcenter, failMass, cleanVar, tubeGap, badMass] using H

end Lac713.Stability
