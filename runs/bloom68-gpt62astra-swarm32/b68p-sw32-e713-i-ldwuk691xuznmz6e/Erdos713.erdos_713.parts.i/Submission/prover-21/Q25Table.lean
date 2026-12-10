import Submission.Q25Iface
import Submission.AlmostLatinPad

/-! # Passing from an almost linear ordinary clan quotient to the Latin-frame inputs -/

open Finset Function
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace Erdos713.QuotTrim

variable {U V : Type*} [Fintype U] [Fintype V]

lemma card_meet (R : U → V → Prop) (x y : U) :
    (AlmostLatin.meet R x y).card = cd R x y := by
  have h : AlmostLatin.meet R x y = univ.filter fun z ↦ R x z ∧ R y z := by
    ext v; simp
  rw [h]; rfl

lemma notClean_iff (R : U → V → Prop) (x y : U) : ¬ AlmostLatin.Clean R x y ↔ x = y ∨ cd R x y ≠ 1 := by
  rw [AlmostLatin.Clean,card_meet]; tauto

lemma defects_eq (R : U → V → Prop) : AlmostLatin.defects R = badCount R := by
  unfold AlmostLatin.defects badCount
  simp_rw [notClean_iff]; rfl
lemma tail_eq (R : U → V → Prop) : AlmostLatin.tail R = badMass R := by
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [card_meet]
  by_cases h : AlmostLatin.Clean R x y
  · have hn := (notClean_iff R x y).not.mp (not_not.mpr h)
    simp [h, hn]
  · simp [h, (notClean_iff R x y).mp h]

/-- Inputs in `AlmostLatin` conventions. -/
theorem table_inputs {κ : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) {n : ℕ}
    {R : U → V → Prop} (hU : Fintype.card U = n) (hV : Fintype.card V = n)
    {q : ℝ} (hq : 0 < q) (hqn : q^2 = n) (hn : 2/tol κ ≤ q)
    (he : (1-tol κ)*n*q ≤ QuotTail.edgeMass R univ univ)
    (hm : (QuotTail.tailMass R 1:ℝ) ≤ tol κ*n^2)
    (hm' : (QuotTail.tailMass (swap R) 1:ℝ) ≤ tol κ*n^2) :
    ∃ (S : U → V → Prop) (d : ℕ), (∀ x y, S x y → R x y) ∧
      q ≤ d ∧ (d:ℝ) ≤ (1+κ)*q ∧
      (∀ u, (AlmostLatin.nh S u).card ≤ d) ∧ (∀ v, (AlmostLatin.nh (flip S) v).card ≤ d) ∧
      (1-κ)*n*q ≤ (∑ c, (AlmostLatin.nh (flip S) c).card : ℕ) ∧
      (AlmostLatin.defects S:ℝ) ≤ κ*n^2 ∧ (AlmostLatin.tail S:ℝ) ≤ κ*n^2 ∧
      (AlmostLatin.tail (flip S):ℝ) ≤ κ*n^2 := by
  rcases regularize hk hk1 hU hV hq hqn hn he hm hm' with ⟨S,d,hS,hd,hd',he,hp,hl,hb,ht⟩
  refine ⟨S,d,hS,hd,hd',hp,hl,?_,?_,?_,?_⟩
  · change _ ≤ (flags (swap S):ℝ)
    rw [flags_swap]
    exact (mul_le_mul_of_nonneg_left hd (mul_nonneg (sub_nonneg.mpr hk1) (Nat.cast_nonneg _))).trans he
  · rw [defects_eq]; exact hb.1
  · rw [tail_eq]; exact hb.2
  · rw [tail_eq]; exact ht.2

/-- Direct end-to-end bound for the actual extracted graph table, prior to opening
and deleting terminal-defect trajectories. -/
theorem large_graph_table [Nonempty U] [Nonempty V] {κ : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) {n : ℕ}
    {R : U → V → Prop} (hU : Fintype.card U = n) (hV : Fintype.card V = n)
    {q : ℝ} (hq : 0 < q) (hqn : q^2 = n) (hn : 2/tol κ ≤ q)
    (he : (1-tol κ)*n*q ≤ QuotTail.edgeMass R univ univ)
    (hm : (QuotTail.tailMass R 1:ℝ) ≤ tol κ*n^2)
    (hm' : (QuotTail.tailMass (swap R) 1:ℝ) ≤ tol κ*n^2) :
    ∃ (S : U → V → Prop) (d : ℕ) (o : U) (f : AlmostLatin.Triple V),
      (∀ x y, S x y → R x y) ∧ q ≤ d ∧ (d:ℝ) ≤ (1+κ)*q ∧
      (∀ i, (AlmostLatin.coords S o (AlmostLatin.vec f i)).card ≤ d) ∧
      (1-18*κ)*(d:ℝ)^2 ≤ (AlmostLatin.table S o f).card := by
  obtain ⟨S,d,hS,hd,hd',hp,hl,he',hdf,ht,ht'⟩ := table_inputs hk hk1 hU hV hq hqn hn he hm hm'
  obtain ⟨o,f,h⟩ := AlmostLatin.exists_table_dense S hU hV hp hl hq hqn hk.le hk1 hd hd' he' hdf ht ht'
  exact ⟨S,d,o,f,hS,hd,hd',fun i ↦ (AlmostLatin.coords_le S o _).trans (hl _),h⟩

end Erdos713.QuotTrim
#print axioms Erdos713.QuotTrim.large_graph_table