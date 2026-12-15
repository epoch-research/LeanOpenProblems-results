import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Truncated inclusion-exclusion with a bound for the divisor weights

The same polynomials will be used on the divisor indicators and on the
model values `1/p`. `Cost` records a bound for transferring the estimate
on individual monomials to a polynomial. Only products on disjoint sets
of variables are used.
-/

noncomputable section
namespace Erdos972.Sieve
open Finset

abbrev Vec := ℕ → ℝ
abbrev Weight := Vec → ℝ

def mon (s : Finset ℕ) : Weight := fun x => ∏ i ∈ s, x i

def sift (s : Finset ℕ) : Weight := fun x => ∏ i ∈ s, (1 - x i)

def elem (s : Finset ℕ) (n : ℕ) : Weight := ∑ t ∈ s.powersetCard n, mon t

def part (s : Finset ℕ) (n : ℕ) : Weight :=
  ∑ j ∈ range (n+1), (-1)^j * elem s j

def indexWt : Vec := fun p => p

/-- Upper bound on the absolute sum of coefficients weighted by the
corresponding products of indices. The dual formulation only needs
additivity, as all our polynomials have integer coefficients. -/
def Cost (s : Finset ℕ) (c : ℝ) (F : Weight) : Prop :=
  ∀ (L : Weight →+ ℝ) (b : ℝ), 0 ≤ b →
    (∀ t ⊆ s, |L (mon t)| ≤ b * mon t indexWt) → |L F| ≤ b * c

variable {s t : Finset ℕ} {c d : ℝ} {F G : Weight} {x : Vec}

lemma Cost.mono (hf : Cost s c F) (hl : c ≤ d) : Cost s d F := by
  intro L b hb h
  exact (hf L b hb h).trans (mul_le_mul_of_nonneg_left hl hb)

lemma Cost.neg (hf : Cost s c F) : Cost s c (-F) := by
  intro L b hb h
  rw [map_neg, abs_neg]
  exact hf L b hb h

lemma Cost.add (hf : Cost s c F) (hg : Cost s d G) : Cost s (c + d) (F + G) := by
  intro L b hb h
  rw [map_add, mul_add]
  exact (abs_add_le _ _).trans <| add_le_add (hf L b hb h) (hg L b hb h)

lemma Cost.mul (hf : Cost s c F) (hg : Cost t d G) (hc : 0 ≤ c) (hdis : Disjoint s t) :
    Cost (s ∪ t) (c*d) (F*G) := by
  intro L b hb h
  rw [← mul_assoc]
  refine hg (L.comp (AddMonoidHom.mulLeft F)) _ (mul_nonneg hb hc) ?_
  intro u hu
  simp only [AddMonoidHom.comp_apply]
  rw [mul_right_comm]
  have hnu : 0 ≤ mon u indexWt := prod_nonneg fun _ _ => Nat.cast_nonneg _
  refine hf (L.comp (AddMonoidHom.mulRight (mon u))) _ (mul_nonneg hb hnu) ?_
  intro v hv
  have hdis' := disjoint_of_subset_right hu (disjoint_of_subset_left hv hdis)
  have hm : mon (v ∪ u) = mon v * mon u := by
    ext z
    exact prod_union hdis'
  have h' := h _ (union_subset_union hv hu)
  rw [hm, Pi.mul_apply, mul_comm (mon v indexWt), ← mul_assoc] at h'
  exact h'

lemma cost_elem (s : Finset ℕ) (n : ℕ) : Cost s (elem s n indexWt) (elem s n) := by
  intro L b _ h
  rw [elem, map_sum, sum_apply, mul_sum]
  exact (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun t ht =>
    h _ (mem_powersetCard.mp ht).1

lemma cost_part_sum (s : Finset ℕ) (n : ℕ) :
    Cost s (∑ j ∈ range (n+1), elem s j indexWt) (part s n) := by
  intro L b hb h
  rw [part, map_sum, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun j _ => ?_
  rcases neg_one_pow_eq_or Weight j with he|he
  · rw [he, one_mul]
    exact cost_elem s j L b hb h
  · rw [he, neg_one_mul]
    exact (cost_elem s j).neg L b hb h

@[simp] lemma elem_zero (s : Finset ℕ) : elem s 0 = 1 := by
  ext y
  simp [elem, mon]

@[simp] lemma elem_succ_empty (n : ℕ) : elem ∅ (n+1) = 0 := by
  simp [elem, powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < n + 1 by simp)]

lemma elem_insert {i : ℕ} (hi : i ∉ s) (n : ℕ) (x : Vec) :
    elem (insert i s) (n+1) x = elem s (n+1) x + x i * elem s n x := by
  have hout : ∀ j, ∀ t ∈ s.powersetCard j, i ∉ t :=
    fun _ _ ht h => hi ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (s.powersetCard (n+1)) ((s.powersetCard n).image (insert i)) := by
    rw [disjoint_left]
    intro t ht hu
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    exact hout _ _ ht (mem_insert_self ..)
  have hi' : Set.InjOn (insert i) (s.powersetCard n : Set (Finset ℕ)) := by
    intro t ht u hu he
    have hh := congrArg (fun a => erase a i) he
    simpa only [erase_insert (hout _ _ ht), erase_insert (hout _ _ hu)] using hh
  simp only [elem, sum_apply, powersetCard_succ_insert hi, sum_union hd, sum_image hi', mul_sum,
    add_right_inj]
  exact sum_congr rfl fun t ht => prod_insert (hout _ _ ht)

lemma elem_nonneg (hx : ∀ i ∈ s, 0 ≤ x i) (n : ℕ) : 0 ≤ elem s n x := by
  rw [elem, sum_apply]
  exact sum_nonneg fun _ ht => prod_nonneg fun i hi => hx i ((mem_powersetCard.mp ht).1 hi)

/-- Estimate the next elementary symmetric sum in terms of the previous one. -/
lemma succ_mul_elem_le (hx : ∀ i ∈ s, 0 ≤ x i) (n : ℕ) :
    ((n : ℝ) + 1) * elem s (n+1) x ≤ (∑ i ∈ s, x i) * elem s n x := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert i s hi ih =>
    have hx' : ∀ j ∈ s, 0 ≤ x j := fun _ hj => hx _ (mem_insert_of_mem hj)
    have hi' := hx i (mem_insert_self ..)
    rw [elem_insert hi, sum_insert hi]
    cases n with
    | zero =>
      have hb := ih hx' 0
      simp only [Nat.cast_zero, zero_add, one_mul, elem_zero, Pi.one_apply, mul_one] at *
      linarith
    | succ n =>
      have hb := ih hx' (n+1)
      have hc := mul_le_mul_of_nonneg_left (ih hx' n) hi'
      have he := mul_nonneg (sq_nonneg (x i)) (elem_nonneg hx' n)
      rw [elem_insert hi n]
      push_cast at hb ⊢
      linarith only [hb, hc, he]

lemma elem_succ_le (hx : ∀ i ∈ s, 0 ≤ x i) (n : ℕ) :
    elem s (n+1) x ≤ (∑ i ∈ s, x i) * elem s n x := by
  refine le_trans ?_ (succ_mul_elem_le hx n)
  exact le_mul_of_one_le_left (elem_nonneg hx _) (by simp)

lemma elem_sum_le (hx : ∀ i ∈ s, 0 ≤ x i) (n : ℕ) :
    (∑ j ∈ range (n+1), elem s j x) ≤ (1 + ∑ i ∈ s, x i)^n := by
  have h₁ := sum_nonneg hx
  induction n with
  | zero => simp
  | succ n ih =>
    have h₂ : elem s n x ≤ (1 + ∑ i ∈ s, x i)^n := by
      refine le_trans ?_ ih
      exact single_le_sum (f := fun j => elem s j x) (fun j _ => elem_nonneg hx j)
        (self_mem_range_succ _)
    rw [sum_range_succ, pow_succ', add_mul, one_mul]
    exact add_le_add ih <| (elem_succ_le hx n).trans (mul_le_mul_of_nonneg_left h₂ h₁)

lemma cost_part (s : Finset ℕ) (n : ℕ) :
    Cost s ((1 + ∑ i ∈ s, (i : ℝ))^n) (part s n) :=
  (cost_part_sum s n).mono <| elem_sum_le (fun _ _ => Nat.cast_nonneg _) _

lemma cost_last (s : Finset ℕ) (n : ℕ) :
    Cost s ((1 + ∑ i ∈ s, (i : ℝ))^n) (elem s n) := by
  apply (cost_elem s n).mono
  have h : ∀ i ∈ s, 0 ≤ indexWt i := fun _ _ => Nat.cast_nonneg _
  exact le_trans (single_le_sum (f := fun j => elem s j indexWt) (fun j _ => elem_nonneg h j)
    (self_mem_range_succ n)) (elem_sum_le h _)

@[simp] lemma part_zero (s : Finset ℕ) : part s 0 = 1 := by simp [part]

lemma part_succ (s : Finset ℕ) (n : ℕ) :
    part s (n+1) = part s n + (-1 : Weight)^(n+1) * elem s (n+1) :=
  sum_range_succ _ (n+1)

lemma part_succ_apply (s : Finset ℕ) (n : ℕ) (x : Vec) :
    part s (n+1) x = part s n x + (-1 : ℝ)^(n+1) * elem s (n+1) x := by
  simp only [part_succ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]

@[simp] lemma part_empty (n : ℕ) : part ∅ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [part_succ, ih]; simp

lemma part_insert {i : ℕ} (hi : i ∉ s) (n : ℕ) (x : Vec) :
    part (insert i s) (n+1) x = part s (n+1) x - x i * part s n x := by
  induction n with
  | zero =>
    rw [part_succ_apply, part_succ_apply, elem_insert hi]
    simp
    ring
  | succ n ih =>
    rw [part_succ_apply, ih, part_succ_apply s (n+1), elem_insert hi, part_succ_apply s n,
      pow_succ (-1 : ℝ) (n+1)]
    ring

lemma sift_nonneg (hx : ∀ i ∈ s, x i ≤ 1) : 0 ≤ sift s x :=
  prod_nonneg fun i hi => sub_nonneg.mpr (hx i hi)

lemma sift_le_one (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1) : sift s x ≤ 1 :=
  prod_le_one (fun i hi => sub_nonneg.mpr (hx i hi).2)
    (fun i hi => sub_le_self _ (hx i hi).1)

lemma part_direction (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ (-1 : ℝ)^n * (part s n x - sift s x) := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp [sift]
  | @insert i s hi ih =>
    cases n with
    | zero => simpa using sift_le_one hx
    | succ n =>
      have hx' : ∀ j ∈ s, x j ∈ Set.Icc (0 : ℝ) 1 :=
        fun _ hj => hx _ (mem_insert_of_mem hj)
      obtain ⟨h₀, h₁⟩ := hx i (mem_insert_self ..)
      have hsi : sift (insert i s) x = (1 - x i) * sift s x := prod_insert hi
      rw [part_insert hi, hsi, pow_succ]
      have ha := ih hx' (n+1)
      rw [pow_succ] at ha
      linarith only [ha, mul_nonneg h₀ (ih hx' n)]

/-- Bonferroni bounds; the last term controls the overestimate. -/
theorem sandwich (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : Even n) :
    sift s x ≤ part s n x ∧ part s n x - sift s x ≤ elem s n x := by
  have hA := part_direction hx n
  rw [hn.neg_one_pow, one_mul] at hA
  refine ⟨sub_nonneg.mp hA, ?_⟩
  cases n with
  | zero =>
    simpa using sift_nonneg (s := s) (x := x) (fun i hi => (hx i hi).2)
  | succ n =>
    rw [part_succ_apply, hn.neg_one_pow, one_mul]
    have hb := part_direction hx n
    have hc : (-1 : ℝ)^n = -1 := by
      have h := hn.neg_one_pow (α := ℝ)
      rwa [pow_succ, mul_neg_one, neg_eq_iff_eq_neg] at h
    rw [hc] at hb
    linarith

end Erdos972.Sieve
