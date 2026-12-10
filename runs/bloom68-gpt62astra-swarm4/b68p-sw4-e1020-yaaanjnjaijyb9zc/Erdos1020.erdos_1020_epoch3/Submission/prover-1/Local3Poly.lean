import Submission.Local3Base

/-! # Coefficientwise reduction for the local triple frame

At `s = x + 3`, the scaled contribution of each edge, on either side of `Goal`,
becomes a polynomial in `x` with natural coefficients. The six certificate rows
are its coefficients in degrees `0` through `5`, divided in each degree by a
common factor. Thus they can be checked independently of `s`.
-/

namespace Erdos1020.Local3
open Finset

/-- Rows are degrees; columns are `(card, width)` in the order
`(2,0), (2,1), (2,2), (3,1), (3,2), (3,3)`. -/
private def table : Fin 6 → Fin 6 → ℕ := ![
  ![56, 56, 56, 27, 27, 27],
  ![292, 404, 572, 153, 234, 396],
  ![504, 1088, 2300, 288, 747, 2151],
  ![48, 216, 760, 30, 174, 921],
  ![0, 16, 124, 0, 15, 189],
  ![0, 0, 8, 0, 0, 15]]

private def classCoeff (j : Fin 6) : ℕ → ℕ → ℕ
  | 2, 0 => table j 0
  | 2, 1 => table j 1
  | 2, 2 => table j 2
  | 3, 1 => table j 3
  | 3, 2 => table j 4
  | 3, 3 => table j 5
  | _, _ => 0

/-- The contribution of `e` to row `j` of the finite certificate. -/
def weightedCoeff (j : Fin 6) (e : Edge) : ℕ := classCoeff j e.card (width e)

/-- The row bounds: the sum of the corresponding coefficients over all triples. -/
def boundCoeff (j : Fin 6) : ℕ := ![4455, 40554, 147393, 44559, 6723, 405] j

-- Restrict the finite computations to the two uniform layers on the eleven vertices.
private lemma pair_widths : ∀ e ∈ (univ : Edge).powersetCard 2,
    width e ∈ ({0, 1, 2} : Finset ℕ) := by
  have hc : (((univ : Edge).powersetCard 2).filter fun e ↦
      width e ∉ ({0, 1, 2} : Finset ℕ)) = ∅ := by decide
  simpa only [not_not] using filter_eq_empty_iff.mp hc

private lemma triple_widths : ∀ e ∈ triplesU, width e ∈ ({1, 2, 3} : Finset ℕ) := by
  have hc : (triplesU.filter fun e ↦ width e ∉ ({1, 2, 3} : Finset ℕ)) = ∅ := by decide
  simpa only [not_not] using filter_eq_empty_iff.mp hc

private lemma triple_counts :
    (triplesU.filter (width · = 1)).card = 30 ∧
    (triplesU.filter (width · = 2)).card = 108 ∧
    (triplesU.filter (width · = 3)).card = 27 := by decide

private lemma triple_total (j : Fin 6) : (∑ e ∈ triplesU, weightedCoeff j e) = boundCoeff j := by
  calc
    _ = ∑ e ∈ triplesU, classCoeff j 3 (width e) :=
      sum_congr rfl fun e he ↦ by rw [weightedCoeff, (mem_powersetCard.mp he).2]
    _ = ∑ v ∈ ({1, 2, 3} : Finset ℕ),
          (triplesU.filter (width · = v)).card * classCoeff j 3 v := by
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using
        (sum_fiberwise_of_maps_to' triple_widths (classCoeff j 3)).symm
    _ = boundCoeff j := by
      simp [triple_counts.1, triple_counts.2.1, triple_counts.2.2]
      fin_cases j <;> decide

/-- Restore the degree factors and evaluate the six coefficients at `x`. -/
private def evalCoeffs (x : ℕ) (f : Fin 6 → ℕ) : ℕ :=
  ∑ j, (![36, 6, 1, 1, 1, 1] j * x ^ j.val) * f j

private lemma eval_mono (x : ℕ) {f g : Fin 6 → ℕ} (h : ∀ j, f j ≤ g j) :
    evalCoeffs x f ≤ evalCoeffs x g :=
  sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (h j)

private lemma six_choose_three (n : ℕ) : 6 * (n + 2).choose 3 = n * (n + 1) * (n + 2) := by
  simpa [Nat.descFactorial, Nat.factorial, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    using (Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3).symm

private lemma two_choose_two (n : ℕ) : 2 * (n + 2).choose 2 = (n + 1) * (n + 2) := by
  simpa [Nat.descFactorial, Nat.factorial]
    using (Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2).symm

private lemma six_choose_diff (s : ℕ) :
    6 * ((3*s+2).choose 2 - (2*s+2).choose 2) = 3 * (s * (5*s+3)) := by
  have h : 2 * (3*s+2).choose 2 = 2 * (2*s+2).choose 2 + s * (5*s+3) := by
    rw [two_choose_two, two_choose_two]
    ring
  omega

-- The polynomial identities on individual edges. Working at `x + 3` also
-- removes the truncated subtractions in the definition of `weight`.
private lemma eval_pair (x : ℕ) {e : Edge} (he : e.card = 2) :
    evalCoeffs x (fun j ↦ weightedCoeff j e) =
      (6 * (2*(x+3)+2).choose 3) * weight (x+3) (width e) := by
  have hw := pair_widths e (mem_powersetCard.mpr ⟨subset_univ _, he⟩)
  simp only [mem_insert, mem_singleton] at hw
  rw [six_choose_three]
  rcases hw with hw | hw | hw <;>
    simp [evalCoeffs, Fin.sum_univ_succ, weightedCoeff, he, hw, classCoeff, table, weight] <;> ring

private lemma eval_triple (x : ℕ) {e : Edge} (he : e ∈ triplesU) :
    evalCoeffs x (fun j ↦ weightedCoeff j e) =
      (6 * ((3*(x+3)+2).choose 2 - (2*(x+3)+2).choose 2)) * weight (x+3) (width e) := by
  have hc := (mem_powersetCard.mp he).2
  have hw := triple_widths e he
  simp only [mem_insert, mem_singleton] at hw
  rw [six_choose_diff]
  rcases hw with hw | hw | hw <;>
    simp [evalCoeffs, Fin.sum_univ_succ, weightedCoeff, hc, hw, classCoeff, table, weight] <;> ring

private lemma eval_family (x : ℕ) {S : Finset Edge} {c : ℕ}
    (h : ∀ e ∈ S, evalCoeffs x (fun j ↦ weightedCoeff j e) = c * weight (x+3) (width e)) :
    evalCoeffs x (fun j ↦ ∑ e ∈ S, weightedCoeff j e) = c * ∑ e ∈ S, weight (x+3) (width e) := by
  calc
    _ = ∑ e ∈ S, evalCoeffs x (fun j ↦ weightedCoeff j e) := by
      simp only [evalCoeffs, mul_sum]
      exact sum_comm
    _ = _ := by rw [mul_sum]; exact sum_congr rfl h

/-- The six finite row inequalities suffice for the binomial-weight bound at every `s ≥ 3`. -/
theorem goal_of_coeff {L R : Finset Edge} (h : Admissible L R)
    (hc : ∀ j : Fin 6, (∑ e ∈ L ∪ R, weightedCoeff j e) ≤ boundCoeff j)
    (s : ℕ) (hs : 3 ≤ s) : Goal L R s := by
  have hd : Disjoint L R := disjoint_left.mpr fun e heL heR ↦ by
    have := h.pairs e heL
    have := h.triples e heR
    omega
  have hsub : R ⊆ triplesU := fun e he ↦ mem_powersetCard.mpr ⟨subset_univ _, h.triples e he⟩
  have hmiss (j : Fin 6) :
      (∑ e ∈ L, weightedCoeff j e) ≤ ∑ e ∈ triplesU \ R, weightedCoeff j e := by
    have hj := hc j
    rw [sum_union hd, ← triple_total j, ← sum_sdiff hsub] at hj
    exact Nat.le_of_add_le_add_right hj
  obtain ⟨x, rfl⟩ : ∃ x, s = x + 3 := ⟨s - 3, by omega⟩
  have hle := eval_mono x hmiss
  rw [eval_family x (fun e he ↦ eval_pair x (h.pairs e he)),
      eval_family x (S := triplesU \ R) (fun e he ↦ eval_triple x (mem_sdiff.mp he).1)] at hle
  exact Nat.le_of_mul_le_mul_left (by simpa only [mul_assoc] using hle) (by decide : 0 < 6)

end Erdos1020.Local3
