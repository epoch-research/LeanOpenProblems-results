import Submission.PencilsChart

/-! # Counting codegrees, pencil conflicts and uncovered points

All pair sums are ordered, consistently with `E713.excess`.
-/
namespace E713.Pencils
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev mass := ∑ a, (N G a).card
abbrev errorTerm (a b : V) := if a = b then 0 else cg G a b - 1
abbrev deficit (M : ℕ) := ∑ a, (M - (N G a).card)

lemma cg_self (a : V) : cg G a a = (N G a).card := by simp [cg, N]
lemma cg_comm (a b : V) : cg G a b = cg G b a := by simp only [cg, inter_comm]

lemma sum_neighbors (a : V) (f : V → ℕ) :
    ∑ b ∈ N G a, f b = ∑ b, if G.Adj a b then f b else 0 := by
  rw [← sum_filter]; congr 1; ext; simp [N]

lemma swap_neighbors (f : V → V → ℕ) :
    ∑ a, ∑ b ∈ N G a, f a b = ∑ b, ∑ a ∈ N G b, f a b := by
  simp_rw [sum_neighbors]; rw [sum_comm]; simp only [adj_comm]

/-- Weighted number of flags consisting of a line and an ordered pair on it (with repeats). -/
lemma wedges (f : V → V → ℕ) :
    ∑ l, ∑ i ∈ N G l, ∑ j ∈ N G l, f i j = ∑ i, ∑ j, cg G i j * f i j := by
  have cg' (i j) : cg G i j = ∑ l, if G.Adj i l ∧ G.Adj j l then 1 else 0 := by
    rw [cg, sum_boole]; congr 1; ext; simp
  have inn (l) : ∑ i ∈ N G l, ∑ j ∈ N G l, f i j =
      ∑ i, ∑ j, if G.Adj i l ∧ G.Adj j l then f i j else 0 := by
    rw [sum_neighbors]; apply sum_congr rfl; intro i _
    by_cases hi : G.Adj i l <;> simp [sum_neighbors, G.adj_comm l, hi]
  simp_rw [inn, cg', sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]

lemma secondMoment : ∑ i, (N G i).card^2 = ∑ i, ∑ j, cg G i j := by
  simpa [sq] using wedges G (fun _ _ => 1)

lemma bounded_broadcast {M : ℕ} (deg : ∀ x, (N G x).card ≤ M) (f : V → ℕ) :
    ∑ i, ∑ r ∈ N G i, f r ≤ M * ∑ r, f r := by
  rw [swap_neighbors G (fun _ r => f r), mul_sum]
  apply sum_le_sum; intro r _; simpa using Nat.mul_le_mul_right (f r) (deg r)

lemma total_cost {M : ℕ} (deg : ∀ x, (N G x).card ≤ M) :
    ∑ i, ∑ j, pairCost G i j ≤ 2*M^2*excess G 1 := by
  let A (r t : V) := (multiple G r t).card
  have hA (r t) : A r t ≤ 2 * errorTerm G r t := by
    by_cases he : r = t
    · simp [A, multiple, he, errorTerm]
    by_cases hm : 1 < cg G r t
    · simp only [A, multiple, if_pos (show r ≠ t ∧ 1 < cg G r t from ⟨he, hm⟩), errorTerm, if_neg he]
      change cg G r t ≤ _; omega
    · simp [A, multiple, hm]
  calc
    _ = ∑ i, ∑ r ∈ N G i, ∑ j, ∑ t ∈ N G j, A r t := by
      apply sum_congr rfl; intro i _; apply sum_comm
    _ ≤ M * ∑ r, ∑ j, ∑ t ∈ N G j, A r t := bounded_broadcast G deg _
    _ ≤ M * ∑ r, M * ∑ t, A r t := Nat.mul_le_mul_left _ (sum_le_sum fun r _ => bounded_broadcast G deg _)
    _ ≤ M * ∑ r, M * ∑ t, 2 * errorTerm G r t := by
      gcongr with r _ t _; exact hA r t
    _ = _ := by simp only [← mul_sum, excess, errorTerm]; ring

lemma upperMoment : ∑ i, (N G i).card^2 ≤ (Fintype.card V)^2 + mass G + excess G 1 := by
  have h (a b) : cg G a b ≤ 1 + (if a = b then (N G a).card else 0) + errorTerm G a b := by
    by_cases e : a = b
    · subst b; simp [cg_self, errorTerm]
    · simp only [if_neg e, add_zero, errorTerm]; omega
  rw [secondMoment]
  exact (sum_le_sum fun a _ => sum_le_sum fun b _ => h a b).trans_eq (by
    simp [sum_add_distrib, excess, errorTerm, sq, mass])

lemma missing_total {M : ℕ} (deg : ∀ x, (N G x).card ≤ M) :
    (∑ i, (missing G i).card) + (Fintype.card V)*M^2 ≤
      (Fintype.card V)^2 + 2*M*deficit G M + Fintype.card V*M + excess G 1 := by
  have h (a b) : (if cg G a b = 0 then 1 else 0) + cg G a b ≤
      1 + (if a = b then (N G a).card else 0) + errorTerm G a b := by
    by_cases z : cg G a b = 0
    · simp only [z, if_true, add_zero]; omega
    · simp only [if_neg z, zero_add]; by_cases e : a = b
      · subst b; simp [errorTerm, cg_self]
      · simp only [if_neg e, add_zero, errorTerm]; omega
  have tot := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ) (fun b _ => h a b))
  simp only [sum_add_distrib, sum_boole, ← secondMoment, sum_const, card_univ,
    smul_eq_mul, mul_one, sum_ite_eq, mem_univ, if_true, ← sq] at tot
  have lo (a) : M^2 ≤ (N G a).card^2 + 2*M*(M-(N G a).card) := by
    have := Nat.sub_add_cancel (deg a); nlinarith [sq_nonneg (M-(N G a).card)]
  have lower := sum_le_sum (s := univ) fun a _ => lo a
  simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum] at lower
  have dm := sum_le_sum (s := univ) fun a _ => deg a
  simp only [sum_const, card_univ, smul_eq_mul] at dm
  change (∑ i, (missing G i).card) + _ ≤ _ + _ + excess G 1 at tot
  change _ ≤ _ + 2*M*deficit G M at lower
  omega

end
end E713.Pencils
