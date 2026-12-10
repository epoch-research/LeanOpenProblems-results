import FormalConjecturesUtil

/-! # Disjoint-support keys: ordered representation rows and independent-product baselines -/
namespace Erdos66.ChartRows
open Finset AdditiveCombinatorics
noncomputable section
open scoped Classical
variable {K : Type*}
private lemma sum_matrix {U V E : Type*} (I : Finset U) (J : Finset V) (D : Finset E)
    (f : U → E → ℝ) (g : V → E → ℝ) :
    (∑ k ∈ I, ∑ l ∈ J, ∑ ab ∈ D, f k ab * g l ab) =
      ∑ ab ∈ D, (∑ k ∈ I, f k ab) * (∑ l ∈ J, g l ab) := by
  simp_rw [sum_comm (s := J) (t := D)]
  rw [sum_comm (s := I) (t := D)]
  simp_rw [sum_mul, mul_sum]

namespace Mask

/-- Disjoint-support specialization. `none` means the point cannot be selected at all. -/
def value (v : K → ℝ) : Option K → ℝ
  | some k => v k
  | none => 0

def bit (x : K → Bool) (k : K) : ℝ := if x k then 1 else 0

def realize (key : ℕ → Option K) (x : K → Bool) : Set ℕ :=
  {n | ∃ k, key n = some k ∧ x k = true}

def edge (key : ℕ → Option K) (D : Finset (ℕ × ℕ)) (k l : K) : ℕ :=
  (D.filter fun ab => key ab.1 = some k ∧ key ab.2 = some l).card

/-- Per-key coverage needed from the selected finite vertex sets; impossible points are skipped. -/
def Covers (I : Finset K) (v : Option K) : Prop := ∀ k, v = some k → k ∈ I

private lemma assignment (I : Finset K) (x : K → ℝ) (v : Option K) (h : Covers I v) :
    ∑ k ∈ I, (if v = some k then x k else 0) = value x v := by
  cases v with
  | none => simp [value]
  | some a => simp [value,h a rfl]

lemma edge_cast (key : ℕ → Option K) (D : Finset (ℕ × ℕ)) (k l : K) :
    (edge key D k l : ℝ) = ∑ ab ∈ D,
      (if key ab.1 = some k ∧ key ab.2 = some l then 1 else 0) := by
  simp only [edge, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem sum_edge_value (key : ℕ → Option K) (x y : K → ℝ) (D : Finset (ℕ × ℕ))
    (I J : Finset K) (hI : ∀ ab ∈ D, Covers I (key ab.1)) (hJ : ∀ ab ∈ D, Covers J (key ab.2)) :
    (∑ k ∈ I, ∑ l ∈ J, (edge key D k l : ℝ) * x k * y l) =
      ∑ ab ∈ D, value x (key ab.1) * value y (key ab.2) := by
  have fac (k l : K) (ab : ℕ × ℕ) :
      (if key ab.1 = some k ∧ key ab.2 = some l then 1 else 0) * x k * y l =
      (if key ab.1 = some k then x k else 0) * (if key ab.2 = some l then y l else 0) := by
    by_cases h₁ : key ab.1 = some k <;> by_cases h₂ : key ab.2 = some l <;> simp [h₁,h₂]
  simp_rw [edge_cast, sum_mul, fac]
  rw [sum_matrix I J D (fun k ab => if key ab.1 = some k then x k else 0)
    (fun l ab => if key ab.2 = some l then y l else 0)]
  apply sum_congr rfl; intro ab hab
  rw [assignment I x _ (hI _ hab), assignment J y _ (hJ _ hab)]

/-- The actual ordered row for a given activation mask. Compare with `sum_edge_value`
applied to the activation *probabilities*, which gives the corresponding independent baseline. -/
theorem sum_edge_bits (key : ℕ → Option K) (x : K → Bool) (D : Finset (ℕ × ℕ))
    (I J : Finset K) (hI : ∀ ab ∈ D, Covers I (key ab.1)) (hJ : ∀ ab ∈ D, Covers J (key ab.2)) :
    (∑ k ∈ I, ∑ l ∈ J, (edge key D k l : ℝ) * bit x k * bit x l) =
      ((D.filter fun ab => ab.1 ∈ realize key x ∧ ab.2 ∈ realize key x).card : ℝ) := by
  rw [sum_edge_value _ _ _ _ _ _ hI hJ]
  have hval (a : ℕ) : value (bit x) (key a) = if a ∈ realize key x then 1 else 0 := by
    cases h : key a with
    | none => simp [realize,h,value]
    | some k => simp [realize,h,value,bit]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hval]
  apply sum_congr rfl; intro ab _
  simp [mul_ite, ← ite_and, and_comm]

theorem sum_edge_bits_eq_sumRep (key : ℕ → Option K) (x : K → Bool) (n : ℕ)
    (I : Finset K) (hI : ∀ a ≤ n, Covers I (key a)) :
    (∑ k ∈ I, ∑ l ∈ I, (edge key (antidiagonal n) k l : ℝ) * bit x k * bit x l) =
      (sumRep (realize key x) n : ℝ) := by
  rw [sumRep_def]
  apply sum_edge_bits
  · intro ab hab; exact hI _ (by obtain := mem_antidiagonal.mp hab; omega)
  · intro ab hab; exact hI _ (by obtain := mem_antidiagonal.mp hab; omega)

/-- Mass on the off-diagonal part of an ordered weighted graph. The vertices may
be oriented in either order; no assumption on symmetry or a linear order on keys. -/
def off (I : Finset K) (w : K → K → ℝ) (v : K → ℝ) : ℝ :=
  ∑ k ∈ I, ∑ l ∈ I.erase k, w k l * v k * v l

def diag (I : Finset K) (w : K → K → ℝ) (v : K → ℝ) : ℝ :=
  ∑ k ∈ I, w k k * v k * v k

lemma sum_split (I : Finset K) (w : K → K → ℝ) (v : K → ℝ) :
    (∑ k ∈ I, ∑ l ∈ I, w k l * v k * v l) = off I w v + diag I w v := by
  rw [off, diag, ← sum_add_distrib]
  apply sum_congr rfl; intro k hk
  exact (sum_erase_add _ _ hk).symm

lemma diag_mem_Icc (I : Finset K) (w : K → K → ℝ) (v : K → ℝ)
    (hw : ∀ k ∈ I, 0 ≤ w k k) (hv : ∀ k ∈ I, v k ∈ Set.Icc (0 : ℝ) 1) :
    diag I w v ∈ Set.Icc 0 (∑ k ∈ I, w k k) := by
  constructor
  · exact sum_nonneg fun k hk => mul_nonneg (mul_nonneg (hw k hk) (hv k hk).1) (hv k hk).1
  · apply sum_le_sum; intro k hk
    calc w k k * v k * v k ≤ w k k * v k :=
          mul_le_of_le_one_right (mul_nonneg (hw k hk) (hv k hk).1) (hv k hk).2
      _ ≤ w k k := mul_le_of_le_one_right (hw k hk) (hv k hk).2

/-- An off-diagonal concentration estimate incurs at most the deterministic sum
of the loop weights when converting it to a bound on the true representation count. -/
theorem sumRep_error_le_off_add_loops (key : ℕ → Option K) (x : K → Bool)
    (p : K → ℝ) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (I : Finset K) (hI : ∀ a ≤ n, Covers I (key a)) :
    let w : K → K → ℝ := fun k l => edge key (antidiagonal n) k l
    |(sumRep (realize key x) n : ℝ) -
      ∑ ab ∈ antidiagonal n, value p (key ab.1) * value p (key ab.2)| ≤
      |off I w (bit x) - off I w p| + ∑ k ∈ I, w k k := by
  intro w
  rw [← sum_edge_bits_eq_sumRep _ _ _ I hI,
    ← sum_edge_value key p p (antidiagonal n) I I
      (fun ab hab => hI _ (by obtain := mem_antidiagonal.mp hab; omega))
      (fun ab hab => hI _ (by obtain := mem_antidiagonal.mp hab; omega)),
    sum_split, sum_split]
  have hw (k) (_ : k ∈ I) : 0 ≤ w k k := by dsimp [w]; positivity
  have h₁ := diag_mem_Icc I w (bit x) hw (fun k _ => by unfold bit; split_ifs <;> norm_num)
  have h₂ := diag_mem_Icc I w p hw (fun k _ => hp k)
  change |(off I w (bit x) + diag I w (bit x)) - (off I w p + diag I w p)| ≤ _
  rw [add_sub_add_comm]
  have hdiag : |diag I w (bit x) - diag I w p| ≤ ∑ k ∈ I, w k k :=
    abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  exact (abs_add_le _ _).trans (add_le_add_right hdiag _)

end Mask
end
end Erdos66.ChartRows
