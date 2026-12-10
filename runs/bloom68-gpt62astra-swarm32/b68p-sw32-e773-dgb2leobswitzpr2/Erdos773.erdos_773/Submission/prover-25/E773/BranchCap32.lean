import Mathlib

/-! # Counting branches with two heavy residues

The two residue periods need not be coprime. The pair of remainders is injective
on one lcm period; this is the only CRT input to the energy bound.
-/

namespace E773.Branch32

noncomputable section

open Finset
open scoped BigOperators

section Records

variable {α ι κ : Type*} {R X : Finset α} {A : Finset ι} {B : Finset κ}
variable {i : α → ι} {j : α → κ} {F : ι → ℝ} {G : κ → ℝ} {τ : ℝ}

/-- Counting version for arbitrary true records and arbitrary marginal tests `p,q`. -/
theorem card_records_le_filter_product {p : ι → Prop} {q : κ → Prop}
    [DecidablePred p] [DecidablePred q]
    (hi : ∀ x ∈ R, i x ∈ A) (hj : ∀ x ∈ R, j x ∈ B)
    (hinj : Set.InjOn (fun x => (i x, j x)) R)
    (htrue : ∀ x ∈ R, p (i x) ∧ q (j x)) :
    R.card ≤ (A.filter p).card * (B.filter q).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (i x, j x)) _ hinj
  intro x hx
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hi x hx, (htrue x hx).1⟩,
    mem_filter.mpr ⟨hj x hx, (htrue x hx).2⟩⟩

/-- An injective list of pairs charges each term of the product of sums at most once.
The two weights need only be nonnegative on the indicated marginal finsets. -/
theorem sum_mul_le_mul_sum_of_injOn {f : ι → ℝ} {g : κ → ℝ}
    (hi : ∀ x ∈ R, i x ∈ A) (hj : ∀ x ∈ R, j x ∈ B)
    (hinj : Set.InjOn (fun x => (i x, j x)) R)
    (hf : ∀ a ∈ A, 0 ≤ f a) (hg : ∀ b ∈ B, 0 ≤ g b) :
    (∑ x ∈ R, f (i x) * g (j x)) ≤ (∑ a ∈ A, f a) * (∑ b ∈ B, g b) := by
  classical
  let k (x : α) := (i x, j x)
  let w (z : ι × κ) := f z.1 * g z.2
  have hsub : R.image k ⊆ A ×ˢ B := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hi x hx, hj x hx⟩
  calc
    (∑ x ∈ R, f (i x) * g (j x)) = ∑ z ∈ R.image k, w z :=
      (sum_image (f := w) (g := k) hinj).symm
    _ ≤ ∑ z ∈ A ×ˢ B, w z := sum_le_sum_of_subset_of_nonneg hsub
      (fun z hz _ => mul_nonneg (hf _ (mem_product.mp hz).1) (hg _ (mem_product.mp hz).2))
    _ = _ := by rw [sum_product, sum_mul_sum]

/-- `R` may be any set of retained records, not necessarily the whole heavy set. -/
theorem card_heavy_records_le (hτ : 0 ≤ τ)
    (hi : ∀ x ∈ R, i x ∈ A) (hj : ∀ x ∈ R, j x ∈ B)
    (hinj : Set.InjOn (fun x => (i x, j x)) R)
    (htrue : ∀ x ∈ R, τ ≤ F (i x) ∧ τ ≤ G (j x)) :
    (R.card : ℝ) * τ ^ 4 ≤ (∑ a ∈ A, F a ^ 2) * (∑ b ∈ B, G b ^ 2) := by
  calc
    (R.card : ℝ) * τ ^ 4 = ∑ _x ∈ R, τ ^ 4 := by simp
    _ ≤ ∑ x ∈ R, F (i x) ^ 2 * G (j x) ^ 2 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hxF, hxG⟩ := htrue x hx
      rw [show τ ^ 4 = τ ^ 2 * τ ^ 2 by ring]
      exact mul_le_mul (pow_le_pow_left₀ hτ hxF 2) (pow_le_pow_left₀ hτ hxG 2)
        (sq_nonneg τ) (sq_nonneg _)
    _ ≤ _ := sum_mul_le_mul_sum_of_injOn hi hj hinj
      (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)

/-- The true records in a finite enumeration `X`. -/
def jointHeavy (X : Finset α) (i : α → ι) (j : α → κ) (F : ι → ℝ) (G : κ → ℝ)
    (τ : ℝ) : Finset α :=
  X.filter fun x => τ ≤ F (i x) ∧ τ ≤ G (j x)

@[simp] theorem mem_jointHeavy {x : α} :
    x ∈ jointHeavy X i j F G τ ↔ x ∈ X ∧ τ ≤ F (i x) ∧ τ ≤ G (j x) := mem_filter

/-- Joint heavy count for independent finite enumerations. Range and injectivity
conditions are imposed only on true records; no signs are imposed on `F,G`. -/
theorem card_joint_heavy_le (hτ : 0 ≤ τ)
    (hi : ∀ x ∈ jointHeavy X i j F G τ, i x ∈ A)
    (hj : ∀ x ∈ jointHeavy X i j F G τ, j x ∈ B)
    (hinj : Set.InjOn (fun x => (i x, j x)) (jointHeavy X i j F G τ)) :
    ((jointHeavy X i j F G τ).card : ℝ) * τ ^ 4 ≤
      (∑ a ∈ A, F a ^ 2) * (∑ b ∈ B, G b ^ 2) :=
  card_heavy_records_le hτ hi hj hinj (fun _ hx => (mem_jointHeavy.mp hx).2)

/-- The same bound with the standard `univ` enumerations (e.g. three `Fin` types). -/
theorem card_joint_heavy_le_univ [Fintype α] [Fintype ι] [Fintype κ] (hτ : 0 ≤ τ)
    (hinj : Set.InjOn (fun x => (i x, j x)) (jointHeavy univ i j F G τ)) :
    ((jointHeavy univ i j F G τ).card : ℝ) * τ ^ 4 ≤ (∑ a, F a ^ 2) * (∑ b, G b ^ 2) :=
  card_joint_heavy_le hτ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hinj

end Records

/-- Equal pairs of remainders determine the index on `[0,lcm m n)`. -/
theorem modPair_injOn_range_lcm (m n : ℕ) :
    Set.InjOn (fun t : ℕ => (t % m, t % n)) (range (Nat.lcm m n)) := by
  intro t ht s hs heq
  have hm : t ≡ s [MOD m] := congrArg Prod.fst heq
  have hn : t ≡ s [MOD n] := congrArg Prod.snd heq
  exact (Nat.mod_lcm hm hn).eq_of_lt_of_lt (mem_range.mp ht) (mem_range.mp hs)

/-- Joint heavy bound on a full lcm period of any two positive periods. -/
theorem card_joint_heavy_mod_lcm {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (F G : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((jointHeavy (range (Nat.lcm m n)) (· % m) (· % n) F G τ).card : ℝ) * τ ^ 4 ≤
      (∑ a ∈ range m, F a ^ 2) * (∑ b ∈ range n, G b ^ 2) := by
  apply card_joint_heavy_le hτ (fun x _ => mem_range.mpr (Nat.mod_lt x hm))
    (fun x _ => mem_range.mpr (Nat.mod_lt x hn))
  exact (modPair_injOn_range_lcm m n).mono (fun _ hx => (mem_jointHeavy.mp hx).1)

variable {P D U V : ℕ} {F G : ℕ → ℝ} {τ E E₁ E₂ : ℝ}

/-- Factor off the common period `P * V`; no coprimality with `P` or `V` is used. -/
theorem lcm_branchPeriods (P V : ℕ) (hDU : Nat.Coprime D U) :
    Nat.lcm (P * (U * V)) (P * (D * V)) = P * (D * U * V) := by
  rw [Nat.lcm_mul_left, Nat.lcm_mul_right, Nat.lcm_comm U D, hDU.lcm_eq_mul]

theorem modPair_injOn_branches (P V : ℕ) (hDU : Nat.Coprime D U) :
    Set.InjOn (fun t : ℕ => (t % (P * (U * V)), t % (P * (D * V))))
      (range (P * (D * U * V))) := by
  simpa only [lcm_branchPeriods P V hDU] using
    modPair_injOn_range_lcm (P * (U * V)) (P * (D * V))

/-- Both bounded slots are heavy at this branch. `F,G` are read on one period each. -/
def heavyBranches (P D U V : ℕ) (F G : ℕ → ℝ) (τ : ℝ) : Finset ℕ :=
  jointHeavy (range (P * (D * U * V))) (· % (P * (U * V))) (· % (P * (D * V))) F G τ

@[simp] theorem mem_heavyBranches {t : ℕ} :
    t ∈ heavyBranches P D U V F G τ ↔ t < P * (D * U * V) ∧
      τ ≤ F (t % (P * (U * V))) ∧ τ ≤ G (t % (P * (D * V))) := by
  simp [heavyBranches]

/-- The CRT branch cap in product form. Only `D` and `U` are assumed coprime. -/
theorem heavyBranches_mul_pow_four_le (hP : 0 < P) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : Nat.Coprime D U) (F G : ℕ → ℝ) (hτ : 0 ≤ τ) :
    ((heavyBranches P D U V F G τ).card : ℝ) * τ ^ 4 ≤
      (∑ a ∈ range (P * (U * V)), F a ^ 2) * (∑ b ∈ range (P * (D * V)), G b ^ 2) := by
  simpa only [heavyBranches, lcm_branchPeriods P V hDU] using
    card_joint_heavy_mod_lcm (Nat.mul_pos hP (Nat.mul_pos hU hV))
      (Nat.mul_pos hP (Nat.mul_pos hD hV)) F G hτ

theorem heavyBranches_mul_pow_four_le_of_energy
    (hP : 0 < P) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V) (hDU : Nat.Coprime D U)
    (hτ : 0 ≤ τ) (hF : (∑ a ∈ range (P * (U * V)), F a ^ 2) ≤ E₁)
    (hG : (∑ b ∈ range (P * (D * V)), G b ^ 2) ≤ E₂) :
    ((heavyBranches P D U V F G τ).card : ℝ) * τ ^ 4 ≤ E₁ * E₂ :=
  (heavyBranches_mul_pow_four_le hP hD hU hV hDU F G hτ).trans
    (mul_le_mul hF hG (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_nonneg fun _ _ => sq_nonneg _).trans hF))

theorem heavyBranches_card_le_div (hP : 0 < P) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : Nat.Coprime D U) (hτ : 0 < τ) (hF : (∑ a ∈ range (P * (U * V)), F a ^ 2) ≤ E₁)
    (hG : (∑ b ∈ range (P * (D * V)), G b ^ 2) ≤ E₂) :
    ((heavyBranches P D U V F G τ).card : ℝ) ≤ E₁ * E₂ / τ ^ 4 :=
  (le_div_iff₀ (pow_pos hτ 4)).2
    (heavyBranches_mul_pow_four_le_of_energy hP hD hU hV hDU hτ.le hF hG)

/-- Common energy cap; e.g. take `E = C / ρ` at the fixed label. -/
theorem heavyBranches_card_le_sq_div (hP : 0 < P) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : Nat.Coprime D U) (hτ : 0 < τ) (hF : (∑ a ∈ range (P * (U * V)), F a ^ 2) ≤ E)
    (hG : (∑ b ∈ range (P * (D * V)), G b ^ 2) ≤ E) :
    ((heavyBranches P D U V F G τ).card : ℝ) ≤ E ^ 2 / τ ^ 4 := by
  simpa only [pow_two] using heavyBranches_card_le_div hP hD hU hV hDU hτ hF hG

end
end E773.Branch32
