import Mathlib

/-!
# Finite averages and normalized Hamming defect

This file is independent of the Erdős conjecture and of `Submission`.
Permutation multiplication acts from right to left. All averages are over the
uniform distribution on a nonempty finite type.
-/

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

namespace LatinRepairCore

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Uniform finite average, with values in the reals. -/
def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

lemma card_pos_real : (0 : ℝ) < Fintype.card X := by
  exact_mod_cast Fintype.card_pos

lemma avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (le_of_lt card_pos_real)

lemma avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x)
    (le_of_lt card_pos_real)

@[simp] lemma avg_const (c : ℝ) : avg (fun _ : X => c) = c := by
  simp [avg, card_pos_real.ne']

lemma avg_add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_mul (c : ℝ) (f : X → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_perm (g : Equiv.Perm X) (f : X → ℝ) : avg (fun x => f (g x)) = avg f := by
  unfold avg
  congr 1
  exact Equiv.sum_comp g f

/-- Fubini's identity for uniform averages on a product of finite types. -/
lemma avg_prod {Z : Type*} [Fintype Z] [Nonempty Z] (f : X → Z → ℝ) :
    avg (fun p : X × Z => f p.1 p.2) = avg (fun x => avg (f x)) := by
  simp [avg, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div,
    div_div, mul_comm]


/-- A nonnegative function with zero (or negative) average vanishes at every
point. This also supplies the exact `a = 0` case of repair. -/
lemma eq_zero_of_avg_le_zero {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : avg f ≤ 0) (x : X) : f x = 0 := by
  have hs : (∑ y, f y) ≤ 0 := by
    have hh := (div_le_iff₀ (card_pos_real (X := X))).1 h
    simpa using hh
  have hx : f x ≤ ∑ y, f y := Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ x)
  exact le_antisymm (hx.trans hs) (hf x)

/-- The uniform mass of a predicate. -/
def mass (P : X → Prop) : ℝ := avg (fun x => if P x then 1 else 0)

lemma mass_eq_card (P : X → Prop) :
    mass P = ((Finset.univ.filter P).card : ℝ) / Fintype.card X := by
  classical
  simp [mass, avg, Finset.sum_boole]

lemma mass_nonneg (P : X → Prop) : 0 ≤ mass P := by
  apply avg_nonneg
  intro x
  split_ifs <;> norm_num

lemma mass_le_one (P : X → Prop) : mass P ≤ 1 := by
  calc
    mass P ≤ avg (fun _ : X => (1 : ℝ)) := by
      apply avg_mono
      intro x
      split_ifs <;> norm_num
    _ = 1 := avg_const _

lemma mass_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : mass P ≤ mass Q := by
  apply avg_mono
  intro x
  split_ifs with hp hq hq <;> simp_all

@[simp] lemma mass_true : mass (fun _ : X => True) = 1 := by simp [mass]
@[simp] lemma mass_false : mass (fun _ : X => False) = 0 := by simp [mass]

lemma mass_compl (P : X → Prop) : mass (fun x => ¬ P x) = 1 - mass P := by
  classical
  unfold mass
  rw [← avg_const (X := X) 1, ← avg_sub]
  congr 1
  funext x
  split_ifs <;> simp_all

lemma mass_and_ge (P Q : X → Prop) : mass P + mass Q - 1 ≤ mass (fun x => P x ∧ Q x) := by
  have h : avg (fun x => (if P x then (1 : ℝ) else 0) +
      (if Q x then 1 else 0) - 1) ≤ mass (fun x => P x ∧ Q x) := by
    apply avg_mono
    intro x
    split_ifs <;> simp_all
  simpa [avg_sub, avg_add, mass] using h

lemma mass_or_le (P Q : X → Prop) : mass (fun x => P x ∨ Q x) ≤ mass P + mass Q := by
  unfold mass
  rw [← avg_add]
  apply avg_mono
  intro x
  split_ifs <;> simp_all

lemma mass_perm (g : Equiv.Perm X) (P : X → Prop) :
    mass (fun x => P (g x)) = mass P := avg_perm g (fun x => if P x then 1 else 0)

/-- A finite, non-strict Markov inequality. -/
lemma mass_gt_le {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (_ht : 0 < t) :
    t * mass (fun x => t < f x) ≤ avg f := by
  unfold mass
  rw [← avg_mul]
  apply avg_mono
  intro x
  split_ifs with h
  · simpa using h.le
  · simpa using hf x

lemma mass_le_ge {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    1 - avg f / t ≤ mass (fun x => f x ≤ t) := by
  have h := mass_gt_le hf ht
  have hc : mass (fun x => f x ≤ t) = 1 - mass (fun x => t < f x) := by
    simpa only [not_lt] using mass_compl (fun x => t < f x)
  rw [hc]
  have := (le_div_iff₀ ht).2 (by simpa [mul_comm] using h)
  linarith

lemma exists_of_mass_pos {P : X → Prop} (h : 0 < mass P) : ∃ x, P x := by
  classical
  by_contra hn
  have : mass P = 0 := by
    simp only [not_exists] at hn
    simp [mass, hn]
  linarith

/-- An averaging choice on an arbitrary predicate, without an integral-size assumption. -/
lemma exists_le_of_mass {P : X → Prop} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    {c : ℝ} (hP : 0 < mass P) (h : avg f < c * mass P) :
    ∃ x, P x ∧ f x ≤ c := by
  classical
  by_contra hn
  have hn' : ∀ x, P x → c < f x := by simpa using hn
  have hc : 0 < c := by
    have := avg_nonneg hf
    nlinarith
  have hh : c * mass P ≤ avg f := by
    unfold mass
    rw [← avg_mul]
    apply avg_mono
    intro x
    split_ifs with hx
    · simpa using (hn' x hx).le
    · simpa using hf x
  linarith

/-- Normalized Hamming distance on permutations. -/
def ham (g h : Equiv.Perm X) : ℝ := mass (fun x => g x ≠ h x)

lemma ham_eq_card (g h : Equiv.Perm X) :
    ham g h = ((Finset.univ.filter (fun x => g x ≠ h x)).card : ℝ) /
      Fintype.card X := by
  simpa [ham] using mass_eq_card (fun x => g x ≠ h x)

lemma ham_nonneg (g h : Equiv.Perm X) : 0 ≤ ham g h := mass_nonneg _
lemma ham_le_one (g h : Equiv.Perm X) : ham g h ≤ 1 := mass_le_one _
@[simp] lemma ham_self (g : Equiv.Perm X) : ham g g = 0 := by simp [ham]
lemma ham_comm (g h : Equiv.Perm X) : ham g h = ham h g := by
  simp only [ham, ne_comm]

lemma ham_triangle (g h k : Equiv.Perm X) : ham g k ≤ ham g h + ham h k := by
  calc
    ham g k ≤ mass (fun x => g x ≠ h x ∨ h x ≠ k x) :=
      mass_mono fun x hx => by
        by_contra! hh
        exact hx (hh.1.trans hh.2)
    _ ≤ _ := mass_or_le _ _

@[simp] lemma ham_mul_left (k g h : Equiv.Perm X) : ham (k * g) (k * h) = ham g h := by
  simp [ham, Equiv.Perm.mul_apply, k.injective.eq_iff]

@[simp] lemma ham_mul_right (g h k : Equiv.Perm X) : ham (g * k) (h * k) = ham g h := by
  exact mass_perm k (fun x => g x ≠ h x)

lemma ham_mul_le (g h g' h' : Equiv.Perm X) :
    ham (g * h) (g' * h') ≤ ham g g' + ham h h' := by
  have := ham_triangle (g * h) (g' * h) (g' * h')
  simpa using this

@[simp] lemma ham_inv (g h : Equiv.Perm X) : ham g⁻¹ h⁻¹ = ham g h := by
  calc
    ham g⁻¹ h⁻¹ = ham (h * g⁻¹) (h * h⁻¹) := (ham_mul_left _ _ _).symm
    _ = ham ((h * g⁻¹) * g) ((h * h⁻¹) * g) := (ham_mul_right _ _ _).symm
    _ = ham h g := by simp [mul_assoc]
    _ = ham g h := ham_comm _ _

/-- Defect of a permutation with respect to the indexed translations `T`. -/
def defect (T : X → Equiv.Perm X) (g : Equiv.Perm X) : ℝ :=
  avg (fun y => ham (g * T y) (T (g y)))

lemma defect_nonneg (T : X → Equiv.Perm X) (g : Equiv.Perm X) : 0 ≤ defect T g :=
  avg_nonneg fun _ => ham_nonneg _ _

@[simp] lemma defect_one (T : X → Equiv.Perm X) : defect T 1 = 0 := by
  simp [defect]

lemma defect_mul_le (T : X → Equiv.Perm X) (g h : Equiv.Perm X) :
    defect T (g * h) ≤ defect T g + defect T h := by
  calc
    defect T (g * h) ≤ avg (fun y => ham (h * T y) (T (h y)) +
        ham (g * T (h y)) (T (g (h y)))) := by
      apply avg_mono
      intro y
      have := ham_triangle (g * (h * T y)) (g * T (h y)) (T (g (h y)))
      simpa [mul_assoc] using this
    _ = defect T g + defect T h := by
      rw [avg_add, avg_perm h (fun y => ham (g * T y) (T (g y)))]
      exact add_comm _ _

@[simp] lemma defect_inv (T : X → Equiv.Perm X) (g : Equiv.Perm X) :
    defect T g⁻¹ = defect T g := by
  unfold defect
  rw [← avg_perm g (fun y => ham (g⁻¹ * T y) (T (g⁻¹ y)))]
  congr 1
  funext y
  calc
    ham (g⁻¹ * T (g y)) (T (g⁻¹ (g y))) =
        ham (g * (g⁻¹ * T (g y))) (g * T (g⁻¹ (g y))) := (ham_mul_left _ _ _).symm
    _ = ham (T (g y)) (g * T y) := by simp
    _ = ham (g * T y) (T (g y)) := ham_comm _ _

/-- The dimension-free gap inequality, valid without separation or associativity. -/
lemma defect_gap (T : X → Equiv.Perm X) (g h : Equiv.Perm X) :
    ham g h * (1 - ham g h) ≤ defect T g + defect T h := by
  have heq : mass (fun y => g y = h y) = 1 - ham g h := by
    simpa [ham] using mass_compl (fun y => g y ≠ h y)
  rw [← heq]
  unfold mass defect
  rw [← avg_mul, ← avg_add]
  apply avg_mono
  intro y
  split_ifs with hy
  · have hh := ham_triangle (g * T y) (T (g y)) (h * T y)
    rw [ham_mul_right, ham_comm (T (g y)), hy] at hh
    simpa only [hy, mul_one] using hh
  · simpa using add_nonneg (ham_nonneg _ _) (ham_nonneg _ _)

/-- The translation defect is exactly the associativity-failure fraction.
No bijectivity of right translations is used. -/
lemma mean_defect_eq_assoc_mass (T : X → Equiv.Perm X) :
    avg (fun x => defect T (T x)) =
      mass (fun p : X × (X × X) =>
        T p.1 (T p.2.1 p.2.2) ≠ T (T p.1 p.2.1) p.2.2) := by
  simp +instances [defect, ham, mass, avg, Fintype.sum_prod_type, Fintype.card_prod,
    Equiv.Perm.mul_apply, ← Finset.sum_div, div_div, mul_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp_all

end LatinRepairCore
