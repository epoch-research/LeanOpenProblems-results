import FormalConjecturesUtil

/-!
# Probability calculations for finite spaces

This file uses real-valued probability weights and finite sums.  In particular
expectations are defined for arbitrary functions on the sample space, including
functions with negative values.
-/

namespace Erdos181

open Finset
noncomputable section

/-- A finite probability distribution. -/
structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law

variable {Ω A B I : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype I]

/-- Expected value. -/
def E (μ : Law Ω) (f : Ω → ℝ) := ∑ a, μ.mass a * f a

open Classical in
/-- Indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_of_true {p : Prop} (hp : p) : ind p = 1 := if_pos hp
lemma ind_of_false {p : Prop} (hp : ¬p) : ind p = 0 := if_neg hp

@[simp] lemma ind_true : ind True = 1 := ind_of_true trivial
@[simp] lemma ind_false : ind False = 0 := ind_of_false id

lemma ind_mul (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> simp [hp]

lemma ind_le {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_of_true hp, ind_of_true (h hp)]
  · by_cases hq : q <;> simp [hp, hq]

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by by_cases hp : p <;> simp [hp]
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by by_cases hp : p <;> simp [hp]

lemma ind_not (p : Prop) : ind (¬p) = 1 - ind p := by by_cases hp : p <;> simp [hp]

lemma ind_or (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

lemma ind_exists {α : Type} (s : Finset α) (p : α → Prop) :
    ind (∃ i ∈ s, p i) ≤ ∑ i ∈ s, ind (p i) := by
  by_cases h : ∃ i ∈ s, p i
  · obtain ⟨i, hi, hpi⟩ := h
    exact (ind_le_one _).trans <| (ind_of_true hpi).ge.trans <|
      single_le_sum (fun j _ ↦ ind_nonneg (p j)) hi
  · rw [ind_of_false h]
    exact sum_nonneg fun _ _ ↦ ind_nonneg _

lemma ind_eq_sum {α : Type} (s : Finset α) [DecidableEq α] (x : α) :
    ind (x ∈ s) = ∑ y ∈ s, ind (x = y) := by
  by_cases hx : x ∈ s
  · rw [sum_eq_single_of_mem x hx]
    · simp [hx]
    · exact fun y _ h ↦ ind_of_false (Ne.symm h)
  · rw [ind_of_false hx]
    exact (sum_eq_zero (fun y hy ↦ ind_of_false (show x ≠ y by rintro rfl; contradiction))).symm

lemma E_congr {μ : Law Ω} {f g : Ω → ℝ} (h : ∀ a, f a = g a) : μ.E f = μ.E g := by
  rw [funext h]

lemma E_le {μ : Law Ω} {f g : Ω → ℝ} (h : ∀ a, f a ≤ g a) : μ.E f ≤ μ.E g := by
  exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (μ.nonneg a)

lemma E_le_on {μ : Law Ω} {f g : Ω → ℝ} (h : ∀ a, 0 < μ.mass a → f a ≤ g a) :
    μ.E f ≤ μ.E g := by
  apply sum_le_sum
  intro a _
  rcases (μ.nonneg a).eq_or_lt with hh | hh
  · simp [← hh]
  · exact mul_le_mul_of_nonneg_left (h a hh) hh.le

lemma E_nonneg {μ : Law Ω} {f : Ω → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ μ.E f :=
  sum_nonneg fun a _ ↦ mul_nonneg (μ.nonneg a) (h a)

@[simp] lemma E_const (μ : Law Ω) (c : ℝ) : μ.E (fun _ ↦ c) = c := by
  rw [E, ← sum_mul, μ.total, one_mul]

lemma E_bound {μ : Law Ω} {f : Ω → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : μ.E f ≤ c :=
  (E_le (μ := μ) (g := fun _ ↦ c) h).trans_eq (E_const μ c)

lemma E_add (μ : Law Ω) (f g : Ω → ℝ) : μ.E (fun a ↦ f a + g a) = μ.E f + μ.E g := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_sub (μ : Law Ω) (f g : Ω → ℝ) : μ.E (fun a ↦ f a - g a) = μ.E f - μ.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma E_mul (μ : Law Ω) (c : ℝ) (f : Ω → ℝ) : μ.E (fun a ↦ f a * c) = μ.E f * c := by
  simp only [E, Finset.sum_mul, mul_assoc]

lemma E_mul' (μ : Law Ω) (c : ℝ) (f : Ω → ℝ) : μ.E (fun a ↦ c * f a) = c * μ.E f := by
  simp only [E, Finset.mul_sum, mul_left_comm c]

lemma E_sum {α : Type} (μ : Law Ω) (s : Finset α) (f : α → Ω → ℝ) :
    μ.E (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, μ.E (f i) := by
  simp only [E, Finset.mul_sum]
  exact sum_comm

lemma commute (μ : Law Ω) (ν : Law A) (f : Ω → A → ℝ) :
    μ.E (fun a ↦ ν.E (f a)) = ν.E (fun b ↦ μ.E (fun a ↦ f a b)) := by
  simp only [E, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ ↦ sum_congr rfl fun j _ ↦ mul_left_comm _ _ _)

/-- Probability of an event. -/
def P (μ : Law Ω) (p : Ω → Prop) : ℝ := μ.E fun a ↦ ind (p a)

lemma P_nonneg (μ : Law Ω) (p : Ω → Prop) : 0 ≤ μ.P p := E_nonneg fun _ ↦ ind_nonneg _
lemma P_le_one (μ : Law Ω) (p : Ω → Prop) : μ.P p ≤ 1 := E_bound fun _ ↦ ind_le_one _
lemma P_congr {μ : Law Ω} {p q : Ω → Prop} (h : ∀ a, p a ↔ q a) : μ.P p = μ.P q :=
  congrArg μ.P (funext fun a ↦ propext (h a))
lemma P_mono {μ : Law Ω} {p q : Ω → Prop} (h : ∀ a, p a → q a) : μ.P p ≤ μ.P q :=
  E_le fun a ↦ ind_le (h a)

@[simp] lemma P_false (μ : Law Ω) : μ.P (fun _ ↦ False) = 0 := by simp [P]
@[simp] lemma P_true (μ : Law Ω) : μ.P (fun _ ↦ True) = 1 := by simp [P]
@[simp] lemma P_const (μ : Law Ω) (p : Prop) : μ.P (fun _ ↦ p) = ind p := E_const _ _

lemma P_not (μ : Law Ω) (p : Ω → Prop) : μ.P (fun a ↦ ¬p a) = 1 - μ.P p := by
  simp only [P, ind_not, E_sub, E_const]

lemma P_diff (μ : Law Ω) (p q : Ω → Prop) :
    μ.P (fun a ↦ p a ∧ ¬q a) = μ.P p - μ.P (fun a ↦ p a ∧ q a) := by
  unfold P
  rw [← E_sub]
  apply E_congr
  intro a
  by_cases h : q a <;> simp [h]

lemma P_or (μ : Law Ω) (p q : Ω → Prop) :
    μ.P (fun a ↦ p a ∨ q a) ≤ μ.P p + μ.P q := by
  unfold P
  rw [← E_add]
  exact E_le fun _ ↦ ind_or _ _

lemma P_exists {α : Type} (μ : Law Ω) (s : Finset α) (p : α → Ω → Prop) :
    μ.P (fun a ↦ ∃ i ∈ s, p i a) ≤ ∑ i ∈ s, μ.P (p i) := by
  unfold P
  rw [← E_sum μ s (fun i a ↦ ind (p i a))]
  exact E_le fun _ ↦ ind_exists _ _

lemma exists_of_pos {μ : Law Ω} {p : Ω → Prop} (h : 0 < μ.P p) : ∃ a, 0 < μ.mass a ∧ p a := by
  by_contra! hf
  apply h.not_ge
  conv_rhs => rw [← μ.E_const 0]
  exact E_le_on (fun a ha ↦ (ind_of_false (hf a ha)).le)

lemma P_eq (μ : Law Ω) (x : Ω) : μ.P (fun a ↦ a = x) = μ.mass x := by
  classical
  simp [P, E, ind]

lemma E_of_mass (μ : Law Ω) (ν : Law A) (f : Ω → A)
    (h : ∀ a, μ.P (fun x ↦ f x = a) = ν.mass a) (g : A → ℝ) :
    μ.E (fun x ↦ g (f x)) = ν.E g := by
  classical
  calc
    _ = μ.E (fun x ↦ ∑ a, ind (f x = a) * g a) := by
      apply E_congr
      intro x
      simp [ind]
    _ = ∑ a, μ.P (fun x ↦ f x = a) * g a := by
      rw [E_sum μ _ (fun a x ↦ ind (f x = a) * g a)]
      simp only [P, E_mul]
    _ = _ := by simp only [h, E]

/-- Product distribution, with possibly different distributions in different coordinates. -/
def pi [DecidableEq I] (f : I → Law Ω) : Law (I → Ω) where
  mass z := ∏ i, (f i).mass (z i)
  nonneg z := prod_nonneg fun i _ ↦ (f i).nonneg _
  total := by rw [← Fintype.prod_sum (fun i z ↦ (f i).mass z)]; simp [total]

lemma pi_mass [DecidableEq I] (f : I → Law Ω) (z : I → Ω) :
    (pi f).mass z = ∏ i, (f i).mass (z i) := rfl

lemma E_prod [DecidableEq I] (f : I → Law Ω) (g : I → Ω → ℝ) :
    (pi f).E (fun z ↦ ∏ i, g i (z i)) = ∏ i, (f i).E (g i) := by
  simp only [E, pi_mass, ← prod_mul_distrib, Fintype.prod_sum]

lemma E_eval [DecidableEq I] (f : I → Law Ω) (i : I) (g : Ω → ℝ) :
    (pi f).E (fun z ↦ g (z i)) = (f i).E g := by
  let h (j : I) (x : Ω) := if i = j then g x else (1 : ℝ)
  have he (j : I) : (f j).E (h j) = if i = j then (f j).E g else 1 := by
    by_cases h₁ : i = j <;> simp [h,h₁]
  have hd (z : I → Ω) : ∏ j, h j (z j) = g (z i) := Fintype.prod_ite_eq i (fun j ↦ g (z j))
  have hh := E_prod f h
  simp only [he, hd, Fintype.prod_ite_eq] at hh
  exact hh

lemma P_eval [DecidableEq I] (f : I → Law Ω) (i : I) (g : Ω → Prop) :
    (pi f).P (fun z ↦ g (z i)) = (f i).P g := E_eval f i (fun a ↦ ind (g a))

/-- Product of two distributions. -/
def pair (μ : Law A) (ν : Law B) : Law (A × B) where
  mass w := μ.mass w.1 * ν.mass w.2
  nonneg _ := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, total]

lemma E_pair (μ : Law A) (ν : Law B) (f : A × B → ℝ) :
    (pair μ ν).E f = μ.E (fun a ↦ ν.E (fun b ↦ f (a,b))) := by
  simp [E, pair, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

lemma P_pair (μ : Law A) (ν : Law B) (f : A × B → Prop) :
    (pair μ ν).P f = μ.E (fun a ↦ ν.P (fun b ↦ f (a,b))) := E_pair _ _ _

/-- Uniform choice inside a nonempty finite set. -/
def onSet [DecidableEq Ω] (s : Finset Ω) (h : s.Nonempty) : Law Ω where
  mass x := if x ∈ s then (#s : ℝ)⁻¹ else 0
  nonneg x := by split <;> positivity
  total := by
    have hh : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr h
    rw [← sum_filter]
    simp [hh.ne']

lemma onSet_mass [DecidableEq Ω] (s : Finset Ω) (h : s.Nonempty) (x : Ω) :
    (onSet s h).mass x = if x ∈ s then (#s : ℝ)⁻¹ else 0 := rfl

/-- Uniform choice on the entire type. -/
def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have h : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    simp [h.ne']

lemma uniform_mass (Ω : Type) [Fintype Ω] [Nonempty Ω] (x : Ω) :
    (uniform Ω).mass x = (Fintype.card Ω : ℝ)⁻¹ := rfl

lemma uniform_E (Ω : Type) [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (uniform Ω).E f = (∑ x, f x) / Fintype.card Ω := by
  simp [E, uniform_mass, ← Finset.mul_sum, div_eq_inv_mul]

lemma uniform_P (Ω : Type) [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) [DecidablePred p] :
    (uniform Ω).P p = (#{x | p x} : ℝ) / Fintype.card Ω := by
  unfold P
  rw [uniform_E, ← sum_boole]
  congr 2
  funext x
  by_cases h : p x <;> simp [h]

end Law
end
end Erdos181
