import Submission.EG.RouteDefs

/-! # Finite averages for the spacing argument

All samples are from finite uniform spaces. Resampling a set of coordinates is
proved by the measure-preserving involution interchanging two copies on that set.
-/
namespace EG184.Spacing
open Finset
open scoped Classical
noncomputable section
variable {I J Z : Type*}

abbrev avg {I : Type*} [Fintype I] (f : I → ℝ) := univ.expect f

lemma avg_congr [Fintype I] {f g : I → ℝ} (h : ∀ i, f i = g i) : avg f = avg g :=
  expect_congr rfl fun i _ => h i
lemma avg_mono [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  expect_le_expect fun i _ => h i
lemma avg_const [Fintype I] [Nonempty I] (a : ℝ) : avg (fun _ : I => a) = a :=
  Fintype.expect_const a
lemma avg_sum [Fintype I] (s : Finset J) (f : I → J → ℝ) :
    avg (fun x => ∑ j ∈ s, f x j) = ∑ j ∈ s, avg (fun x => f x j) :=
  expect_sum_comm ..
lemma avg_add [Fintype I] (f g : I → ℝ) : avg (fun i => f i + g i) = avg f + avg g :=
  expect_add_distrib ..
lemma avg_sub [Fintype I] (f g : I → ℝ) : avg (fun i => f i - g i) = avg f - avg g :=
  expect_sub_distrib ..
lemma avg_scale [Fintype I] (a : ℝ) (f : I → ℝ) : avg (fun i => a * f i) = a * avg f :=
  (mul_expect ..).symm
lemma avg_mul_const [Fintype I] (a : ℝ) (f : I → ℝ) : avg (fun i => f i * a) = avg f * a :=
  (expect_mul ..).symm
lemma avg_equiv [Fintype I] [Fintype J] (e : I ≃ J) (f : I → ℝ) (g : J → ℝ)
    (h : ∀ i, f i = g (e i)) : avg f = avg g := Fintype.expect_equiv e f g h
lemma avg_comm [Fintype I] [Fintype J] (f : I → J → ℝ) :
    (avg fun i => avg fun j => f i j) = avg fun j => avg fun i => f i j := expect_comm ..
lemma avg_pair [Fintype I] [Fintype J] (f : I × J → ℝ) :
    avg f = avg fun i => avg fun j => f (i,j) := by
  simpa only [univ_product_univ] using expect_product univ univ f

/-- Zero-one indicator on a finite sample. -/
def flag (p : Prop) : ℝ := if p then 1 else 0
lemma flag_nn (p : Prop) : 0 ≤ flag p := by simp only [flag]; split <;> norm_num
lemma flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [flag]
lemma flag_sq (p : Prop) : flag p ^ 2 = flag p := by by_cases p <;> simp_all [flag]
lemma sum_flag (s : Finset I) (p : I → Prop) :
    (∑ i ∈ s, flag (p i)) = ((s.filter p).card : ℝ) := sum_boole p s
lemma avg_flag [Fintype I] (p : I → Prop) :
    avg (fun i => flag (p i)) = ((univ.filter p).card : ℝ) / Fintype.card I := by
  simp [avg, Fintype.expect_eq_sum_div_card, flag, sum_boole]

section iid
variable [Fintype I] [Fintype Z] [Nonempty Z]

def mix (S : Finset I) (x y : I → Z) (i : I) := if i ∈ S then y i else x i
private def swapPart (S : Finset I) : (I → Z) × (I → Z) ≃ (I → Z) × (I → Z) where
  toFun p := (mix S p.1 p.2, mix S p.2 p.1)
  invFun p := (mix S p.1 p.2, mix S p.2 p.1)
  left_inv p := by ext i <;> by_cases h : i ∈ S <;> simp [mix,h]
  right_inv p := by ext i <;> by_cases h : i ∈ S <;> simp [mix,h]

lemma avg_mix (S : Finset I) (F : (I → Z) → ℝ) :
    avg F = avg fun x => avg fun y => F (mix S x y) := by
  calc
    _ = avg (fun p : (I → Z) × (I → Z) => F (mix S p.1 p.2)) := by
      have h := avg_equiv (swapPart (Z := Z) S)
        (fun p => F (mix S p.1 p.2)) (fun p => F p.1) (fun _ => rfl)
      rw [h, avg_pair]; simp_rw [avg_const]
    _ = _ := avg_pair _

lemma avg_coord (i : I) (f : Z → ℝ) : avg (fun x : I → Z => f (x i)) = avg f := by
  have h := avg_equiv (Equiv.funSplitAt i Z) (fun x => f (x i))
    (fun p => f p.1) (fun _ => rfl)
  rw [h, avg_pair]; simp_rw [avg_const]

/-- Integrate an independent anchor first, with a fresh coordinate at `i`. -/
lemma avg_update (i : I) (F : (I → Z) → ℝ) :
    avg F = avg fun a : Z => avg fun x => F (Function.update x i a) := by
  rw [avg_mix {i} F, avg_comm]
  have he (y x : I → Z) : mix {i} x y = Function.update x i (y i) := by
    funext j; by_cases h : j = i <;> simp [mix,h]
  simp_rw [he]
  exact avg_coord i (fun a => avg fun x => F (Function.update x i a))

lemma avg_iid_mul (i : I) (f : Z → ℝ) (g : (I → Z) → ℝ)
    (hg : ∀ x a, g (Function.update x i a) = g x) :
    avg (fun x : I → Z => f (x i) * g x) = avg f * avg g := by
  rw [avg_update i]; simp_rw [Function.update_self, hg, avg_scale, avg_mul_const]

lemma avg_iid_prod (s : Finset I) (f : I → Z → ℝ) :
    avg (fun x : I → Z => ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, avg (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    rw [avg_iid_mul i (f i), ih]
    intro x a; apply prod_congr rfl; intro j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]

lemma avg_iid_square (s : Finset I) (f : I → Z → ℝ) (h : ∀ i ∈ s, avg (f i) = 0) :
    avg (fun x : I → Z => (∑ i ∈ s, f i (x i))^2) =
      ∑ i ∈ s, avg (fun z => f i z ^ 2) := by
  simp_rw [sq, sum_mul_sum, avg_sum]
  apply sum_congr rfl; intro i hi
  rw [sum_eq_single i _ (by simp [hi]), avg_coord i (fun z => f i z * f i z)]
  intro j hj hji
  rw [avg_iid_mul i (f i) (fun x => f j (x j)) (fun x a => by simp [hji]), h i hi, zero_mul]

end iid
end
end EG184.Spacing
