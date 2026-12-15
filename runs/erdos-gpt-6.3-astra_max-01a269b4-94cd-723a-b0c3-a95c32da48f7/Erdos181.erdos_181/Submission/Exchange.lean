import Submission.Law

/-!
# Exchange identities

When coordinates in two independent copies can be exchanged, this implies
independence of observations depending on opposite sides of the cut.  This
criterion allows for separate layers of randomness on different index sets.
-/

noncomputable section
namespace Erdos181.Law

open Finset Function

variable {Ω A B I J : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

/-- Exchangeable cut: keep some random coordinates from `x`, and the rest from `y`. -/
structure Cut (μ : Law Ω) where
  take : Ω → Ω → Ω
  invol : ∀ x y, take (take x y) (take y x) = x
  inv : ∀ x y, μ.mass (take x y) * μ.mass (take y x) = μ.mass x * μ.mass y

namespace Cut

variable {μ : Law Ω} {ν : Law A}

lemma exch (s : Cut μ) (f : Ω × Ω → ℝ) :
    (μ.pair μ).E (fun x ↦ f (s.take x.1 x.2, s.take x.2 x.1)) = (μ.pair μ).E f := by
  let e : Ω × Ω ≃ Ω × Ω :=
    Involutive.toPerm (fun x ↦ (s.take x.1 x.2, s.take x.2 x.1)) (by
      intro ⟨x,y⟩
      simp [s.invol])
  apply Fintype.sum_equiv e
  intro ⟨x,y⟩
  change μ.mass x * μ.mass y * _ = μ.mass (s.take x y) * μ.mass (s.take y x) * _
  rw [s.inv]; rfl

lemma taken (s : Cut μ) (f : Ω → ℝ) :
    μ.E (fun x ↦ μ.E (fun y ↦ f (s.take x y))) = μ.E f := by
  have h := s.exch (fun x ↦ f x.1)
  rw [E_pair, E_pair] at h
  simpa only [E_const] using h

lemma prob_independent (s : Cut μ) {p q : Ω → Prop}
    (hp : ∀ x y, p (s.take x y) ↔ p x) (hq : ∀ x y, q (s.take x y) ↔ q y) :
    μ.P (fun w ↦ p w ∧ q w) = μ.P p * μ.P q := by
  unfold P
  rw [← s.taken (fun w ↦ ind (p w ∧ q w))]
  simp only [hp, hq, ind_mul, E_mul', E_mul]

/-- Combine cuts on a product space. -/
def pair (s : Cut μ) (t : Cut ν) : Cut (μ.pair ν) where
  take x y := (s.take x.1 y.1, t.take x.2 y.2)
  invol x y := by simp [s.invol, t.invol]
  inv x y := by
    change (μ.mass _ * ν.mass _) * (μ.mass _ * ν.mass _) =
      (μ.mass _ * ν.mass _) * (μ.mass _ * ν.mass _)
    rw [mul_mul_mul_comm, s.inv, t.inv, mul_mul_mul_comm]

def coord [DecidableEq I] (p : I → Law A) (S : Finset I) : Cut (pi p) where
  take x y i := if i ∈ S then x i else y i
  invol x y := by funext i; split <;> simp_all
  inv x y := by
    simp only [pi_mass, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by split <;> simp [mul_comm]

@[simp] lemma coord_take [DecidableEq I] (p : I → Law A) (S : Finset I)
    (x y : I → A) (i : I) : (coord p S).take x y i = if i ∈ S then x i else y i := rfl

end Cut

section Product

variable [DecidableEq I] [DecidableEq J]

lemma E_resample (p : I → Law A) (i : I) (g : (I → A) → ℝ) :
    (pi p).E g = (pi p).E (fun z ↦ (p i).E fun x ↦ g (update z i x)) := by
  rw [← (Cut.coord p (univ.erase i)).taken g]
  apply E_congr
  intro z
  rw [← E_eval p i (fun x ↦ g (update z i x))]
  apply E_congr
  intro w
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

lemma prod_ind {α : Type} (s : Finset α) (p : α → Prop) :
    (∏ i ∈ s, ind (p i)) = ind (∀ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, ih, forall_mem_insert, ind_mul]

lemma E_restrict (p : I → Law A) (e : J ↪ I) (g : (J → A) → ℝ) :
    (pi p).E (fun z ↦ g (z ∘ e)) = (pi (p ∘ e)).E g := by
  classical
  apply E_of_mass (pi p) (pi (p ∘ e)) (fun z ↦ z ∘ e) _ g
  intro z
  let r (j : J) (a : A) := ind (a = z j)
  let h := Function.extend e r (fun _ _ ↦ (1 : ℝ))
  have h₁ (j : J) : h (e j) = r j := e.injective.extend_apply _ _ _
  have h₂ (i : I) (hi : i ∉ univ.image e) : h i = (fun _ ↦ 1) := by
    have hn : ¬ ∃ j, e j = i := by simpa using hi
    simp [h, hn]
  have hv (w : I → A) : ind (w ∘ e = z) = ∏ i, h i (w i) := by
    rw [← Finset.prod_subset (s₁ := univ.image e) (subset_univ _)
      (fun i _ hi ↦ congrFun (h₂ i hi) _), prod_image e.injective.injOn]
    simp only [h₁, r, prod_ind, mem_univ, true_implies, Function.comp_def, funext_iff]
  simp only [P, hv, E_prod, pi_mass]
  rw [← Finset.prod_subset (s₁ := univ.image e) (subset_univ _)
    (fun i _ hi ↦ by rw [h₂ i hi, E_const]), prod_image e.injective.injOn]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [h₁]
  exact P_eq _ _

lemma P_restrict (p : I → Law A) (e : J ↪ I) (g : (J → A) → Prop) :
    (pi p).P (fun z ↦ g (z ∘ e)) = (pi (p ∘ e)).P g :=
  E_restrict p e (fun z ↦ ind (g z))

lemma P_two (p : I → Law A) (i j : I) (h : i ≠ j) (f : A → A → Prop) :
    (pi p).P (fun z ↦ f (z i) (z j)) = (p i).E (fun a ↦ (p j).P (fun b ↦ f a b)) := by
  unfold P
  rw [E_resample p i]
  simp only [update_self, update_of_ne h.symm]
  rw [commute (pi p) (p i)]
  apply E_congr
  intro a
  exact E_eval p j (fun b ↦ ind (f a b))

/-- Query an array of independent tables at deterministic, site-dependent inputs. -/
lemma E_queries {D : Type} [Fintype D] [DecidableEq B] [DecidableEq A]
    (p : A → B → Law D) (b : A → B) (g : (A → D) → ℝ) :
    (pi (fun a ↦ pi (p a))).E (fun table ↦ g (fun i ↦ table i (b i))) =
      (pi (fun a ↦ p a (b a))).E g := by
  apply E_of_mass (pi (fun a ↦ pi (p a))) _ (fun t i ↦ t i (b i)) _ g
  intro z
  have he (t : A → B → D) :
      ind ((fun i ↦ t i (b i)) = z) = ∏ i, ind (t i (b i) = z i) := by
    simp only [prod_ind, mem_univ, true_implies, funext_iff]
  simp only [P, he]
  rw [E_prod (fun a ↦ pi (p a)) (fun a t ↦ ind (t (b a) = z a)), pi_mass]
  refine prod_congr rfl (fun i _ ↦ ?_)
  rw [E_eval (p i) (b i) (fun a ↦ ind (a = z i))]
  exact P_eq _ _

end Product
end Erdos181.Law
