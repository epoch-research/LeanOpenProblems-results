import Submission.MarkSections
import Submission.ExternalRectangle
import Submission.GainRectangle

/-! # Internal rectangles of external five-record samples and diffuse tagged mark types -/

open Filter Finset
namespace Erdos104.SectionRectangle
open GainDerivative MarkSections ExternalRectangle
variable {N : Type*} {P Q : N → Type*}
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual marked pairs, including all row labels. -/
def pairs {I J : Type*} (E : I → J → Prop) (X : Finset I) (Y : Finset J) :=
  (X ×ˢ Y).filter (fun p ↦ E p.1 p.2)

@[simp] theorem pairs_card {I J : Type*} (E : I → J → Prop) (X : Finset I) (Y : Finset J) :
    (pairs E X Y).card = edges E X Y := by
  simp only [pairs,edges,card_eq_sum_ones,sum_filter,sum_product]

@[simp] lemma mem_pairs {I J : Type*} {E : I → J → Prop} {X : Finset I} {Y : Finset J}
    {e : I × J} : e ∈ pairs E X Y ↔ (e.1 ∈ X ∧ e.2 ∈ Y) ∧ E e.1 e.2 := by
  simp [pairs]

/-- Every zero on a true hyperedge is transferred to a complete rectangle. -/
theorem rectangle {L : Type*} [Field L] (f : Filter N) (E : ∀ n,P n → Q n → Prop)
    (a : (∀ n,P n) → Fin 5 → L) (b : (∀ n,Q n) → Fin 5 → L)
    (A : Roster P) (B : Roster Q) (d : ℕ) (hd : 0<d)
    (hB : ∀ᶠ n in f,0<(B n).card)
    (hE : ∀ᶠ n in f, (A n).card*(B n).card ≤ d*(pairs (E n) (A n) (B n)).card)
    (hR : ∀ x ∈ Members f A, ∀ y ∈ Members f B, Linked f E x y → residual (a x) (b y)=0) :
    ∃ X : Roster P, ∃ Y : Roster Q, (∀ n, X n ⊆ A n ∧ Y n ⊆ B n) ∧
      (∀ᶠ n in f,(A n).card*(B n).card ≤ ((2*d)*(4*d)^(rank+1))*(pairs (E n) (X n) (Y n)).card) ∧
      ∀ x ∈ Members f X, ∀ y ∈ Members f Y,residual (a x) (b y)=0 := by
  let S := template.support
  let u (x : ∀ n,P n) (e : S) := ∏ j ∈ e.val.support, a x j ^ e.val j
  let D (y : ∀ n,Q n) : (S → L) →ₗ[L] L :=
    ∑ e : S, (rightEval (b y)).coeff e.val • (LinearMap.proj e : (S → L) →ₗ[L] L)
  have hev x y : D y (u x) = residual (a x) (b y) := by
    rw [←eval_rightEval,MvPolynomial.eval_eq]
    simp only [D,u,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]
    rw [Finset.sum_coe_sort S (fun e ↦ (rightEval (b y)).coeff e * ∏ j ∈ e.support, a x j ^ e j)]
    symm
    apply sum_subset (MvPolynomial.support_map_subset _ _)
    intro e he hn
    exact mul_eq_zero_of_left (MvPolynomial.notMem_support_iff.mp hn) _
  obtain ⟨X,Y,hs,hm,hh⟩ := ExternalRectangle.rectangle f E u D A B d hd hB
    (by simpa only [pairs_card] using hE) (fun x hx y hy h ↦ (hev x y).trans (hR x hx y hy h))
  refine ⟨X,Y,hs,?_,fun x hx y hy ↦ (hev x y).symm.trans (hh x hx y hy)⟩
  simpa [rank,S] using hm

/-- Any fiber of an injectively tagged left endpoint among a subset of a Cartesian
roster uses no more than one edge per right endpoint. -/
theorem fiber_bound {I J F : Type*} (A : Finset I) (B : Finset J) (T : Finset (I × J))
    (s : T ⊆ A ×ˢ B) (z : I → F) (inj : Set.InjOn z A) (t : F) :
    (T.filter (fun e ↦ z e.1=t)).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro e he
    exact (Finset.mem_product.mp (s (Finset.mem_filter.mp he).1)).2
  · intro e he e' he' eq
    have h₁ := Finset.mem_filter.mp he
    have h₂ := Finset.mem_filter.mp he'
    exact Prod.ext (inj (Finset.mem_product.mp (s h₁.1)).1
      (Finset.mem_product.mp (s h₂.1)).1 (h₁.2.trans h₂.2.symm)) eq

theorem fiber_bound' {I J F : Type*} (A : Finset I) (B : Finset J) (T : Finset (I × J))
    (s : T ⊆ A ×ˢ B) (z : J → F) (inj : Set.InjOn z B) (t : F) :
    (T.filter (fun e ↦ z e.2=t)).card ≤ A.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro e he
    exact (Finset.mem_product.mp (s (Finset.mem_filter.mp he).1)).1
  · intro e he e' he' eq
    have h₁ := Finset.mem_filter.mp he
    have h₂ := Finset.mem_filter.mp he'
    exact Prod.ext eq (inj (Finset.mem_product.mp (s h₁.1)).2
      (Finset.mem_product.mp (s h₂.1)).2 (h₁.2.trans h₂.2.symm))

lemma fiber_tiny {I : N → Type*} (U : Ultrafilter N) {A B : N → ℕ} {D : ℕ}
    {M C : ∀ n,Finset (I n)} (mass : ∀ᶠ n in U, A n * B n ≤ D*(M n).card)
    (cap : ∀ᶠ n in U, (C n).card ≤ B n) (hA : Tendsto A U atTop)
    (hB : ∀ᶠ n in U,0 < B n) : Tiny U M C := by
  intro m
  filter_upwards [hA.eventually_gt_atTop (D*m),hB,mass,cap] with n ha hb hh hc
  by_contra! hn
  have h₁ := hh.trans (Nat.mul_le_mul_left D (hn.trans (Nat.mul_le_mul_left m hc)))
  rw [←Nat.mul_assoc] at h₁
  exact ha.not_ge (Nat.le_of_mul_le_mul_right h₁ hb)

end
end Erdos104.SectionRectangle
