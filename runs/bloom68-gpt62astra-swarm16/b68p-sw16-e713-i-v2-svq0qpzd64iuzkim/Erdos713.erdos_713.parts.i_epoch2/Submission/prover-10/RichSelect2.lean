import Submission.IndependentSlots

/-! # Selection of disjoint unary palettes at simultaneously good leader pairs

A pivot-trial samples one weighted oriented spine for each logical vertex. Its
independent unary spines must have pairwise disjoint palettes, and the two
heads at each logical edge must form a pair admitting all the required
incidence completions. The two tests are allowed to be highly dependent.
Only the two-slot marginals enter the theorem. -/

open scoped Classical
open Finset
namespace E713.RichSelect
variable {U I D P V L : Type*} [Fintype U] [Fintype I] [Fintype D] [Fintype P] [Fintype V]

/-- A 0/1 penalty for violating a required condition. -/
noncomputable def penalty (q : Prop) : ℝ := if q then 0 else 1

lemma penalty_nonneg (q : Prop) : 0 ≤ penalty q := by
  unfold penalty; split_ifs <;> norm_num

@[simp] lemma penalty_lt_one (q : Prop) : penalty q < 1 ↔ q := by
  unfold penalty; split_ifs <;> simp_all

/-- Unnormalized pair cost of two independent slots. -/
noncomputable def pairEval (x y : D → ℝ) (c : D → D → ℝ) : ℝ :=
  ∑ a, ∑ b, x a * y b * c a b

/-- Source pushforward of a marginal on oriented edges. -/
noncomputable def row (x : D → ℝ) (head : D → V) (A : V) : ℝ :=
  ∑ e, if head e=A then x e else 0

lemma sum_row (x : D → ℝ) (head : D → V) (f : V → ℝ) :
    (∑ e, x e * f (head e)) = ∑ A, row x head A * f A := by
  simp only [row, sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma pairEval_comp (x y : D → ℝ) (head : D → V) (c : V → V → ℝ) :
    pairEval x y (fun e f => c (head e) (head f)) = pairEval (row x head) (row y head) c := by
  unfold pairEval
  calc
    _ = ∑ e, x e * (∑ f, y f * c (head e) (head f)) := by simp only [mul_sum,mul_assoc]
    _ = ∑ A, row x head A * (∑ f, y f*c A (head f)) := sum_row x head (fun A => ∑ f, y f*c A (head f))
    _ = _ := by
      apply sum_congr rfl; intro A _
      rw [sum_row y head (c A)]
      simp only [mul_sum,mul_assoc]

/-- Aggregate union bound. Inputs are *unnormalized* expected costs. -/
theorem choose_mixed (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (w : P → U → D → ℝ)
    (hn : ∀ p u e, 0 ≤ w p u e) (hw : ∀ p, 0 < μ p → ∀ u, ∑ e, w p u e = 1)
    (l r : I → U) (hne : ∀ i, l i ≠ r i)
    (F : D → Finset L) (Good : I → D → D → Prop) {ρ β : ℝ} (hρ : 0 ≤ ρ)
    (hu : ∀ u v, u ≠ v →
      ∑ p, μ p * pairEval (w p u) (w p v) (fun a b => penalty (Disjoint (F a) (F b))) ≤ ρ)
    (hi : ∀ i, ∑ p, μ p * pairEval (w p (l i)) (w p (r i)) (fun a b => penalty (Good i a b)) ≤ β)
    (hb : (Fintype.card U : ℝ)^2 * ρ + (Fintype.card I : ℝ)*β < ∑ p, μ p) :
    ∃ p, ∃ f : U → D, 0 < μ p ∧ (∀ u, 0 < w p u (f u)) ∧
      Pairwise (fun u v => Disjoint (F (f u)) (F (f v))) ∧ ∀ i, Good i (f (l i)) (f (r i)) := by
  let T := {z : U × U // z.1 ≠ z.2}
  let A : T ⊕ I → U := Sum.elim (fun z => z.1.1) l
  let B : T ⊕ I → U := Sum.elim (fun z => z.1.2) r
  let C : T ⊕ I → D → D → ℝ := Sum.elim (fun _ a b => penalty (Disjoint (F a) (F b)))
                                          (fun i a b => penalty (Good i a b))
  have hab : ∀ t, A t ≠ B t := by rintro (t|i); exacts [t.2,hne i]
  have hc : ∀ t a b, 0 ≤ C t a b := by rintro (t|i) a b <;> apply penalty_nonneg
  let S (p : P) (t : T ⊕ I) := pairEval (w p (A t)) (w p (B t)) (C t)
  have hcT : (Fintype.card T : ℝ) ≤ (Fintype.card U : ℝ)^2 := by
    exact_mod_cast (Fintype.card_subtype_le (α:=U × U) (fun z => z.1 ≠ z.2)).trans_eq
      ((Fintype.card_prod U U).trans (sq (Fintype.card U)).symm)
  have hS : ∑ p, μ p*(∑ t, S p t) < ∑ p, μ p := calc
    _ = ∑ t, ∑ p, μ p*S p t := by simp_rw [mul_sum]; rw [sum_comm]
    _ = (∑ t : T, ∑ p, μ p*S p (.inl t)) + ∑ i : I, ∑ p, μ p*S p (.inr i) := Fintype.sum_sum_type _
    _ ≤ (Fintype.card T : ℝ)*ρ + (Fintype.card I : ℝ)*β := by
      apply add_le_add
      · simpa only [card_univ,nsmul_eq_mul] using
          (univ.sum_le_card_nsmul (fun t : T => ∑ p, μ p*S p (.inl t)) ρ
            (fun t _ => hu _ _ t.2))
      · simpa only [card_univ,nsmul_eq_mul] using
          (univ.sum_le_card_nsmul (fun i : I => ∑ p, μ p*S p (.inr i)) β (fun i _ => hi i))
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcT hρ) le_rfl
    _ < _ := hb
  obtain ⟨p,f,hp,hf,hg⟩ := E713.Slots.exists_pivot_slots μ hμ w hn hw A B hab C hc hS
  refine ⟨p,f,hp,hf,?_,?_⟩
  · intro u v huv; exact (penalty_lt_one _).1 (hg (.inl ⟨(u,v),huv⟩))
  · intro i; exact (penalty_lt_one _).1 (hg (.inr i))

/-- Mixture weights of the pivot and the two leaders. -/
noncomputable def pivotMass (M : P → Bool → ℝ) (p : P) : ℝ := M p false * M p true

noncomputable def pairMass (σ : P → Bool → V → ℝ) (A B : V) : ℝ :=
  ∑ p, σ p false A * σ p true B

/-- The left/right joint head marginal under the pivot mass is the ordinary
(non-normalized) walk count. This is valid for arbitrary tests on the two
heads, including a per-leader-pair completion-oracle predicate. -/
lemma pivot_marginal (M : P → Bool → ℝ) (σ : P → Bool → V → ℝ)
    (w : P → Bool → D → ℝ) (head : D → V)
    (hrow : ∀ p s A, M p s * row (w p s) head A = σ p s A) (C : V → V → ℝ) :
    (∑ p, pivotMass M p * pairEval (w p false) (w p true) (fun a b => C (head a) (head b)))
      = ∑ A, ∑ B, pairMass σ A B * C A B := by
  simp_rw [pairEval_comp, pairEval, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro A _
  rw [sum_comm]
  apply sum_congr rfl; intro B _
  simp only [pairMass, sum_mul]
  apply sum_congr rfl; intro p _
  rw [← hrow p false A,← hrow p true B]
  dsimp [pivotMass]; ring

/-- Simultaneous selection with a leader law obtained from either endpoint of
an oriented pivot. The unary loss ρ is a *normalized per-pivot* collision
probability. The incidence loss β is an *unnormalized* total count of walks
whose head-pair is bad. -/
theorem choose_leaders (side : U → Bool) (ends : I → Bool → U)
    (hs : ∀ i s, side (ends i s) = s)
    (M : P → Bool → ℝ) (hM : ∀ p s, 0 ≤ M p s)
    (σ : P → Bool → V → ℝ) (w : P → Bool → D → ℝ)
    (hn : ∀ p s x, 0 ≤ w p s x) (hw : ∀ p, 0 < pivotMass M p → ∀ s, ∑ e, w p s e = 1)
    (head : D → V) (hrow : ∀ p s A, M p s * row (w p s) head A = σ p s A)
    (F : D → Finset L) (Good : V → V → Prop) {ρ β : ℝ} (hρ : 0 ≤ ρ)
    (hu : ∀ p, 0 < pivotMass M p → ∀ s t,
      pairEval (w p s) (w p t) (fun a b => penalty (Disjoint (F a) (F b))) ≤ ρ)
    (hi : (∑ A, ∑ B, if Good A B then 0 else pairMass σ A B) ≤ β)
    (hb : (Fintype.card U : ℝ)^2*(ρ*(∑ p, pivotMass M p)) + (Fintype.card I : ℝ)*β < ∑ p, pivotMass M p) :
    ∃ p, ∃ f : U → D, 0 < pivotMass M p ∧ (∀ u, 0 < w p (side u) (f u)) ∧
      Pairwise (fun u v => Disjoint (F (f u)) (F (f v))) ∧
      ∀ i, Good (head (f (ends i false))) (head (f (ends i true))) := by
  have hμ (p : P) : 0 ≤ pivotMass M p := mul_nonneg (hM p false) (hM p true)
  refine choose_mixed (pivotMass M) hμ (fun p u => w p (side u)) (fun p u => hn p (side u))
    (fun p hp u => hw p hp (side u)) (fun i => ends i false) (fun i => ends i true) ?_
    F (fun _ a b => Good (head a) (head b)) (mul_nonneg hρ (sum_nonneg fun p _ => hμ p)) ?_ ?_ hb
  · intro i h; have hh := congrArg side h; simp only [hs] at hh; cases hh
  · intro u v _
    rw [mul_sum]
    apply sum_le_sum; intro p _
    rcases (hμ p).eq_or_lt with he|hp
    · simp [← he]
    · rw [mul_comm ρ]
      exact mul_le_mul_of_nonneg_left (hu p hp _ _) (hμ p)
  · intro i
    simp only [hs]
    rw [pivot_marginal M σ w head hrow (fun A B => penalty (Good A B))]
    convert hi using 1
    congr 1
    funext A
    apply sum_congr rfl; intro B _
    by_cases hh : Good A B <;> simp [penalty,hh]

end E713.RichSelect
