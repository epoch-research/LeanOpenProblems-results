import Submission.StationaryTreeTails

/-!
# Counting consequences, derived from the tree law

No tree-count estimate is an input. The full-atom bound converts weighted
mass into a lower bound for the number of actual injective homomorphisms.
-/

noncomputable section

open scoped Classical

namespace Erdos571.StationaryTree

open Finset SimpleGraph

variable {W V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Bundled graph homomorphisms are exactly the assignments in the support predicate. -/
def homAssignmentEquiv (T : SimpleGraph W) : (T →g G) ≃ {φ : W → V // IsHom G T φ} where
  toFun f := ⟨f, fun {_ _} hab => f.map_rel hab⟩
  invFun φ := ⟨φ.val, fun {_ _} hab => φ.property hab⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The stationary law is normalized on the bundled homomorphism type itself. -/
theorem sum_hom_weight [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} [Fintype (T →g G)] (hT : T.IsTree) : ∑ f : T →g G, weight G T f = 1 := by
  calc
    _ = ∑ φ : {φ : W → V // IsHom G T φ}, weight G T φ.val :=
      Fintype.sum_equiv (homAssignmentEquiv G T) _ _ (fun _ => rfl)
    _ = ∑ φ ∈ (Finset.univ.filter (IsHom G T)), weight G T φ :=
      (Finset.sum_subtype _ (by simp) _).symm
    _ = ∑ φ : W → V, weight G T φ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro φ hφ hn
      exact weight_of_not_hom G (fun hh => hn (Finset.mem_filter.mpr ⟨hφ, hh⟩))
    _ = 1 := sum_weight G hG hT

/-- Number of homomorphisms satisfying an event, counted as labelled assignments. -/
def homEventCount [Fintype W] (T : SimpleGraph W) (E : (W → V) → Prop) : ℕ :=
  (Finset.univ.filter (fun φ : W → V => IsHom G T φ ∧ E φ)).card

lemma prob_eq_sum_hom_filter [Fintype W] (T : SimpleGraph W) (E : (W → V) → Prop) :
    prob G T E = ∑ φ ∈ (Finset.univ.filter (fun φ => IsHom G T φ ∧ E φ)), weight G T φ := by
  unfold prob eventMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro φ _
  by_cases hh : IsHom G T φ <;> by_cases he : E φ <;>
    simp [hh, he, weight_of_not_hom G]

/-- Weighted event mass is at most its count times the maximum tree atom. -/
theorem prob_le_homEventCount_div [Nonempty V] {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) [Fintype W]
    {T : SimpleGraph W} [Fintype T.edgeSet] (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card) (E : (W → V) → Prop) :
    prob G T E ≤ (homEventCount G T E : ℝ) /
      ((Fintype.card V : ℝ) * d ^ T.edgeFinset.card) := by
  rw [prob_eq_sum_hom_filter]
  calc
    _ ≤ ∑ _φ ∈ (Finset.univ.filter (fun φ => IsHom G T φ ∧ E φ)),
        1 / ((Fintype.card V : ℝ) * d ^ T.edgeFinset.card) :=
      Finset.sum_le_sum fun φ _ => weight_le_inv_card_pow G hd hmin hT he φ
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, homEventCount, div_eq_mul_inv, one_mul]

/-- Conversely, multiply probability by `n d^e` to obtain a lower bound on counts. -/
theorem prob_mul_le_homEventCount [Nonempty V] {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) [Fintype W]
    {T : SimpleGraph W} [Fintype T.edgeSet] (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card) (E : (W → V) → Prop) :
    prob G T E * ((Fintype.card V : ℝ) * d ^ T.edgeFinset.card) ≤ (homEventCount G T E : ℝ) := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (le_div_iff₀ (mul_pos hn (pow_pos hd _))).mp
    (prob_le_homEventCount_div G hd hmin hT he E)

/-- Ordinary graph copies, not induced embeddings, correspond to injective supported assignments. -/
def copyAssignmentEquiv (T : SimpleGraph W) :
    Copy T G ≃ {φ : W → V // IsHom G T φ ∧ Function.Injective φ} where
  toFun f := ⟨f, fun {_ _} hab => f.toHom.map_rel hab, f.injective⟩
  invFun φ := ⟨⟨φ.val, fun {_ _} hab => φ.property.1 hab⟩, φ.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableRel G.Adj] in
lemma homEventCount_injective [Fintype W] (T : SimpleGraph W) [Fintype (Copy T G)] :
    homEventCount G T Function.Injective = Fintype.card (Copy T G) := by
  calc
    _ = Fintype.card {φ : W → V // IsHom G T φ ∧ Function.Injective φ} := by
      exact (Fintype.card_of_subtype _ (fun φ => by simp)).symm
    _ = _ := Fintype.card_congr (copyAssignmentEquiv G T).symm

/-- A proved injective tree-count lower bound, requiring no count assumption. -/
theorem card_copies_ge [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ)) [Fintype W]
    {T : SimpleGraph W} [Fintype T.edgeSet] [Fintype (Copy T G)] (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card) :
    (1 - (Nat.choose (Fintype.card W) 2 : ℝ) / d) *
      ((Fintype.card V : ℝ) * d ^ T.edgeFinset.card) ≤ (Fintype.card (Copy T G) : ℝ) := by
  rw [← homEventCount_injective G T]
  calc
    _ ≤ prob G T Function.Injective * ((Fintype.card V : ℝ) * d ^ T.edgeFinset.card) :=
      mul_le_mul_of_nonneg_right (injective_prob_ge G hG hd hmin hT)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hd.le _))
    _ ≤ _ := prob_mul_le_homEventCount G hd hmin hT he Function.Injective

/-- Count clean injective homomorphisms using ordinary connected-subtree event bounds. -/
theorem clean_count_ge [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {I : Type*} [Fintype I] {B : I → Type*} [∀ i, Fintype (B i)] [Fintype W]
    {T : SimpleGraph W} [Fintype T.edgeSet] (S : ∀ i, SimpleGraph (B i))
    (hS : ∀ i, (S i).Connected) (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card)
    (e : ∀ i, Copy (S i) T) (E : ∀ i, (B i → V) → Prop) :
    (1 - (Nat.choose (Fintype.card W) 2 : ℝ) / d - ∑ i, injectiveEvent G (S i) (E i)) *
      ((Fintype.card V : ℝ) * d ^ T.edgeFinset.card) ≤
      (homEventCount G T (fun φ => Function.Injective φ ∧ ∀ i, ¬E i (φ ∘ e i)) : ℝ) := by
  calc
    _ ≤ injectiveEvent G T (fun φ => ∀ i, ¬E i (φ ∘ e i)) *
        ((Fintype.card V : ℝ) * d ^ T.edgeFinset.card) :=
      mul_le_mul_of_nonneg_right (clean_prob_ge G S hG hd hmin hS hT e E)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hd.le _))
    _ ≤ _ := prob_mul_le_homEventCount G hd hmin hT he _

end Erdos571.StationaryTree
