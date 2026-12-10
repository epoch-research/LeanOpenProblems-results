import Submission.StationaryTreeSubtree

/-!
# Finite event probabilities for stationary tree laws

The elementary finite-sum interface avoids measurability hypotheses. It
includes union bounds for heterogeneous families of connected subtrees.
-/

noncomputable section

open scoped Classical

namespace Erdos571.StationaryTree

open Finset SimpleGraph

section FiniteEvents

variable {Ω I : Type*} [Fintype Ω]

/-- The mass of an event for a finite real-valued weight. -/
def eventMass (w : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ x, if E x then w x else 0

lemma eventMass_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (E : Ω → Prop) :
    0 ≤ eventMass w E :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw x]

lemma eventMass_pos_iff {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (E : Ω → Prop) :
    0 < eventMass w E ↔ ∃ x, E x ∧ 0 < w x := by
  have hn (x : Ω) : 0 ≤ (if E x then w x else 0) := by
    split_ifs <;> simp [hw x]
  rw [eventMass, Finset.sum_pos_iff_of_nonneg (fun x _ => hn x)]
  constructor
  · rintro ⟨x, _, hx⟩
    by_cases he : E x
    · exact ⟨x, he, by simpa [he] using hx⟩
    · simp [he] at hx
  · rintro ⟨x, he, hx⟩
    exact ⟨x, Finset.mem_univ _, by simpa [he] using hx⟩

lemma eventMass_congr (w : Ω → ℝ) {E F : Ω → Prop} (h : ∀ x, E x ↔ F x) :
    eventMass w E = eventMass w F := by
  unfold eventMass
  simp_rw [h]

lemma eventMass_mono {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) {E F : Ω → Prop}
    (h : ∀ x, E x → F x) : eventMass w E ≤ eventMass w F := by
  apply Finset.sum_le_sum
  intro x _
  by_cases he : E x
  · simp [he, h x he]
  · simp only [if_neg he]
    split_ifs <;> simp [hw x]

@[simp] lemma eventMass_true (w : Ω → ℝ) : eventMass w (fun _ => True) = ∑ x, w x := by
  simp [eventMass]

@[simp] lemma eventMass_false (w : Ω → ℝ) : eventMass w (fun _ => False) = 0 := by
  simp [eventMass]

lemma eventMass_add_compl (w : Ω → ℝ) (E : Ω → Prop) :
    eventMass w E + eventMass w (fun x => ¬E x) = ∑ x, w x := by
  rw [eventMass, eventMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x <;> simp [hx]

lemma eventMass_union_le [Fintype I] {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (E : I → Ω → Prop) : eventMass w (fun x => ∃ i, E i x) ≤ ∑ i, eventMass w (E i) := by
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases he : ∃ i, E i x
  · obtain ⟨i, hi⟩ := he
    rw [if_pos ⟨i, hi⟩]
    calc
      w x = (if E i x then w x else 0) := (if_pos hi).symm
      _ ≤ ∑ j : I, if E j x then w x else 0 :=
        Finset.single_le_sum (f := fun j => if E j x then w x else 0)
          (fun j _ => by split_ifs <;> simp [hw x]) (Finset.mem_univ i)
  · rw [if_neg he]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw x]

lemma eventMass_or_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (E F : Ω → Prop) :
    eventMass w (fun x => E x ∨ F x) ≤ eventMass w E + eventMass w F := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases he : E x <;> by_cases hf : F x <;> simp [he, hf, hw x]

end FiniteEvents

variable {W A V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Probability of a tree-assignment event. Normalization requires `T.IsTree`. -/
def prob [Fintype W] (T : SimpleGraph W) (E : (W → V) → Prop) : ℝ :=
  eventMass (weight G T) E

lemma prob_nonneg [Fintype W] (T : SimpleGraph W) (E : (W → V) → Prop) :
    0 ≤ prob G T E := eventMass_nonneg (weight_nonneg G T) E

lemma prob_pos_iff [Fintype W] (T : SimpleGraph W) (E : (W → V) → Prop) :
    0 < prob G T E ↔ ∃ φ, E φ ∧ 0 < weight G T φ :=
  eventMass_pos_iff (weight_nonneg G T) E

lemma prob_congr [Fintype W] (T : SimpleGraph W) {E F : (W → V) → Prop}
    (h : ∀ φ, E φ ↔ F φ) : prob G T E = prob G T F := eventMass_congr _ h

lemma prob_mono [Fintype W] (T : SimpleGraph W) {E F : (W → V) → Prop}
    (h : ∀ φ, E φ → F φ) : prob G T E ≤ prob G T F :=
  eventMass_mono (weight_nonneg G T) h

lemma prob_true [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) : prob G T (fun _ => True) = 1 := by
  rw [prob, eventMass_true, sum_weight G hG hT]

@[simp] lemma prob_false [Fintype W] (T : SimpleGraph W) : prob G T (fun _ => False) = 0 :=
  eventMass_false _

lemma prob_le_one [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (E : (W → V) → Prop) : prob G T E ≤ 1 := by
  rw [← prob_true G hG hT]
  exact prob_mono G T (fun _ _ => trivial)

lemma prob_add_compl [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (E : (W → V) → Prop) :
    prob G T E + prob G T (fun φ => ¬E φ) = 1 := by
  rw [prob, prob, eventMass_add_compl, sum_weight G hG hT]

/-- Partition any event by a second event. -/
lemma prob_and_add_and_not [Fintype W] (T : SimpleGraph W)
    (E F : (W → V) → Prop) :
    prob G T (fun φ => E φ ∧ F φ) + prob G T (fun φ => E φ ∧ ¬F φ) = prob G T E := by
  unfold prob eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro φ _
  by_cases he : E φ <;> by_cases hf : F φ <;> simp [he, hf]

lemma prob_not [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (E : (W → V) → Prop) :
    prob G T (fun φ => ¬E φ) = 1 - prob G T E := by
  linarith [prob_add_compl G hG hT E]

lemma prob_union_le {I : Type*} [Fintype I] [Fintype W] (T : SimpleGraph W)
    (E : I → (W → V) → Prop) :
    prob G T (fun φ => ∃ i, E i φ) ≤ ∑ i, prob G T (E i) :=
  eventMass_union_le (weight_nonneg G T) E

lemma prob_or_le [Fintype W] (T : SimpleGraph W) (E F : (W → V) → Prop) :
    prob G T (fun φ => E φ ∨ F φ) ≤ prob G T E + prob G T F :=
  eventMass_or_le (weight_nonneg G T) E F

lemma prob_eq_expect_indicator [Fintype W] (T : SimpleGraph W) (E : (W → V) → Prop) :
    prob G T E = ∑ φ, weight G T φ * if E φ then 1 else 0 := by
  simp only [prob, eventMass, mul_ite, mul_one, mul_zero]

@[simp] lemma prob_assignment [Fintype W] (T : SimpleGraph W) (ψ : W → V) :
    prob G T (fun φ => φ = ψ) = weight G T ψ := by
  classical
  unfold prob eventMass
  exact (@Finset.sum_ite_eq' (W → V) ℝ _ (Classical.decEq _)
      Finset.univ ψ (weight G T)).trans
    (if_pos (Finset.mem_univ ψ))

lemma prob_hom [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) : prob G T (IsHom G T) = 1 := by
  unfold prob eventMass
  have hpoint (φ : W → V) : (if IsHom G T φ then weight G T φ else 0) = weight G T φ := by
    by_cases h : IsHom G T φ <;> simp [weight, h]
  simp_rw [hpoint]
  exact sum_weight G hG hT

lemma prob_restrict_leaf (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} {v p : W} (h : Leaf T v p) (E : (Without v → V) → Prop) :
    prob G T (fun φ => E (fun w => φ w.val)) = prob G (prune T v) E := by
  simp only [prob_eq_expect_indicator]
  convert sum_weight_restrict_leaf G hG h (fun ψ => if E ψ then 1 else 0) using 2
  ext ψ
  simp

/-- The one-vertex marginal in the enumeration-independent event interface. -/
theorem prob_vertex [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (r : W) (a : V) :
    prob G T (fun φ => φ r = a) = pi G a := vertex_marginal G hG hT r a

/-- Event version of the exact connected-subtree marginal identity. -/
theorem prob_subtree (hG : ∀ v, 0 < G.degree v) [Fintype A] [Fintype W]
    {S : SimpleGraph A} {T : SimpleGraph W} (hS : S.Connected) (hT : T.IsTree)
    (e : Copy S T) (E : (A → V) → Prop) :
    prob G T (fun φ => E (φ ∘ e)) = prob G S E := by
  simp only [prob_eq_expect_indicator]
  exact sum_weight_subtree_copy G hG hS hT e (fun ψ => if E ψ then 1 else 0)

/-- Point-assignment form of the connected-subtree event marginal. -/
theorem prob_subtree_assignment (hG : ∀ v, 0 < G.degree v) [Fintype A] [Fintype W]
    {S : SimpleGraph A} {T : SimpleGraph W} (hS : S.Connected) (hT : T.IsTree)
    (e : Copy S T) (ψ : A → V) :
    prob G T (fun φ => φ ∘ e = ψ) = weight G S ψ := by
  rw [prob_subtree G hG hS hT e (fun η => η = ψ), prob_assignment]

end Erdos571.StationaryTree
