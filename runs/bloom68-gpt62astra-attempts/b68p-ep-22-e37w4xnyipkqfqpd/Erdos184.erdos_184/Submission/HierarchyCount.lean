import Submission.Basic

/-! # Directed incidence accounting on a fixed finite ambient set

`inc E A B` counts ordered incidences, with no disjointness assumption. A `Boundary`
certificate keeps an exceptional set *outside* the current region. Only the number
of nonexceptional crossing edges is needed, not the edges' history.
-/
namespace EG.Hierarchy
noncomputable section
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
@[simp] theorem size_empty : sz (∅ : Finset V) = 0 := by simp [sz, ElementaryBucketSampling.sz]

omit [DecidableEq V] in
theorem size_nn (A : Finset V) : 0 ≤ sz A := Nat.cast_nonneg _

omit [DecidableEq V] in
theorem size_mono {A B : Finset V} (h : A ⊆ B) : sz A ≤ sz B := Nat.cast_le.mpr (card_le_card h)

theorem size_union (A B : Finset V) : sz (A ∪ B) ≤ sz A + sz B := by
  change ((A ∪ B).card : ℝ) ≤ A.card + B.card; exact_mod_cast card_union_le A B

omit [DecidableEq V] in
theorem size_const (A : Finset V) (v : ℝ) : ∑ _x ∈ A, v = sz A * v := by
  simp [sz, ElementaryBucketSampling.sz]

theorem nb_mono (E : Edges V) {A B : Finset V} (h : A ⊆ B) (x : V) : nb E A x ⊆ nb E B x :=
  filter_subset_filter _ h

def inc (E : Edges V) (A B : Finset V) : ℝ := ∑ x ∈ A, sz (nb E B x)

@[simp] theorem inc_empty_right (E : Edges V) (A : Finset V) : inc E A ∅ = 0 := by
  simp [inc, nb]

theorem inc_nn (E : Edges V) (A B : Finset V) : 0 ≤ inc E A B :=
  sum_nonneg fun _ _ => size_nn _

theorem inc_mono (E : Edges V) {A B A' B' : Finset V} (ha : A ⊆ A') (hb : B ⊆ B') :
    inc E A B ≤ inc E A' B' :=
  (sum_le_sum fun x _ => size_mono (nb_mono E hb x)).trans
    (sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => size_nn _)

theorem inc_comm (E : Edges V) (A B : Finset V) : inc E A B = inc E B A := by
  have eqn (P Q : Finset V) : inc E P Q = ∑ x ∈ P, ∑ y ∈ Q, if s(x,y) ∈ E then (1:ℝ) else 0 := by
    unfold inc; exact sum_congr rfl fun _ _ => natCast_card_filter _ _
  rw [eqn, eqn B, sum_comm]; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _
  rw [Sym2.eq_swap (a := x) (b := y)]

theorem inc_left_union (E : Edges V) (A B Q : Finset V) : inc E (A ∪ B) Q ≤ inc E A Q + inc E B Q := by
  have h := sum_union_inter (s₁ := A) (s₂ := B) (f := fun x => sz (nb E Q x))
  exact le_of_le_of_eq (le_add_of_nonneg_right (sum_nonneg fun _ _ => size_nn _)) h

theorem inc_right_union (E : Edges V) (Q A B : Finset V) : inc E Q (A ∪ B) ≤ inc E Q A + inc E Q B := by
  simpa only [inc_comm E Q] using inc_left_union E A B Q

theorem inc_le_prod (E : Edges V) (A B : Finset V) : inc E A B ≤ sz A * sz B := by
  rw [← size_const]; exact sum_le_sum fun _ _ => size_mono (filter_subset ..)

theorem inc_eq_countTo (E : Edges V) (P X : Finset V) {Y : Finset V} (hY : Y ⊆ P) :
    inc E X Y = ElementaryBucketSampling.countTo (nb E P) X Y := by
  apply sum_congr rfl; intro x _; congr 1; ext y; simp only [nb, mem_filter, mem_inter]; tauto_set

/-- Counting unordered edges by ordered pairs only weakens the lower bound. -/
theorem card_le_inc {E : Edges V} {S : Finset V} (hon : On E S) : sz E ≤ inc E S S := by
  let F := (S ×ˢ S).filter fun p => s(p.1,p.2) ∈ E
  have hsub : E ⊆ F.image (fun p => s(p.1,p.2)) := by
    intro e; induction e using Sym2.inductionOn with
    | _ x y => intro he; have h := hon x y he
               exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩, he⟩, rfl⟩
  calc sz E ≤ sz F := (size_mono hsub).trans (Nat.cast_le.mpr card_image_le)
       _ = ∑ p ∈ S ×ˢ S, if s(p.1,p.2) ∈ E then (1:ℝ) else 0 := natCast_card_filter _ _
       _ = ∑ x ∈ S, ∑ y ∈ S, if s(x,y) ∈ E then (1:ℝ) else 0 := sum_product' S S (fun x y => if s(x,y) ∈ E then (1:ℝ) else 0)
       _ = _ := sum_congr rfl fun _ _ => (natCast_card_filter _ _).symm

/-- Energy lost by removing vertices. -/
theorem energy_remove (E : Edges V) {P T B : Finset V} (hTP : T ⊆ P) (hP : P ⊆ T ∪ B) :
    inc E P P ≤ inc E T T + 2 * sz P * sz B := by
  have h₁ := (inc_mono E hP (Subset.rfl : P ⊆ P)).trans (inc_left_union E T B P)
  have h₂ := (inc_mono E (Subset.rfl : T ⊆ T) hP).trans (inc_right_union E T T B)
  have h₃ := (inc_le_prod E T B).trans (mul_le_mul_of_nonneg_right (size_mono hTP) (size_nn B))
  linarith only [h₁,h₂,h₃,inc_le_prod E B P]

theorem energy_union (E : Edges V) (X R : Finset V) :
    inc E (X ∪ R) (X ∪ R) ≤ inc E X X + inc E R R + 2 * inc E X R := by
  linarith only [inc_left_union E X R (X ∪ R), inc_right_union E X X R,
    inc_right_union E R X R, inc_comm E R X]

/-- Exterior vertices in `Z` need not have small degree; all other exterior
incidences together have budget `q`. -/
def Boundary (E : Edges V) (S P : Finset V) (z q : ℝ) : Prop :=
  ∃ Z ⊆ S \ P, sz Z ≤ z ∧ inc E P (S \ (P ∪ Z)) ≤ q

theorem Boundary.mono {E : Edges V} {S P : Finset V} {z q z' q' : ℝ} (h : Boundary E S P z q)
    (hz : z ≤ z') (hq : q ≤ q') : Boundary E S P z' q' := by
  obtain ⟨Z,hZ,h₁,h₂⟩ := h; exact ⟨Z,hZ,h₁.trans hz,h₂.trans hq⟩

/-- Inherit the exterior certificate after a split or cleanup, adding the
separator to the exceptional set and the cut to the unexceptional count. -/
theorem Boundary.restrict {E : Edges V} {S P T W : Finset V} {z q w b : ℝ}
    (h : Boundary E S P z q) (ht : T ⊆ P) (hw : W ⊆ S \ T) (hw' : sz W ≤ w)
    (hb : inc E T (P \ (T ∪ W)) ≤ b) : Boundary E S T (z+w) (q+b) := by
  obtain ⟨Z,hZ,h₁,h₂⟩ := h
  have hZ' : Z ⊆ S \ T := fun _ hx => mem_sdiff.mpr ⟨(mem_sdiff.mp (hZ hx)).1, fun hh => (mem_sdiff.mp (hZ hx)).2 (ht hh)⟩
  refine ⟨Z ∪ W, union_subset hZ' hw, (size_union ..).trans (add_le_add h₁ hw'), ?_⟩
  have hsub : S \ (T ∪ (Z ∪ W)) ⊆ (S \ (P ∪ Z)) ∪ (P \ (T ∪ W)) := by
    intro x hx; simp only [mem_sdiff, mem_union] at *; tauto
  exact ((inc_mono E Subset.rfl hsub).trans (inc_right_union ..)).trans
    (add_le_add ((inc_mono E ht Subset.rfl).trans h₂) hb)

end
end EG.Hierarchy
