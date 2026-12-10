import Submission.W3Base

/-! # Counting paths that fail a cross condition -/

namespace Erdos713.W3

open Finset Erdos713.W3.Path
open scoped Classical

variable {X : Type*} [Fintype X]

private theorem cnt_eq_card_filter (P : X → Prop) [DecidablePred P] :
    cnt P = (univ.filter P).card := by
  unfold cnt
  congr

/-- Values represented at `z` by an allowed endpoint label. -/
private noncomputable def endYs (f : X → Equiv.Perm X) (ok : X → X → Prop)
    (W : Finset X) (z : X) : Finset X :=
  (univ.filter (fun b => b ∉ W ∧ ok b z)).image (fun b => f b z)

variable {f : X → Equiv.Perm X} {ok : X → X → Prop} {W : Finset X}

private theorem mem_endYs {z y : X} :
    y ∈ endYs f ok W z ↔ ∃ b ∉ W, ok b z ∧ f b z = y := by
  simp [endYs, and_assoc]

/-- By Latin injectivity the missing endpoint values are as numerous as the
excluded labels, each of which is either not `ok` or belongs to `W`. -/
private theorem missing_endYs_le (hl : Latin f ok) (W : Finset X) (z : X) :
    (endYs f ok W z)ᶜ.card ≤ cnt (fun b => ¬ ok b z) + W.card := by
  classical
  let s := univ.filter (fun b => b ∉ W ∧ ok b z)
  have hs : (endYs f ok W z).card = s.card := by
    apply card_image_of_injOn
    intro a ha b hb h
    exact hl (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2 h
  have hsub : sᶜ ⊆ (univ.filter (fun b => ¬ ok b z)) ∪ W := by
    intro b hb
    by_cases hw : b ∈ W <;> simp_all [s]
  rw [cnt_eq_card_filter]
  calc
    _ = sᶜ.card := by simp only [card_compl, hs]
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _

private theorem cross_fiber_le (hl : Latin f ok) (W : Finset X) (d e x : X) :
    cnt (fun a => ok a x ∧ ¬ cross f ok W d e x a) ≤
      cnt (fun b => ¬ ok b (x2 f d e x)) + (2 + W.card) := by
  classical
  let z := x2 f d e x
  let holes := (endYs f ok W z)ᶜ
  -- Map a bad label to its `y2`. A coordinate collision forces one of two
  -- values of `y2`; otherwise the endpoint must be unrepresented.
  calc
    _ ≤ (insert (f e z) (insert (f d z) holes)).card := by
      rw [cnt_eq_card_filter]
      apply card_le_card_of_injOn (y2 f d e x)
      · intro a ha
        simp only [mem_coe, mem_insert, holes, mem_compl, mem_endYs]
        by_cases h₁ : x1 f d x a = z
        · exact Or.inl (congrArg (f e) h₁)
        by_cases h₂ : y2 f d e x a = f d z
        · exact Or.inr (Or.inl h₂)
        exact Or.inr (Or.inr (fun h => (mem_filter.mp ha).2.2 ⟨h₁, h₂, h⟩))
      · intro a ha b hb h
        exact hl (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
          ((f d).symm.injective ((f e).injective h))
    _ ≤ holes.card + 1 + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
    _ ≤ cnt (fun b => ¬ ok b z) + (2 + W.card) := by
      have h : holes.card ≤ cnt (fun b => ¬ ok b z) + W.card := missing_endYs_le hl W z
      omega

/-- Count the bad cross paths with an `ok` initial label. -/
theorem count_not_cross (hl : Latin f ok) :
    (∑ d : X, ∑ e : X, ∑ x : X, cnt (fun a : X => ok a x ∧ ¬ cross f ok W d e x a)) ≤
      Fintype.card X ^ 2 * miss ok + (2 + W.card) * Fintype.card X ^ 3 := by
  classical
  let m (z : X) := cnt (fun b => ¬ ok b z)
  have hm (d e : X) : (∑ x, m (x2 f d e x)) = miss ok :=
    Equiv.sum_comp ((f d).trans (f e).symm) m
  calc
    _ ≤ ∑ d : X, ∑ e : X, ∑ x : X, (m (x2 f d e x) + (2 + W.card)) :=
      sum_le_sum fun d _ => sum_le_sum fun e _ => sum_le_sum fun x _ =>
        cross_fiber_le hl W d e x
    _ = _ := by
      simp only [sum_add_distrib, hm, sum_const, card_univ, Nat.nsmul_eq_mul]
      ring

end Erdos713.W3
