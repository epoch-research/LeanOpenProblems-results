import Submission.Basic

/-! # Elementary finite counting tools -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos571

variable {A B : Type}

/-- Exchanging the roles in an incidence count. -/
theorem swap_filter (s : Finset A) (t : Finset B) (r : A → B → Prop)
    [∀ x y, Decidable (r x y)] :
    ∑ x ∈ s, #(t.filter (r x)) = ∑ y ∈ t, #(s.filter (fun x => r x y)) :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

theorem sum_cap {s : Finset A} {f : A → ℕ} {b : ℕ} (h : ∀ x ∈ s, f x ≤ b) :
    ∑ x ∈ s, f x ≤ #s * b := by
  simpa using sum_le_sum h

theorem cap_sum {s : Finset A} {f : A → ℕ} {b : ℕ} (h : ∀ x ∈ s, b ≤ f x) :
    #s * b ≤ ∑ x ∈ s, f x := by
  simpa using sum_le_sum h

theorem count_fibers {s : Finset A} {t : Finset B} (f : A → B)
    (h : ∀ x ∈ s, f x ∈ t) {b : ℕ}
    (hb : ∀ y ∈ t, #(s.filter (fun x => f x = y)) ≤ b) : #s ≤ #t * b := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) (fun _ h' => h _ h')]
  exact sum_cap hb

theorem count_fibers_mul {s : Finset A} {t : Finset B} (f : A → B)
    (h : ∀ x ∈ s, f x ∈ t) {b m : ℕ}
    (hb : ∀ y ∈ t, m * #(s.filter (fun x => f x = y)) ≤ b) : m * #s ≤ #t * b := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) (fun _ h' => h _ h'), mul_sum]
  exact sum_cap hb

theorem count_cover_mul {s : Finset A} {t : Finset B} (F : B → Finset A)
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ F i) {b m : ℕ}
    (hb : ∀ i ∈ t, m * #(F i) ≤ b) : m * #s ≤ #t * b := by
  have hs : s ⊆ t.biUnion F := fun x hx => mem_biUnion.mpr (h x hx)
  have hle := (card_le_card hs).trans card_biUnion_le
  refine (Nat.mul_le_mul_left m hle).trans ?_
  rw [mul_sum]
  exact sum_cap hb

theorem large_fiber [DecidableEq B] {s : Finset A} {t : Finset B} (f : A → B)
    (h : ∀ x ∈ s, f x ∈ t) (ht : t.Nonempty) :
    ∃ y ∈ t, #s ≤ #t * #(s.filter (fun x => f x = y)) := by
  apply exists_le_of_sum_le ht
  rw [← mul_sum, ← card_eq_sum_card_fiberwise (s := s) (f := f) (t := t) (fun _ h' => h _ h')]
  simp

variable {V : Type} [Fintype V]

theorem ng_mono_to {G : SimpleGraph V} (x : V) {s : Finset V} (h : ∀ y ∈ s, G.Adj x y) :
    #s ≤ #(ng G x) :=
  card_le_card (fun y hy => (mem_ng ..).mpr (h y hy))

theorem ec_eq (G : SimpleGraph V) [DecidableRel G.Adj] : ec G = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges, ec]
  apply sum_congr rfl
  intro x _
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

/-- Any set of distinct directed edges contributes to the arc count. -/
theorem le_ec {G : SimpleGraph V} (s : Finset A) (f g : A → V)
    (h : ∀ x ∈ s, G.Adj (f x) (g x))
    (inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y → x = y) :
    #s ≤ ec G := by
  rw [ec, card_eq_sum_card_fiberwise (s := s) (f := f) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro v _
  refine card_le_card_of_injOn g ?_ ?_
  · intro x hx
    obtain ⟨hx0, hx1⟩ := mem_filter.mp hx
    rw [← hx1]
    exact (mem_ng ..).mpr (h x hx0)
  · intro x hx y hy e
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact inj _ hx _ hy (hx'.trans hy'.symm) e

end Erdos571
