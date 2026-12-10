import Submission.E66World

/-! # A deterministic partition of representations

Splitting at whole raw frames introduces no ambiguity on the near contribution.
All missed ordered representations are bounded by the ordered tiny term and twice
an oriented middle range. These estimates are pointwise in the activation outcome.
-/

noncomputable section

namespace Erdos66.World

open Finset Finset.HasAntidiagonal AdditiveCombinatorics

variable (G : World)

/-- Only activate frames which belong to the supplied family. -/
def restrictTo (V : Finset Window.Raw) (ω : G.Ω) : G.Ω :=
  fun v ↦ if v ∈ V then ω v else none

theorem mem_restrictTo (V : Finset Window.Raw) (ω : G.Ω) (x : ℕ) :
    x ∈ G.A (G.restrictTo V ω) ↔ x ∈ G.A ω ∧ G.ctx x ∈ V := by
  classical
  rw [G.mem_A, G.mem_A]
  by_cases h : G.ctx x ∈ V <;> simp [restrictTo, h]

/-- Counting exactly the ordered pairs of frames in `V` is equivalent to
representations by the restricted set of summands. -/
theorem sumRep_restrictTo (V : Finset Window.Raw) (ω : G.Ω) {n M : ℕ}
    (hn : n ≤ M) (hV : V ⊆ G.layout.frames M) :
    sumRep (G.A (G.restrictTo V ω)) n =
      ∑ v ∈ V, ∑ w ∈ V, G.edge n v w (ω v) (ω w) := by
  classical
  rw [G.sumRep_A _ hn]
  trans ∑ v ∈ V, ∑ w ∈ G.layout.frames M,
      G.edge n v w ((G.restrictTo V ω) v) ((G.restrictTo V ω) w)
  · symm
    apply sum_subset hV
    intro v hv hnot
    simp [restrictTo, hnot, edge]
  · apply sum_congr rfl
    intro v hv
    rw [show G.restrictTo V ω v = ω v from if_pos hv]
    trans ∑ w ∈ V, G.edge n v w (ω v) ((G.restrictTo V ω) w)
    · symm
      apply sum_subset hV
      intro w hw hnot
      cases h : ω v <;> simp [restrictTo, hnot, edge]
    · apply sum_congr rfl
      intro w hw
      rw [show G.restrictTo V ω w = ω w from if_pos hw]

/-- Ordered pairs with at least one tiny summand, in the definition used by the tiny-tail gate. -/
def orderedTiny (A : Set ℕ) (n X : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (antidiagonal n).filter (fun z ↦ z.1 ∈ A ∧ z.2 ∈ A ∧ min z.1 z.2 < X)

/-- Ordered pairs with the *first* summand in `[X,Y)`. -/
def leftMedium (A : Set ℕ) (n X Y : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (antidiagonal n).filter (fun z ↦ z.1 ∈ A ∧ z.2 ∈ A ∧ X ≤ z.1 ∧ z.1 < Y)

/-- Upper estimate that remains valid even if `2*Y > n`, i.e. middle-left
and middle-right may overlap. -/
theorem sumRep_le_of_cover {A B : Set ℕ} {n X Y : ℕ}
    (h : ∀ x ∈ A, Y ≤ x → x ≤ n → x ∈ B) :
    sumRep A n ≤ sumRep B n + (orderedTiny A n X).card + 2 * (leftMedium A n X Y).card := by
  classical
  rw [sumRep_def, sumRep_def]
  let rb := (antidiagonal n).filter (fun z ↦ z.1 ∈ B ∧ z.2 ∈ B)
  let t := orderedTiny A n X
  let m := leftMedium A n X Y
  have hsub : ((antidiagonal n).filter (fun z ↦ z.1 ∈ A ∧ z.2 ∈ A)) ⊆
      ((rb ∪ t) ∪ m) ∪ m.image Prod.swap := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hab, ha, hb⟩ := mem_filter.mp hp
    have he : a + b = n := mem_antidiagonal.mp hab
    by_cases ht : min a b < X
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hab,ha,hb,ht⟩)))
    have hXa : X ≤ a := by omega
    have hXb : X ≤ b := by omega
    by_cases hYa : a < Y
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hab,ha,hb,hXa,hYa⟩))
    by_cases hYb : b < Y
    · apply mem_union_right _
      exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_antidiagonal.mpr (by dsimp; omega),hb,ha,hXb,hYb⟩,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hab, h a ha (by omega) (by omega), h b hb (by omega) (by omega)⟩)))
  have h₁ := card_le_card hsub
  have h₂ := card_union_le ((rb ∪ t) ∪ m) (m.image Prod.swap)
  have h₃ := card_union_le (rb ∪ t) m
  have h₄ := card_union_le rb t
  have h₅ := card_image_le (f := Prod.swap) (s := m)
  change _ ≤ rb.card + t.card + 2 * m.card
  omega

/-- Full deterministic partition, in both directions (in particular no loss at
the near restriction). `hY` holds for a whole-tile gate if all its exclusion can
only hit values `< Y`. -/
theorem sumRep_near_far (V : Finset Window.Raw) (ω : G.Ω) {n M X Y : ℕ}
    (hn : n ≤ M) (hV : V ⊆ G.layout.frames M)
    (hY : ∀ x, 0 < x → Y ≤ x → x ≤ n → G.ctx x ∈ V) :
    let s := ∑ v ∈ V, ∑ w ∈ V, G.edge n v w (ω v) (ω w)
    s ≤ sumRep (G.A ω) n ∧ sumRep (G.A ω) n ≤
      s + (orderedTiny (G.A ω) n X).card + 2 * (leftMedium (G.A ω) n X Y).card := by
  classical
  dsimp only
  rw [← G.sumRep_restrictTo V ω hn hV]
  constructor
  · rw [sumRep_def, sumRep_def]
    apply card_le_card
    intro z hz
    obtain ⟨had, ha, hb⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨had, ((G.mem_restrictTo V ω _).mp ha).1, ((G.mem_restrictTo V ω _).mp hb).1⟩
  · apply sumRep_le_of_cover
    intro x hx hYx hxn
    exact (G.mem_restrictTo V ω x).mpr ⟨hx,hY x ((G.mem_A ω x).mp hx).1 hYx hxn⟩

end Erdos66.World
