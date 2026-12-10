import Submission.BlocksBasic

/-! Restricting orientations and putting one oriented set before a disjoint one. -/

namespace EG.ScoreBlocks

open Finset

@[simp] theorem mem_outN_iff {A : Arcs} {x y : ℕ} : y ∈ outN A x ↔ (x,y) ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp h
    obtain ⟨ha, he⟩ := mem_filter.mp huv
    change u = x at he
    simpa only [← he] using ha
  · intro h
    exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨h,rfl⟩, rfl⟩

theorem independent_orient {E : Edges} {T : Finset ℕ}
    (h : ∀ x ∈ T, ∀ y ∈ T, s(x,y) ∉ E) : Orients ∅ E T := by
  constructor
  · simp
  · intro x hx y hy he
    exact (h x hx y hy he).elim

theorem restrict_orient {E : Edges} {T U : Finset ℕ} {A : Arcs} (ori : Orients A E T)
    (sub : U ⊆ T) : ∃ B, Orients B E U ∧ ∀ x, (outN B x).card ≤ (outN A x).card := by
  let B := A.filter fun e => e.1 ∈ U ∧ e.2 ∈ U
  have hm (x y : ℕ) : (x,y) ∈ B ↔ (x,y) ∈ A ∧ x ∈ U ∧ y ∈ U := mem_filter
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    obtain ⟨ha, hx, hy⟩ := (hm x y).mp h
    obtain ⟨_, _, he, hr⟩ := ori.1 x y ha
    exact ⟨hx, hy, he, fun hr' => hr ((hm y x).mp hr').1⟩
  · intro x hx y hy hxy
    rcases ori.2 x (sub hx) y (sub hy) hxy with ha | ha
    · exact Or.inl ((hm x y).mpr ⟨ha,hx,hy⟩)
    · exact Or.inr ((hm y x).mpr ⟨ha,hy,hx⟩)
  · intro x
    refine card_le_card fun y hy => ?_
    exact mem_outN_iff.mpr ((hm x y).mp (mem_outN_iff.mp hy)).1

/-- Direct all cross edges from `S` into `T`. Old tails in `T` incur no charge. -/
theorem join_orient {E : Edges} {S T : Finset ℕ} {A₁ A₂ : Arcs}
    (o₁ : Orients A₁ E S) (o₂ : Orients A₂ E T) (hdj : Disjoint S T) :
    ∃ A, Orients A E (S ∪ T) ∧
      (∀ x ∈ S, (outN A x).card ≤ (outN A₁ x).card + (nbr E T x).card) ∧
      (∀ x ∈ T, (outN A x).card ≤ (outN A₂ x).card) := by
  let M := (A₁ ∪ A₂) ∪ (S ×ˢ T).filter fun e => ends e ∈ E
  have hm (x y : ℕ) : (x,y) ∈ M ↔ (x,y) ∈ A₁ ∨ (x,y) ∈ A₂ ∨ x ∈ S ∧ y ∈ T ∧ s(x,y) ∈ E := by
    change (x,y) ∈ ((A₁ ∪ A₂) ∪ _) ↔ _
    rw [mem_union, mem_union, Finset.mem_filter, mem_product]
    change (((x,y) ∈ A₁ ∨ (x,y) ∈ A₂) ∨ (x ∈ S ∧ y ∈ T) ∧ s(x,y) ∈ E) ↔ _
    simp only [or_assoc, and_assoc]
  have sep (x : ℕ) : x ∈ S → x ∈ T → False := fun hx => Finset.disjoint_left.mp hdj hx
  refine ⟨M, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y h
    rw [hm] at h
    simp only [mem_union, hm]
    have := o₁.1 x y
    have := o₁.1 y x
    have := o₂.1 x y
    have := o₂.1 y x
    have := sep x
    have := sep y
    grind only
  · intro x hx y hy he
    simp only [mem_union] at hx hy
    simp only [hm]
    have h₁ := fun (hx : x ∈ S) (hy : y ∈ S) => o₁.2 x hx y hy he
    have h₂ := fun (hx : x ∈ T) (hy : y ∈ T) => o₂.2 x hx y hy he
    have he' : s(y,x) ∈ E := Sym2.eq_swap ▸ he
    grind only
  · intro x hx
    apply (card_le_card (show outN M x ⊆ outN A₁ x ∪ nbr E T x from ?_)).trans (card_union_le ..)
    intro y hy
    rw [mem_outN_iff, hm] at hy
    simp only [mem_union, mem_outN_iff, mem_nbr]
    have := o₂.1 x y
    have := sep x
    grind only
  · intro x hx
    apply card_le_card
    intro y hy
    rw [mem_outN_iff, hm] at hy
    rw [mem_outN_iff]
    have := o₁.1 x y
    have := sep x
    grind only

end EG.ScoreBlocks
