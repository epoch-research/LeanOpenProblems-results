import Submission.BlockShadow

/-! Uniform private tree extensions of a labeled shadow. Nodes with `none` keep
their old label; every `some` child uses a globally fresh ordinary base. -/
namespace E713.Block
open Finset SimpleGraph Function Capture

abbrev Bud (A : Type*) := A × Option (Fin 8)
def budSide {A : Type*} (s : A → Bool) : Bud A → Bool
  | (a,none) => s a | (a,some _) => !(s a)
def budLink {A : Type*} [BEq A] (r : A → A → Bool) : Bud A → Bud A → Bool
  | (a,none),(b,none) => r a b
  | (a,some _),(b,none) | (a,none),(b,some _) => a == b
  | _, _ => false
abbrev Tree (A : Type*) := Bud (Bud (Bud A))
abbrev treeSide {A : Type*} (s : A → Bool) := budSide (budSide (budSide s))
abbrev treeLink {A : Type*} [BEq A] (r : A → A → Bool) := budLink (budLink (budLink r))

open scoped Classical in
lemma grow {V A : Type*} [Fintype V] [Fintype A] [Nonempty A] [BEq A] [LawfulBEq A]
    {J : Net V} {col : V → Bool} {side : A → Bool} {rel : A → A → Bool} (m : Model J col side rel)
    (shore : ∀ ⦃x y⦄, (x,y) ∈ J → col x = true ∧ col y = false) {L : ℕ}
    (big : ∀ ⦃x y⦄, (x,y) ∈ J → L < (out J x).card ∧ L < (inn J y).card)
    (room : Fintype.card A + Fintype.card (A × Fin 8) ≤ L) :
    Nonempty (Model J col (budSide side) (budLink rel)) := by
  classical
  let : Nonempty V := ⟨m.lab (Classical.arbitrary A)⟩
  let used := univ.image m.lab
  let pool (a : A) := if col (m.lab a) then out J (m.lab a) else inn J (m.lab a)
  have large (a : A) : L < (pool a).card := by
    obtain ⟨y,h|h⟩ := m.live a
    · simpa [pool,(shore h).1] using (big h).1
    · simpa [pool,(shore h).2] using (big h).2
  have budget : used.card + Fintype.card (A × Fin 8) ≤ L :=
    (Nat.add_le_add_right (card_image_le.trans (le_of_eq card_univ)) _).trans room
  obtain ⟨f,fi,hf⟩ := freshLabels (I := A × Fin 8) used (fun aj => pool aj.1) (fun aj => budget.trans_lt (large aj.1))
  have ne (a : A) (j : Fin 8) (u : A) : f (a,j) ≠ m.lab u := fun h =>
    (hf (a,j)).2 (h ▸ mem_image_of_mem _ (mem_univ u))
  have child (a : A) (j : Fin 8) : Edge J (m.lab a) (f (a,j)) ∧ col (f (a,j)) = !(side a) := by
    have h := (hf (a,j)).1
    cases e : col (m.lab a) with
    | false =>
      have h' : (f (a,j),m.lab a) ∈ J := by simpa [pool,e] using h
      exact ⟨Or.inr h',by rw [←m.shore,e,(shore h').1]; rfl⟩
    | true =>
      have h' : (m.lab a,f (a,j)) ∈ J := by simpa [pool,e] using h
      exact ⟨Or.inl h',by rw [←m.shore,e,(shore h').2]; rfl⟩
  let g : Bud A → V | (a,none) => m.lab a | (a,some j) => f (a,j)
  have gi : Injective g := by
    rintro ⟨a,_|i⟩ ⟨c,_|j⟩ e
    · exact Prod.ext (m.lab.injective e) rfl
    · exact (ne c j a e.symm).elim
    · exact (ne a i c e).elim
    · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (fi (a₁ := (a,i)) (a₂ := (c,j)) e); rfl
  refine ⟨⟨⟨g,gi⟩,?_,?_,?_⟩⟩
  · rintro ⟨a,_|j⟩; exact m.shore a; exact (child a j).2
  · rintro ⟨a,_|j⟩; exact m.live a; exact ⟨_,edge_symm (child a j).1⟩
  · rintro ⟨a,_|i⟩ ⟨c,_|j⟩ h
    · exact m.link _ _ h
    · have e : a = c := beq_iff_eq.mp h; subst c; exact (child a j).1
    · have e : a = c := beq_iff_eq.mp h; subst c; exact edge_symm (child a i).1
    · cases h

/-- One fixed degree requirement suffices for three generations of private children. -/
abbrev treeBudget := 100000
lemma growShadow {V : Type*} [Fintype V] {J : Net V} {col : V → Bool}
    (m : Model J col coreSide coreLink) (shore : ∀ ⦃x y⦄, (x,y) ∈ J → col x = true ∧ col y = false)
    (big : ∀ ⦃x y⦄, (x,y) ∈ J → treeBudget < (out J x).card ∧ treeBudget < (inn J y).card) :
    Nonempty (Model J col (treeSide coreSide) (treeLink coreLink)) := by
  let : Nonempty Core := ⟨Core.line 0⟩
  have c : Fintype.card Core = 63 := by rw [←Fintype.card_congr Core.proxyTypeEquiv]; simp [Ln,Pt]
  obtain ⟨m₁⟩ := grow m shore big (by simp [c,treeBudget])
  obtain ⟨m₂⟩ := grow m₁ shore big (by simp [Bud,c,treeBudget])
  exact grow m₂ shore big (by simp [Bud,c,treeBudget])

end E713.Block
