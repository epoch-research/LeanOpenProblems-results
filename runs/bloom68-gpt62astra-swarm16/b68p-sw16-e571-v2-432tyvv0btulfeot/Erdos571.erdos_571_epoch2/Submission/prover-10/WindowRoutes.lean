import Submission.ApexWindow

/-! # Routes and edges from a compatible two-anchor window -/

open Fintype Finset Function SimpleGraph

namespace Erdos571.Window

universe u
variable {V : Type u} {G : SimpleGraph V} {k : ℕ} {a b : V}

section Sides

variable (S : Finset (Path G ((k+1)+2) a b))

open Classical in
noncomputable def leftSide := S.image left

open Classical in
noncomputable def rightSide := S.image right

/-- A pair of ports is present when it is realized by a selected path. -/
def pairRel (x : leftSide S) (y : rightSide S) : Prop :=
  ∃ p ∈ S, left p = x.val ∧ right p = y.val

abbrev PairEdge := {e : ↥(leftSide S) × ↥(rightSide S) // pairRel S e.1 e.2}

noncomputable def representative (e : PairEdge S) : Path G ((k+1)+2) a b :=
  Classical.choose e.property

theorem representative_spec (e : PairEdge S) : representative S e ∈ S ∧
    left (representative S e) = e.val.1.val ∧ right (representative S e) = e.val.2.val :=
  Classical.choose_spec e.property

theorem representative_injective : Injective (representative S) := by
  intro e e' h
  have h1 := (representative_spec S e).2
  have h2 := (representative_spec S e').2
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · rw [← h1.1, ← h2.1, h]
  · rw [← h1.2, ← h2.2, h]

open Classical in
/-- The selected pairs are counted exactly once. -/
theorem card_pairEdge [Fintype V] (hS : Compatible S) :
    Fintype.card (PairEdge S) = S.card := by
  let pathOfEdge (e : PairEdge S) : S := ⟨representative S e, (representative_spec S e).1⟩
  apply (Fintype.card_congr (Equiv.ofBijective pathOfEdge ?_)).trans (Fintype.card_coe S)
  constructor
  · intro e e' h
    exact representative_injective S (congrArg Subtype.val h)
  · intro p
    let x : leftSide S := ⟨left p.val, mem_image_of_mem _ p.property⟩
    let y : rightSide S := ⟨right p.val, mem_image_of_mem _ p.property⟩
    let e : PairEdge S := ⟨(x,y), p.val, p.property, rfl, rfl⟩
    refine ⟨e, Subtype.ext (hS.portPair (representative_spec S e).1 p.property ?_)⟩
    exact Prod.ext (representative_spec S e).2.1 (representative_spec S e).2.2

theorem left_adj (x : leftSide S) : G.Adj a x.val := by
  classical
  obtain ⟨p, hp, he⟩ := mem_image.mp (show x.val ∈ S.image left from x.property)
  have h : G.Adj (atStep p 0 (by omega)) (left p) := p.property.2.2 (0 : Fin ((k+1)+2))
  simpa [he] using h

theorem right_adj (x : rightSide S) : G.Adj b x.val := by
  classical
  obtain ⟨p, hp, he⟩ := mem_image.mp (show x.val ∈ S.image right from x.property)
  have h := p.property.2.2 (Fin.last ((k+1)+1))
  have hh : G.Adj (right p) (atStep p ((k+1)+2) le_rfl) := by
    change G.Adj (p.val ⟨1+(k+1),_⟩) (p.val (Fin.last _))
    have ht : (⟨1+(k+1), by omega⟩ : Fin ((k+1)+2+1)) = (Fin.last ((k+1)+1)).castSucc := by
      ext; simp; omega
    rw [ht]; exact h
  simpa [he] using hh.symm

open Classical in
theorem card_leftSide_le [Fintype V] [Fintype (G.neighborSet a)] :
    (leftSide S).card ≤ G.degree a := by
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card fun v hv => (G.mem_neighborFinset _ _).mpr (left_adj S ⟨v,hv⟩)

open Classical in
theorem card_rightSide_le [Fintype V] [Fintype (G.neighborSet b)] :
    (rightSide S).card ≤ G.degree b := by
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card fun v hv => (G.mem_neighborFinset _ _).mpr (right_adj S ⟨v,hv⟩)

/-- Labels of both port classes plus the two named anchors. -/
abbrev Terminal := (↥(leftSide S) ⊕ ↥(rightSide S)) ⊕ Bool

def terminal : Terminal S → V
  | .inl (.inl x) => x.val
  | .inl (.inr y) => y.val
  | .inr true => a
  | .inr false => b

private def pos : Terminal S → ℕ
  | .inl (.inl _) => 1
  | .inl (.inr _) => 1+(k+1)
  | .inr true => 0
  | .inr false => (k+1)+2

private theorem pos_le (x : Terminal S) : pos S x ≤ (k+1)+2 := by
  rcases x with (x|x)
  · cases x <;> dsimp [pos] <;> omega
  · cases x <;> dsimp [pos] <;> omega

private theorem terminal_occurs (hn : S.Nonempty) (x : Terminal S) :
    ∃ p ∈ S, terminal S x = atStep p (pos S x) (pos_le S x) := by
  classical
  rcases x with (⟨x,hx⟩ | ⟨x,hx⟩) | t
  · obtain ⟨p,hp,he⟩ := mem_image.mp (show x ∈ S.image left from hx)
    exact ⟨p,hp,he.symm⟩
  · obtain ⟨p,hp,he⟩ := mem_image.mp (show x ∈ S.image right from hx)
    exact ⟨p,hp,he.symm⟩
  · obtain ⟨p,hp⟩ := hn
    exact ⟨p,hp,by cases t <;> simp [terminal,pos]⟩

private theorem role_eq (hc : Compatible S) {p q : Path G ((k+1)+2) a b}
    (hp : p ∈ S) (hq : q ∈ S) {i j : ℕ} {hi : i ≤ (k+1)+2} {hj : j ≤ (k+1)+2}
    (he : atStep p i hi = atStep q j hj) : i = j :=
  congrArg Fin.val (hc.role p hp q hq ⟨i,by omega⟩ ⟨j,by omega⟩ he)

theorem terminal_inj (hn : S.Nonempty) (hc : Compatible S) : Injective (terminal S) := by
  intro x y hxy
  obtain ⟨p,hp,hpx⟩ := terminal_occurs S hn x
  obtain ⟨q,hq,hqy⟩ := terminal_occurs S hn y
  have hpos := role_eq S hc hp hq (hpx.symm.trans (hxy.trans hqy))
  clear hpx hqy
  rcases x with (x|x)|( _|_ ) <;> rcases y with (y|y)|(_|_) <;>
    simp [pos,terminal] at hpos hxy ⊢ <;> omega

/-- The anchors are adjacent to their own port classes. -/
theorem terminal_adj (x : ↥(leftSide S) ⊕ ↥(rightSide S)) :
    G.Adj (terminal S (.inr x.isLeft)) (terminal S (.inl x)) := by
  cases x with
  | inl x => exact left_adj S x
  | inr y => exact right_adj S y

/-- The selected inner path, now indexed by its ordered pair. -/
noncomputable def route (e : PairEdge S) : Path G (k+1) e.val.1.val e.val.2.val :=
  let p := representative S e
  segment p 1 (k+1) (by omega) (representative_spec S e).2.1 (representative_spec S e).2.2

private theorem route_middle (e : PairEdge S) (i : Fin k) :
    (route S e).val i.castSucc.succ = atStep (representative S e) (i.val+2) (by omega) := by
  apply congrArg (representative S e).val
  ext; simp; omega

theorem no_middle_terminal (hn : S.Nonempty) (hc : Compatible S)
    (e : PairEdge S) (i : Fin k) (x : Terminal S) :
    (route S e).val i.castSucc.succ ≠ terminal S x := by
  intro h
  obtain ⟨p,hp,he⟩ := terminal_occurs S hn x
  rw [route_middle] at h
  have := role_eq S hc (representative_spec S e).1 hp (h.trans he)
  rcases x with (_|_)|(_|_) <;> dsimp [pos] at this <;> omega

theorem middle_inj (hc : Compatible S) : Injective
    (fun z : PairEdge S × Fin k => (route S z.1).val z.2.castSucc.succ) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  dsimp only at h
  simp only [route_middle] at h
  have hi := role_eq S hc (representative_spec S e).1 (representative_spec S f).1 h
  have hij : i=j := Fin.ext (by omega)
  subst j
  refine Prod.ext (representative_injective S ?_) rfl
  exact hc.middle _ (by omega) (by omega) (representative_spec S e).1 (representative_spec S f).1 h

end Sides
end Erdos571.Window
