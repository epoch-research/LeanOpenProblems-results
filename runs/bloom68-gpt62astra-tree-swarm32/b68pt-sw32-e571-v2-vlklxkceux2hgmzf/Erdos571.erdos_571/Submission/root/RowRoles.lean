import Submission.CleanRows

/-! All positions of a clean family can be colored consistently, without thinning. -/
namespace Erdos571.Seq.CleanRows
open Finset
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {v w : V}

/-- Coincident vertices in two paths occupy the same position. -/
theorem index_eq (C : CleanRows G k v w) {p q : Word V (k+2)} (hp : p ∈ C.rows)
    (hq : q ∈ C.rows) {i j : Fin ((k+2)+1)} (he : p i = q j) : i = j := by
  classical
  let i1 : Fin ((k+2)+1) := ⟨1, by omega⟩
  let iR : Fin ((k+2)+1) := ⟨k+1, by omega⟩
  have h0 : p 0 = q 0 := (C.anchors p hp).1.trans (C.anchors q hq).1.symm
  have hN : p (Fin.last (k+2)) = q (Fin.last (k+2)) := (C.anchors p hp).2.trans (C.anchors q hq).2.symm
  rcases eq_or_ne i 0 with rfl | hi0
  · exact (C.valid q hq).2 (h0.symm.trans he)
  rcases eq_or_ne j 0 with rfl | hj0
  · exact (C.valid p hp).2 (he.trans h0.symm)
  rcases eq_or_ne i (Fin.last (k+2)) with rfl | hiN
  · exact (C.valid q hq).2 (hN.symm.trans he)
  rcases eq_or_ne j (Fin.last (k+2)) with rfl | hjN
  · exact (C.valid p hp).2 (he.trans hN.symm)
  have hmid (s : Word V (k+2)) (a : Fin ((k+2)+1)) (a0 : a ≠ 0) (aN : a ≠ Fin.last (k+2))
      (a1 : a ≠ i1) (aR : a ≠ iR) : s a ∈ coreInt s := by
    apply mem_coreInt.mpr
    refine ⟨a,?_,?_,rfl⟩
    · have hn0 : a.val ≠ 0 := fun h ↦ a0 (Fin.ext h)
      have hn1 : a.val ≠ 1 := fun h ↦ a1 (Fin.ext h)
      omega
    · have hnN : a.val ≠ k+2 := fun h ↦ aN (Fin.ext h)
      have hnR : a.val ≠ k+1 := fun h ↦ aR (Fin.ext h)
      have := a.isLt; omega
  rcases eq_or_ne i i1 with rfl | hi1
  · rcases eq_or_ne j i1 with rfl | hj1
    · rfl
    rcases eq_or_ne j iR with rfl | hjR
    · exact ((C.ends_sep p hp q hq) he).elim
    exact ((C.int_left q hq p hp) (show p _ ∈ coreInt q from he.symm ▸ hmid q j hj0 hjN hj1 hjR)).elim
  rcases eq_or_ne i iR with rfl | hiR
  · rcases eq_or_ne j iR with rfl | hjR
    · rfl
    rcases eq_or_ne j i1 with rfl | hj1
    · exact ((C.ends_sep q hq p hp) he.symm).elim
    exact ((C.int_right q hq p hp) (show p _ ∈ coreInt q from he.symm ▸ hmid q j hj0 hjN hj1 hjR)).elim
  have hmi := hmid p i hi0 hiN hi1 hiR
  rcases eq_or_ne j i1 with rfl | hj1
  · exact ((C.int_left p hp q hq) (show q _ ∈ coreInt p from he ▸ hmi)).elim
  rcases eq_or_ne j iR with rfl | hjR
  · exact ((C.int_right p hp q hq) (show q _ ∈ coreInt p from he ▸ hmi)).elim
  rcases eq_or_ne p q with rfl | hpq
  · exact (C.valid p hp).2 he
  have hmj := hmid q j hj0 hjN hj1 hjR
  exact (Finset.disjoint_left.mp (C.int_sep hp hq hpq) hmi (he ▸ hmj)).elim

/-- A common coloring for all the full rows; every position has its own color. -/
theorem exists_fullRoles (C : CleanRows G k v w) : ∃ χ : V → Fin ((k+2)+1),
    ∀ p ∈ C.rows, ∀ i, χ (p i) = i := by
  classical
  let W (x : V) (i : Fin ((k+2)+1)) := ∃ p ∈ C.rows, p i = x
  let χ := fun x ↦ if h : ∃ i, W x i then h.choose else 0
  refine ⟨χ,?_⟩
  intro p hp i
  have h : ∃ j, W (p i) j := ⟨i,p,hp,rfl⟩
  rw [show χ (p i) = h.choose by dsimp [χ]; rw [dif_pos h]]
  obtain ⟨q,hq,he⟩ := h.choose_spec
  exact C.index_eq hq hp he

/-- The `k-1` genuinely internal positions determine the row. -/
theorem privateInterior (C : CleanRows G k v w) {p q : Word V (k+2)}
    (hp : p ∈ C.rows) (hq : q ∈ C.rows) (i j : Fin (k-1))
    (he : p ⟨i.val+2,by have := i.isLt; omega⟩ = q ⟨j.val+2,by have := j.isLt; omega⟩) : p = q := by
  by_contra hpq
  have hdis := Finset.disjoint_left.mp (C.int_sep hp hq hpq)
  apply hdis (a := p ⟨i.val+2,by have := i.isLt; omega⟩)
  · apply mem_coreInt.mpr
    refine ⟨⟨i.val+2,by have := i.isLt; omega⟩,?_,?_,rfl⟩
    · change 2 ≤ i.val+2; omega
    · change i.val+2 ≤ k; have := i.isLt; omega
  · rw [he]
    apply mem_coreInt.mpr
    refine ⟨⟨j.val+2,by have := j.isLt; omega⟩,?_,?_,rfl⟩
    · change 2 ≤ j.val+2; omega
    · change j.val+2 ≤ k; have := j.isLt; omega

end Erdos571.Seq.CleanRows
