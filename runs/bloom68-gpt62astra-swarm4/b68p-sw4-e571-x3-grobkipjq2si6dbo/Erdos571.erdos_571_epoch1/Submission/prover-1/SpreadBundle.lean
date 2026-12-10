import Submission.Templates
/-! Build a projected model and its bundle from a collision-free list of colored paths. -/
namespace Erdos571.Spread
open Heavy Template Finset Function
open scoped Classical
variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
abbrev Pos (h : ℕ) := Fin (h+4)
abbrev front (h : ℕ) : Pos h := ⟨1,by omega⟩
abbrev back (h : ℕ) : Pos h := ⟨h+2,by omega⟩
abbrev mid {h : ℕ} (i : Fin h) : Pos h := ⟨i.val+2,by omega⟩
abbrev last (h : ℕ) : Pos h := Fin.last (h+3)

theorem make_bundle {h D : ℕ} (x y : W) (c : W → Pos h) (hx : c x = 0) (hy : c y = last h)
    (T : Finset (Seq W (h+3))) (hxy : ∀ p ∈ T, p 0 = x ∧ p (last h) = y)
    (hc : ∀ p ∈ T, ∀ i, c (p i) = i) (hf : ∀ p ∈ T, Follows G p)
    (hmid : ∀ p ∈ T, ∀ q ∈ T, ∀ i : Fin h, p (mid i) = q (mid i) → p = q)
    (he : ∀ p ∈ T, ∀ q ∈ T, p (front h) = q (front h) → p (back h) = q (back h) → p = q)
    (hD : ∀ v, G.degree v ≤ D) :
    ∃ (A I : Type) (_ : Fintype A) (_ : Fintype I) (P : Model A I),
       Fintype.card A ≤ 2*D ∧ Fintype.card I = T.card ∧ Nonempty (P.Bundle G h) := by
  classical
  let X := T.image fun p ↦ p (front h)
  let Y := T.image fun p ↦ p (back h)
  let A := X ⊕ Y
  let I := T
  let left (e : I) : A := .inl ⟨e.val (front h),mem_image_of_mem _ e.property⟩
  let right (e : I) : A := .inr ⟨e.val (back h),mem_image_of_mem _ e.property⟩
  let P : Model A I := {
    left := left, right := right, side := Sum.elim (fun _ ↦ false) (fun _ ↦ true),
    side_left := fun _ ↦ rfl, side_right := fun _ ↦ rfl,
    simple := by
      intro e e' eq; apply Subtype.ext (he e.val e.property e'.val e'.property ?_ ?_)
      · have heq : left e = left e' := congrArg Prod.fst eq
        exact congrArg Subtype.val (Sum.inl.inj heq)
      · have heq : right e = right e' := congrArg Prod.snd eq
        exact congrArg Subtype.val (Sum.inr.inj heq) }
  have hX (a : X) : c a.val = front h ∧ G.Adj x a.val := by
    obtain ⟨p,hp,ha⟩ := mem_image.mp a.property
    rw [← ha, ← (hxy _ hp).1]; exact ⟨hc p hp _,hf p hp 0⟩
  have hY (a : Y) : c a.val = back h ∧ G.Adj y a.val := by
    obtain ⟨p,hp,ha⟩ := mem_image.mp a.property
    rw [← ha, ← (hxy _ hp).2]; exact ⟨hc p hp _, (hf p hp (Fin.last (h+2))).symm⟩
  refine ⟨A, I, inferInstance, inferInstance, P, ?_, Fintype.card_coe _, ?_⟩
  · have hxd : X ⊆ G.neighborFinset x := fun a ha ↦ (G.mem_neighborFinset _ _).mpr (hX ⟨_,ha⟩).2
    have hyd : Y ⊆ G.neighborFinset y := fun a ha ↦ (G.mem_neighborFinset _ _).mpr (hY ⟨_,ha⟩).2
    have h1 := (card_le_card hxd).trans ((G.card_neighborFinset_eq_degree _).le.trans (hD _))
    have h2 := (card_le_card hyd).trans ((G.card_neighborFinset_eq_degree _).le.trans (hD _))
    simp [A,Fintype.card_coe]; omega
  let f : ChildV A I h → W
    | .inl false => x
    | .inl true => y
    | .inr (.inl (.inl a)) => a.val
    | .inr (.inl (.inr a)) => a.val
    | .inr (.inr (p,i)) => p.val (mid i)
  let pos : ChildV A I h → Pos h
    | .inl false => 0
    | .inl true => last h
    | .inr (.inl (.inl _)) => front h
    | .inr (.inl (.inr _)) => back h
    | .inr (.inr (_,i)) => mid i
  have col (a) : c (f a) = pos a := by
    rcases a with (b|((a|b)|⟨p,i⟩))
    · cases b <;> first | exact hx | exact hy
    · exact (hX a).1
    · exact (hY b).1
    · exact hc p.val p.property _
  have hinj : Injective f := by
    intro a b hab
    have hav := congrArg Fin.val ((col a).symm.trans ((congrArg c hab).trans (col b)))
    have hmod : 1 % (h+4) = 1 := Nat.mod_eq_of_lt (by omega)
    rcases a with ((_|_)|((a|a)|⟨p,i⟩)) <;> rcases b with ((_|_)|((b|b)|⟨q,j⟩)) <;>
      dsimp [pos,front,back,mid,last] at hav <;> first | rfl | omega | skip
    · exact congrArg (fun a : X ↦ Sum.inr (Sum.inl (Sum.inl a))) (Subtype.ext hab)
    · exact congrArg (fun a : Y ↦ Sum.inr (Sum.inl (Sum.inr a))) (Subtype.ext hab)
    · have eij : i = j := Fin.ext (by omega)
      subst j; have epq : p = q := Subtype.ext (hmid p.val p.property q.val q.property i hab)
      subst q; rfl
  refine ⟨⟨⟨f,hinj⟩, ?_, ?_⟩⟩
  · rintro (a|a); exacts [(hX a).2,(hY a).2]
  · intro e
    have eq (i : Fin (h+2)) : f (P.point h e i) = e.val ⟨i.val+1,by omega⟩ := by
      have hmod : 1 % (h+4) = 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [Model.point]; split_ifs with h₀ h₁ <;>
        change e.val _ = e.val _ <;> apply congrArg e.val <;> apply Fin.ext <;> dsimp [front,back,mid] <;> omega
    intro j
    change G.Adj (f _) (f _); rw [eq,eq]; exact hf e.val e.property ⟨j.val+1,by omega⟩
end Erdos571.Spread
