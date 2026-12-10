import Submission.QuarticAnchor
import Submission.QuarticRow
import Submission.MarkGeneric

/-! # Dense two-frame records cannot live on irreducible plane quartics

We keep the original mark IDs and both anchor witnessing marks on every finite row.
At a joint mark ultrafilter the anchors are row constants; their neighbors give the
raw field witnesses for the two-record secant obstruction.
-/

namespace Erdos104.QuarticRows
open Polynomial Finset Filter GenericSecant SecantProduct QuarticAnchor MarkGeneric

noncomputable section
universe u
variable {I : Type u} [Fintype I] {n κ : ℕ}

/-- One actual cross for every surviving mark. The arms lie in the original
mark set (and need not themselves survive). Identical unary records preserve
*both* chart snapshots, which is essential for the stationary neighbor argument. -/
structure Sample (R : Row I n κ) where
  anchor : I
  marks : Finset I
  arm : Bool → marks → I
  armEq : ∀ e : marks,
    recPair R.pt 1 (arm true e) = recPair R.pt 1 e ∧
    recPair R.pt 2 (arm true e) = recPair R.pt 2 anchor ∧
    recPair R.pt 1 (arm false e) = recPair R.pt 1 anchor ∧
    recPair R.pt 2 (arm false e) = recPair R.pt 2 e

omit [Fintype I] in
private lemma each {P : Bool → Fin 3 → I → ℂ × ℂ} {r : Fin 3} {i j : I}
    (e : recPair P r i = recPair P r j) (t : Bool) : P t r i = P t r j := by
  cases t
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

private def leg (s : Bool) : Fin 3 := if s then 1 else 2
private def opp (s : Bool) : Fin 3 := if s then 2 else 1

private theorem own {R : Row I n κ} (A : Sample R) (s t : Bool) (e : A.marks) :
    R.pt t (leg s) (A.arm s e) = R.pt t (leg s) e := by
  cases s
  · exact each (A.armEq e).2.2.2 t
  · exact each (A.armEq e).1 t

private theorem other {R : Row I n κ} (A : Sample R) (s t : Bool) (e : A.marks) :
    R.pt t (opp s) (A.arm s e) = R.pt t (opp s) A.anchor := by
  cases s
  · exact each (A.armEq e).2.2.1 t
  · exact each (A.armEq e).2.1 t

private theorem arm_col {R : Row I n κ} (A : Sample R) (s t : Bool) (e : A.marks) :
    let a := R.pt false 0 (A.arm s e)
    let b := R.pt t (leg s) e
    let c := R.pt t (opp s) A.anchor
    Col c.1 c.2 b.1 b.2 a.1 a.2 := by
  dsimp only
  have hfix : R.pt false 0 (A.arm s e) = R.pt t 0 (A.arm s e) := by
    cases t <;> first | rfl | exact R.fixed _
  rw [←own A s t e, ←other A s t e, hfix]
  cases s
  · exact R.joined _ _
  · unfold Col
    simp [opp,leg]
    have h := R.joined t (A.arm true e)
    dsimp only at h
    linear_combination -h

private theorem arm_ne {R : Row I n κ} (A : Sample R) (s : Bool) (e : A.marks) :
    (R.pt false (leg s) e).1 ≠ (R.pt false (opp s) A.anchor).1 ∧
    (R.pt false 0 (A.arm s e)).1 ≠ (R.pt true (opp s) A.anchor).1 := by
  rw [←own A s false e,←other A s false e,←other A s true e, R.fixed (A.arm s e)]
  exact ⟨(R.proper _ _).ne (by cases s <;> decide : leg s ≠ opp s),
    (R.proper _ _).ne (by cases s <;> decide : 0 ≠ opp s)⟩

private lemma corner_ne {J K : Type*} (V : Ultrafilter J) (a b : J→K) (hne : ∀j, a j≠b j) :
    (Germ.ofFun a : MarkGerm V K) ≠ Germ.ofFun b := by
  intro h
  exact (Germ.coe_eq.mp h).exists.elim (fun j e ↦ hne j e)

def liftPt {J : Type*} (V : Ultrafilter J) (a : J → ℂ × ℂ) : MarkGerm V ℂ × MarkGerm V ℂ :=
  (Germ.ofFun fun j ↦ (a j).1,Germ.ofFun fun j ↦ (a j).2)

private lemma lift_col {J : Type*} (V : Ultrafilter J) (a b c : J → ℂ × ℂ)
    (h : ∀e,Col (a e).1 (a e).2 (b e).1 (b e).2 (c e).1 (c e).2) :
    Col (liftPt V a).1 (liftPt V a).2 (liftPt V b).1 (liftPt V b).2 (liftPt V c).1 (liftPt V c).2 := by
  apply Germ.coe_eq.mpr (Eventually.of_forall h)

/-- Transfer of a uniformly bounded-degree family of polynomial equations to the joint mark germ. -/
def PolyLaw {J : ℕ→Type u} (V : Ultrafilter (Sigma J)) (P : ℕ→ℂ[X][X]) : Prop :=
  let K := BaseGerm V Sigma.fst ℂ
  let _ : Algebra K (MarkGerm V ℂ) := (pull V Sigma.fst).toAlgebra
  ∃ p : K[X][X], Irreducible p ∧ 2≤p.natDegree ∧ Bounded p 4 ∧ slopePoly p 4 ≠ 0 ∧
    ∀ a : Sigma J → ℂ × ℂ, (∀e, On (P e.1) (a e).1 (a e).2) → On p (liftPt V a).1 (liftPt V a).2

private theorem independent {J : ℕ→Type u} [∀i,Fintype (J i)] {w : ℕ→ℕ} (R : ∀n,Row (J n) (w n) κ)
    (A : ∀n,Sample (R n)) (hw : Tendsto w atTop atTop) {D : ℕ}
    (hd : ∀n,w n ^ 2 ≤ D*(A n).marks.card)
    (V : Ultrafilter (Σn, ↥(A n).marks)) (hV : (V : Filter _) ≤ densityFilter (fun n ↦ ↥(A n).marks)) :
    let K := BaseGerm V Sigma.fst ℂ
    let _ : Algebra K (MarkGerm V ℂ) := (pull V Sigma.fst).toAlgebra
    AlgebraicIndependent K ![Germ.ofFun (l:=(V:Filter _)) (fun e : Σn, ↥(A n).marks ↦ ((R e.1).pt false 1 e.2).1),
                             Germ.ofFun (l:=(V:Filter _)) (fun e : Σn, ↥(A n).marks ↦ ((R e.1).pt false 2 e.2).1)] := by
  classical
  let x (n : ℕ) (e : (A n).marks) := ![((R n).pt false 1 e).1,((R n).pt false 2 e).1]
  let S n r := (univ : Finset (J n)).image (fun e ↦ ((R n).pt false r e).1)
  have le_card (n : ℕ) (r : Fin 3) (hr : r≠0): (S n r).card≤w n := by
    have eq : S n r=((univ : Finset (J n)).image (recPair (R n).pt r)).image (fun v ↦ v.1.1) := by
      rw [Finset.image_image]; rfl
    rw [eq]; exact card_image_le.trans ((R n).size r hr)
  let Φ n := S n 1 ∪ S n 2
  have hs (n : ℕ) (e : (A n).marks) (i : Fin 2) : x n e i ∈ Φ n := by
    fin_cases i
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ e.val))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ e.val))
  have hcard (n : ℕ) : (Φ n).card ≤ 2*w n := by
    simpa [two_mul] using (card_union_le (S n 1) (S n 2)).trans
      (Nat.add_le_add (le_card n 1 (by decide)) (le_card n 2 (by decide)))
  have cap (n : ℕ) (q : Fin 2→ℂ) : (univ.filter (fun e ↦ x n e=q)).card ≤ κ := by
    apply (card_le_card_of_injOn (fun e:(A n).marks ↦ e.1) (t:=univ.filter fun e ↦
      ((R n).pt false 1 e).1=q 0 ∧ ((R n).pt false 2 e).1=q 1) _ (Subtype.val_injective.injOn)).trans ((R n).cap _ _)
    intro e h
    have eq := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,congrFun eq 0,congrFun eq 1⟩
  have H := independent_tags_scale hw V hV x Φ hs cap (Eventually.of_forall hcard) (Eventually.of_forall
    (fun n ↦ show w n*w n≤D*Fintype.card ↥(A n).marks by simpa [sq] using hd n))
  convert H using 1
  ext i
  fin_cases i <;> rfl

/-- Two-frame contradiction on actual sampled rows. -/
theorem sampled {J : ℕ→Type u} [∀n,Fintype (J n)] {w : ℕ→ℕ} (R : ∀n, Row (J n) (w n) κ)
    (A : ∀n, Sample (R n)) (hw : Tendsto w atTop atTop) {D : ℕ}
    (hd : ∀n,w n^2≤D*(A n).marks.card)
    (transfer : ∀V : Ultrafilter (Σn, ↥(A n).marks), PolyLaw V (fun n ↦ (R n).p)) : False := by
  classical
  let X := fun n ↦ ↥(A n).marks
  obtain ⟨V,hV⟩ := choose_marks_scale X hw (Eventually.of_forall (fun n ↦
      show w n*w n≤D*Fintype.card (X n) by simpa [X,sq] using hd n))
  let K := BaseGerm V Sigma.fst ℂ
  let L := MarkGerm V ℂ
  let _ : Algebra K L := (pull V Sigma.fst).toAlgebra
  have : IsAlgClosed K := germ_isAlgClosed (K:=ℂ) (V.map Sigma.fst)
  have : CharZero K := germ_charZero (K:=ℂ) (V.map Sigma.fst)
  obtain ⟨P,hP,hY,hB,hS,hit⟩ := transfer V
  let pt (t : Bool) (r : Fin 3) (e : Sigma X) := (R e.1).pt t r e.2
  let obs s (e : Sigma X) := (R e.1).pt false 0 ((A e.1).arm s e.2)
  let anc t s n := (R n).pt t (opp s) (A n).anchor
  let g t r := liftPt V (pt t r)
  let a t s := liftPt (V.map Sigma.fst) (anc t s)
  let q s := liftPt V (obs s)
  have hg (t : Bool) (r : Fin 3) : On P (g t r).1 (g t r).2 := hit _ fun e ↦ (R e.1).onCurve _ _ _
  have hq (s : Bool) : On P (q s).1 (q s).2 := hit _ fun e ↦ (R e.1).onCurve _ _ _
  have col (t : Bool) : Col (g t 1).1 (g t 1).2 (g t 2).1 (g t 2).2 (g t 0).1 (g t 0).2 :=
    lift_col V _ _ _ fun e ↦ (R e.1).joined _ _
  have fixed : g false 0=g true 0 := congrArg (liftPt V) (funext (fun e ↦ (R e.1).fixed e.2))
  have hi : AlgebraicIndependent K ![(g false 1).1,(g false 2).1] := independent R A hw hd V hV
  have pr (t : Bool) {r j : Fin 3} (z : r≠j) : (g t r).1 ≠ (g t j).1 :=
    corner_ne V _ _ fun e ↦ ((R e.1).proper t e.2).ne z
  have move : (g false 1).1 ≠ (g true 1).1 := corner_ne V _ _ fun e ↦ (R e.1).moves e.2
  have hc (t s : Bool) : Col (algebraMap K L (a t s).1) (algebraMap K L (a t s).2)
      (g t (leg s)).1 (g t (leg s)).2 (q s).1 (q s).2 :=
    lift_col V ((anc t s) ∘ Sigma.fst) _ _ (fun e ↦ arm_col (A e.1) s t e.2)
  have ha (s : Bool) : Anchored P (g false (leg s)).1 (g false (leg s)).2 (g true (leg s)).1 (g true (leg s)).2 :=
    ⟨hg _ _,hg _ _,(a false s).1,(a false s).2,(a true s).1,(a true s).2,(q s).1,(q s).2,hq _,
      .inl (corner_ne V _ _ fun e ↦ (arm_ne (A e.1) s e.2).1),
      .inl (corner_ne V _ _ fun e ↦ (arm_ne (A e.1) s e.2).2),hc false s,hc true s⟩
  have e := QuarticAnchor.snapshot hP hY hB hS (ha true) (ha false) hi (.inl move)
    (.inl (pr true (by decide : (1:Fin 3)≠2))) (hg false 0) (col false) (by rw [fixed]; exact col true)
  rcases e with l|r
  · exact pr false (by decide : (0:Fin 3)≠1) l.1
  · exact pr false (by decide : (0:Fin 3)≠2) r.1

end
end Erdos104.QuarticRows
