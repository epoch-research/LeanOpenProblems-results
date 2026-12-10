import Submission.FrameDiagonal
import Submission.LatinRigidity

/-! Extract a partial Latin table from one diagonal pencil. Only entries
certified by corners of surviving frames are used. No completion of a partial
Latin square is required: each row is separately extended to a permutation. -/
namespace E713.Frame
open Finset SimpleGraph Equiv
noncomputable section

/-- A relation on three coordinates with pairwise determination gives
independently completed permutations with the required separation. -/
theorem complete_cells {T : Type*} {D : ℕ} (v : Dir → T → Fin D)
    (det : ∀ {i j : Dir} {a b : T}, i ≠ j → v i a = v i b → v j a = v j b → ∀ k, v k a = v k b) :
    ∃ (rows : Fin D → Perm (Fin D)) (Good : Fin D → Fin D → Prop),
      (∀ i j y, i ≠ j → Good i y → Good j y → rows i y ≠ rows j y) ∧
      ∀ t, Good (v 0 t) (v 1 t) ∧ rows (v 0 t) (v 1 t) = v 2 t := by
  classical
  let Good i y := ∃ t, v 0 t = i ∧ v 1 t = y
  let rep i (y : {y // Good i y}) : T := y.prop.choose
  have spec (i) (y : {y // Good i y}) : v 0 (rep i y) = i ∧ v 1 (rep i y) = y := y.prop.choose_spec
  have inj (i) : Function.Injective (fun y : {y // Good i y} => v 2 (rep i y)) := by
    intro y z h
    exact Subtype.ext (((spec i y).2.symm.trans (det (i := 0) (j := 2) (by decide)
      ((spec i y).1.trans (spec i z).1.symm) h 1)).trans (spec i z).2)
  choose rows hrows using fun i => Perm.exists_extending_pair (fun y : {y // Good i y} => y.val)
    (fun y => v 2 (rep i y)) Subtype.val_injective (inj i)
  have cell (t : T) : Good (v 0 t) (v 1 t) ∧ rows (v 0 t) (v 1 t) = v 2 t := by
    have hg : Good (v 0 t) (v 1 t) := ⟨t,rfl,rfl⟩
    let y : {y // Good (v 0 t) y} := ⟨_,hg⟩
    exact ⟨hg,(hrows _ y).trans (det (i := 0) (j := 1) (by decide) (spec _ y).1 (spec _ y).2 2)⟩
  refine ⟨rows,Good,?_,cell⟩
  rintro i j y hij ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩ he
  have hs : v 2 a = v 2 b := (cell a).2.symm.trans (by simpa [ha,hb] using he.trans (by simpa [hb] using (cell b).2))
  exact hij (det (i := 1) (j := 2) (by decide) (ha.trans hb.symm) hs 0)

private theorem cnt_nat {T : Type*} [Fintype T] (P : T → Prop) : cnt P = Nat.card {t // P t} := by
  classical rw [cnt_card, Nat.card_eq_fintype_card]

private theorem largest_fiber {T U : Type*} [Fintype T] [Fintype U] [Nonempty U]
    (P : T → Prop) (key : T → U) : ∃ k, cnt P ≤ Fintype.card U * cnt (fun t => P t ∧ key t = k) := by
  classical
  let weight (k : U) := cnt fun t => P t ∧ key t = k
  obtain ⟨k,-,hk⟩ := exists_max_image univ weight univ_nonempty
  refine ⟨k,?_⟩
  calc cnt P = ∑ i, ((univ.filter P).filter (fun t => key t = i)).card :=
          card_eq_sum_card_fiberwise (t := univ) (fun _ _ => mem_univ _)
       _ = ∑ i, weight i := by
          apply sum_congr rfl; intro i _; unfold weight cnt
          congr 1; ext; simp
       _ ≤ ∑ _ : U, weight k := sum_le_sum hk
       _ = _ := by simp [weight]

variable {X : Type*} [Fintype X] [Nonempty X] {G : SimpleGraph X} {D : ℕ}
abbrev Key (X : Type*) (D : ℕ) := X × (Dir → Fin D)
def key (C : Chart G D) (t : Quad X) : Key X D := (diagonal G t 0, fun i => C.ix (diagonal G t 0) (tip G t i))
def addr (C : Chart G D) (t : Quad X) (i : Dir) (c : Corner) := C.ix (tip G t i) (pencil G t i c)
abbrev Fiber (C : Chart G D) (k : Key X D) := {t : Quad X // Clean G t ∧ key C t = k}

/-- On a fixed diagonal the ordered rows and first column of a clean frame
specify a successful test. The map into these tests is injective. -/
theorem fiber_latin (C : Chart G D) (hs : ¬ Split G) (k : Key X D) :
    ∃ (rows : Fin D → Perm (Fin D)) (Good : Fin D → Fin D → Prop),
      (∀ i j y, i ≠ j → Good i y → Good j y → rows i y ≠ rows j y) ∧
      cnt (fun t => Clean G t ∧ key C t = k) ≤ latinSuccessCount rows Good := by
  classical
  let T := Fiber C k
  have clean (t : T) : Clean G t.val := t.prop.1
  have tips (t u : T) (i : Dir) : tip G t.val i = tip G u.val i := by
    have e := t.prop.2.trans u.prop.2.symm
    exact C.read (congrArg Prod.fst e) ((clean t).closed hs i) ((clean u).closed hs i)
      (congrFun (congrArg Prod.snd e) i)
  let v (i : Dir) (a : T × Corner) := addr C a.1.val i a.2
  have lines {a b : T × Corner} {i : Dir} (he : v i a = v i b) :
      pencil G a.1.val i a.2 = pencil G b.1.val i b.2 :=
    C.read (tips _ _ _) ((clean _).1.1.inc (through_cases _ _)) ((clean _).1.1.inc (through_cases _ _)) he
  have recover {i j : Dir} {a b : T × Corner} (ij : i ≠ j) (ei : v i a = v i b) (ej : v j a = v j b) :
      a.1.val a.2 = b.1.val b.2 := (clean _).1.1.readCorner (clean _).1.1 ij (lines ei) (lines ej)
  have det {i j : Dir} {a b : T × Corner} (ij : i ≠ j) (ei : v i a = v i b) (ej : v j a = v j b) (q : Dir) :
      v q a = v q b := by
    have el := (clean _).1.readLine (clean _).1 (i := q) (recover ij ei ej) (tips _ _ _)
    exact congrArg₂ C.ix (tips _ _ q) el
  obtain ⟨rows,Good,hLat,cells⟩ := complete_cells v det
  let r (t : T) := v 0 (t,0)
  let s (t : T) := v 0 (t,2)
  let y (t : T) := v 1 (t,0)
  let z (t : T) := v 1 (t,1)
  have flip₁ (t : T) : ((rows (r t)).symm * rows (s t)) (y t) = z t :=
    (rows (r t)).symm_apply_eq.mpr ((cells (t,2)).2.trans (cells (t,1)).2.symm)
  have flip₂ (t : T) : ((rows (r t)).symm * rows (s t)) (z t) = y t :=
    (rows (r t)).symm_apply_eq.mpr ((cells (t,3)).2.trans (cells (t,0)).2.symm)
  have success (t : T) : latinSuccess rows Good (r t) (s t) (y t) := by
    refine ⟨(cells (t,0)).1,(cells (t,2)).1,?_⟩
    rw [pow_two, Perm.mul_apply, flip₁, flip₂]
  let f (t : T) : {a : Fin D × Fin D × Fin D // latinSuccess rows Good a.1 a.2.1 a.2.2} :=
    ⟨(r t,s t,y t),success t⟩
  have inj : Function.Injective f := by
    intro t u e
    have er : r t = r u := congrArg (fun w => w.val.1) e
    have es : s t = s u := congrArg (fun w => w.val.2.1) e
    have ey : y t = y u := congrArg (fun w => w.val.2.2) e
    have ez : z t = z u := by rw [← flip₁,er,es,ey,flip₁]
    apply Subtype.ext; funext c; fin_cases c
    · exact recover (a := (t,0)) (b := (u,0)) (i := 0) (j := 1) (by decide) er ey
    · exact recover (a := (t,1)) (b := (u,1)) (i := 0) (j := 1) (by decide) er ez
    · exact recover (a := (t,2)) (b := (u,2)) (i := 0) (j := 1) (by decide) es ey
    · exact recover (a := (t,3)) (b := (u,3)) (i := 0) (j := 1) (by decide) es ez
  refine ⟨rows,Good,hLat,?_⟩
  rw [cnt_nat,latinSuccessCount]
  exact Nat.card_le_card_of_injective f inj

/-- There are at most `n D³` keys: record the line and three addresses on it.
This bound has no constant-factor loss. -/
theorem latin_of_clean (C : Chart G D) (hd : 0 < D) (hs : ¬ Split G) :
    ∃ (rows : Fin D → Perm (Fin D)) (Good : Fin D → Fin D → Prop),
      (∀ i j y, i ≠ j → Good i y → Good j y → rows i y ≠ rows j y) ∧
      cnt (Clean G) ≤ (Fintype.card X * D^3) * latinSuccessCount rows Good := by
  let : NeZero D := ⟨hd.ne'⟩
  obtain ⟨k,hk⟩ := largest_fiber (Clean G) (key C)
  obtain ⟨rows,Good,hl,hf⟩ := fiber_latin C hs k
  refine ⟨rows,Good,hl,?_⟩
  simpa using hk.trans (Nat.mul_le_mul_left _ hf)

end
end E713.Frame
