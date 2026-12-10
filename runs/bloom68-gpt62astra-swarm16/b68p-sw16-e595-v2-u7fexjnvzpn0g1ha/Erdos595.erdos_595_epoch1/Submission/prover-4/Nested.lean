import Submission.Slalom
import Submission.Flags
import Submission.SmallER

/-!
# Nested cylinders on matrix rows

In a block indexed by an increasing pair `(a,b)`, a coarse point is a full row.
The subset specified by a matrix and a cutoff tests this row only on the columns
before the cutoff, against row `b` of the matrix. Thus the earlier right arguments
of the color tests at `b` are all representable by matrices cut off at `b`.
-/
namespace Erdos595Aux.Nested
open SimpleGraph Slalom
universe u
variable {I : Type u} [LinearOrder I] {Z : I → Type u}

private abbrev RecRow (Z : I → Type u) := (k : I) → Z k
private abbrev Mat (Z : I → Type u) := I → RecRow Z
private abbrev Site (I : Type u) [LinearOrder I] := {p : I ×ₗ I // (ofLex p).1 < (ofLex p).2}
private abbrev J (Z : I → Type u) := Site I ×ₗ RecRow Z
private def mk {a b : I} (ab : a < b) (r : RecRow Z) : J Z := toLex (⟨toLex (a,b),ab⟩,r)
private def start (q : J Z) : I := (ofLex (ofLex q).1.val).1
private def head (q : J Z) : I := (ofLex (ofLex q).1.val).2
private def row (q : J Z) : RecRow Z := (ofLex q).2
private theorem ord (q : J Z) : start q < head q := (ofLex q).1.property
private def shift (Z : I → Type u) : SimpleGraph (J Z) where
  Adj p q := head p = start q ∨ head q = start p
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun p h => (ord p).ne' (or_self_iff.mp h)⟩
private theorem cf : (shift Z).CliqueFree 3 := by
  classical
  rintro t ht
  obtain ⟨a,b,c,ab,ac,bc,-⟩ := is3Clique_iff.mp ht
  change _ ∨ _ at ab ac bc
  have ha := ord a; have hb := ord b; have hc := ord c
  grind

private def pre (b : I) (X : Mat Z) : Past Z b := fun p k => X p k.1
private def cell (b : I) (M : Past Z b) : Set (J Z) := {q | ∀ k : {k // k < b}, row q k.val = M (head q) k}
private abbrev U (b : I) (X : Mat Z) := cell b (pre b X)

private def fits (d : J Z → Set (J Z) → Set (J Z) → ℕ) (b : I) (r : RecRow Z)
    (arg : Args Z b) (Y : Mat Z) : Prop := pre b Y = arg.2.1 ∧ Y b = r ∧
      ∀ a (ab : a < b), d (mk ab r) (U arg.1 Y) (cell b (arg.2.2.1 a)) = arg.2.2.2 a
private noncomputable def pick (d : J Z → Set (J Z) → Set (J Z) → ℕ) (b : I) (r : RecRow Z)
    (arg : Args Z b) : Mat Z :=
  open Classical in if h : ∃ Y, fits d b r arg Y then h.choose else fun _ => r
private theorem pick_fits {d : J Z → Set (J Z) → Set (J Z) → ℕ} {b : I} {r : RecRow Z}
    {arg : Args Z b} (h : ∃ Y, fits d b r arg Y) : fits d b r arg (pick d b r arg) := by
  classical
  rw [pick,dif_pos h]; exact h.choose_spec
private def query (d : J Z → Set (J Z) → Set (J Z) → ℕ) (X : Mat Z) (b c : I)
    (old : ∀ a : I, a < b → I → Mat Z) : Args Z b :=
  let prev : I → Past Z b := fun a => if h : a < b then pre b (old a h b) else pre b X
  (c, pre b X, prev, fun a => if ab : a < b then d (mk ab (X b)) (U c X) (cell b (prev a)) else 0)

variable [WellFoundedLT I]
private noncomputable def ylib (d : J Z → Set (J Z) → Set (J Z) → ℕ) (X : Mat Z) : I → I → Mat Z :=
  wellFounded_lt.fix (C := fun _ : I => I → Mat Z) fun b old c =>
    pick d b (X b) (query d X b c old)
private theorem ylib_eq (d : J Z → Set (J Z) → Set (J Z) → ℕ) (X : Mat Z) (b c : I) :
    ylib d X b c = pick d b (X b) (query d X b c fun i _ => ylib d X i) := by
  rw [ylib,WellFounded.fix_eq]
private theorem ylib_props (d : J Z → Set (J Z) → Set (J Z) → ℕ) (X : Mat Z) (b c : I) :
    pre b (ylib d X b c) = pre b X ∧ ylib d X b c b = X b ∧
      ∀ a (ab : a < b), d (mk ab (X b)) (U c (ylib d X b c)) (U b (ylib d X a b)) =
        d (mk ab (X b)) (U c X) (U b (ylib d X a b)) := by
  let arg := query d X b c fun i _ => ylib d X i
  have h : fits d b (X b) arg X := by
    refine ⟨rfl,rfl,?_⟩
    intro a ab
    simp [arg,query,ab]
  have g := pick_fits ⟨X,h⟩
  rw [← ylib_eq d X b c] at g
  refine ⟨g.1,g.2.1,?_⟩
  intro a ab
  simpa [arg,query,ab] using g.2.2 a ab

theorem of_inputs (er : ∀ f : I → I → I → ℕ, ∃ a b c s, a < b ∧ b < c ∧ c < s ∧
    f a b s = f b c s ∧ f b c s = f a b c)
    (avoid : ∀ F : (i : I) → RecRow Z → I → Args Z i → Z i,
      ∃ X : Mat Z, ∀ i p, p ≠ i → ∀ arg, X p i ≠ F i (X i) p arg) :
    ∃ (T : Type u) (_ : LinearOrder T) (_ : WellFoundedLT T) (H : SimpleGraph T),
      H.CliqueFree 3 ∧ FlagArrow T H := by
  classical
  let _ : LinearOrder (RecRow Z) := linearOrderOfSTO WellOrderingRel
  let _ : WellFoundedLT (RecRow Z) := ⟨WellOrderingRel.isWellOrder.wf⟩
  refine ⟨J Z, inferInstance, inferInstance, shift Z, cf,?_⟩
  intro d
  let F (i : I) (r : RecRow Z) (p : I) (arg : Args Z i) := pick d i r arg p i
  obtain ⟨X,hX⟩ := avoid F
  let Y := ylib d X
  have blind (i t p : I) (hp : p ≠ i) : X p i ≠ Y i t p i := by
    dsimp [Y]; rw [ylib_eq]
    exact hX i p hp _
  have props := ylib_props d X
  let f (a b s : I) := if e : a < b then d (mk e (X b)) (U s X) (U b (Y a b)) else 0
  obtain ⟨a,b,c,s,ab,bc,cs,hab,hbc⟩ := er f
  simp only [f, dif_pos ab, dif_pos bc] at hab hbc
  let j := mk ab (X b)
  let t := mk bc (X c)
  have jt : j < t := Prod.Lex.lt_iff.mpr <| Or.inl <|
    (show (ofLex j).1 < (ofLex t).1 from Prod.Lex.lt_iff.mpr (Or.inl ab))
  refine ⟨j,t,U s X,U b (Y a b),U c (Y b c),jt, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, hab,?_⟩
  · intro k
    exact congrFun ((props b c).2.1).symm k.1
  · intro w wP wQ
    apply Or.inl; change head w = a
    by_contra hn
    exact blind a b _ hn ((wP ⟨a,ab.trans (bc.trans cs)⟩).symm.trans (wQ ⟨a,ab⟩))
  · intro w wP wS
    apply Or.inl; change head w = b
    by_contra hn
    exact blind b c _ hn ((wP ⟨b,bc.trans cs⟩).symm.trans (wS ⟨b,bc⟩))
  · intro w wS wQ
    apply Or.inl; change head w = a
    by_contra hn
    have e := congrFun (congrFun (props b c).1 (head w)) ⟨a,ab⟩
    exact blind a b _ hn (e.symm.trans ((wS ⟨a,ab.trans bc⟩).symm.trans (wQ ⟨a,ab⟩)))
  · exact hbc.trans ((props b c).2.2 a ab).symm

/-- A triangle-free flag system that replays all three colors of a putative monochrome triangle. -/
theorem exists_flag_arrow : ∃ (T : Type u) (_ : LinearOrder T) (_ : WellFoundedLT T) (H : SimpleGraph T),
      H.CliqueFree 3 ∧ FlagArrow T H := by
  classical
  obtain ⟨I,o,wo,er⟩ := FiniteER.exists_triple4 (ULift.{u,0} ℕ)
  let _ : LinearOrder I := o
  let _ : WellFoundedLT I := wo
  obtain ⟨Z,_,avo⟩ := exists_avoid I
  refine of_inputs (Z := Z) (I := I) (fun f ↦ ?_) avo
  obtain ⟨a,b,c,d,ab,bc,cd,h₁,h₂,h₃⟩ := er (fun a b c ↦ ULift.up (f a b c))
  have h := h₂.trans h₃
  exact ⟨a,b,c,d,ab,bc,cd,congrArg ULift.down h,congrArg ULift.down (h₁.trans h).symm⟩

end Erdos595Aux.Nested
