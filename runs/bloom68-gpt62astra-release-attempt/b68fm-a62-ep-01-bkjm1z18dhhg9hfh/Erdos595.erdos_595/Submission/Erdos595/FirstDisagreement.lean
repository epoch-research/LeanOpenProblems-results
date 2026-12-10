import Submission.Erdos595.Rows
import Submission.Erdos595.ErdosRado
import Mathlib.Order.Fin.Tuple

/-! Inner tree of tags: a row only restricts the FIRST disagreement of two of
its heads. Nested intersections are thin; unrelated rows need not be linear. -/
namespace CorrelatedRows595
open Set Function
universe u
noncomputable section

structure FRow {I A : Type u} [LinearOrder I] [LinearOrder A] (R : I → I → Prop) where
  lev : I
  root : I → A
  heads : Set (I → A)
  spokes : ∀ v ∈ heads, FS root v lev
  bases : ∀ ⦃v w⦄, v ∈ heads → w ∈ heads → v ≠ w → ∃ j, R lev j ∧ Diff v w j

variable {I A : Type u} [LinearOrder I] [LinearOrder A] {R : I → I → Prop}

def firstMenu (safe : ∀ i j k, R i j → R i k → R j k → False) :
    Menu (I → A) (FRow (A := A) R) where
  root := FRow.root
  heads := FRow.heads
  avoidsSelf := fun p hm => neOfFS (p.spokes _ hm) rfl
  guard := by
    intro p q hv w hw t ht
    by_contra ne
    obtain ⟨j,ij,hj⟩ := p.bases hv hw.1 (neOfFS (q.spokes _ hw.2))
    obtain rfl : j = q.lev := hj.unique (diffOfFS (q.spokes _ hw.2))
    obtain ⟨k,ik,hk⟩ := p.bases hw.1 ht.1 ne
    obtain ⟨l,jl,hl⟩ := q.bases hw.2 ht.2 ne
    exact safe p.lev q.lev k ij ik (hk.unique hl ▸ jl)

/-- Pairs not increasing are simply isolated. -/
private def shift {L : Type u} [LT L] (i j : L ×ₗ L) : Prop :=
  (ofLex i).1 < (ofLex i).2 ∧ (ofLex i).2 = (ofLex j).1 ∧ (ofLex j).1 < (ofLex j).2

private theorem shift_guard {L : Type u} [LinearOrder L] (i j k : L ×ₗ L)
    (ij : shift i j) (ik : shift i k) (jk : shift j k) : False :=
  ij.2.2.ne (ij.2.1.symm.trans (ik.2.1.trans jk.2.1.symm))

private def pairOf {X : Type u} [LinearOrder X] (x y : X) (h : x < y) : Fin 2 ↪o X :=
  .ofStrictMono (![x,y] : Fin 2 → X) (by simpa using h)

/-- A fixed ordered level graph which supplies an entire ordered family of
same-shade forward neighbors of one level, for arbitrary set-sized shades. -/
theorem shift_pencils (D Y : Type u) [Nonempty D] [LinearOrder Y] [WellFoundedLT Y] [Nonempty Y] :
    ∃ L : Ordinal.{u}, ∀ h : (L.ToType ×ₗ L.ToType) → D,
      ∃ (i : L.ToType ×ₗ L.ToType) (s : Y → L.ToType ×ₗ L.ToType), StrictMono s ∧
        (∀ y, i < s y) ∧ (∀ y, shift i (s y)) ∧ ∀ y, h (s y) = h i := by
  let X := Fin 3 ×ₗ Y
  let z : Y := Classical.choice inferInstance
  let a : X := toLex (0,z)
  let b : X := toLex (1,z)
  let t (y : Y) : X := toLex (2,y)
  have ab : a < b := Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide : (0:Fin 3)<1))
  have bt (y) : b < t y := Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide : (1:Fin 3)<2))
  have mt : StrictMono t := fun x y h => Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,h⟩)
  obtain ⟨L,hr⟩ := ErdosRado.finite_arity D X 2
  refine ⟨L, fun h => ?_⟩
  obtain ⟨f,d,hd⟩ := hr (fun p => h (toLex (p 0, p 1)))
  have same (x y : X) (hlt : x < y) : h (toLex (f x, f y)) = d := hd (pairOf x y hlt)
  refine ⟨toLex (f a,f b), fun y => toLex (f b,f (t y)), fun y w hyw => ?_, fun y => ?_,
    fun y => ⟨f.strictMono ab,rfl,f.strictMono (bt y)⟩, fun y => (same _ _ (bt y)).trans (same _ _ ab).symm⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,f.strictMono (mt hyw)⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (f.strictMono ab))

/-- A single menu, specified BEFORE the shading. The type `Y` controls the
size and order of the homogeneous clique of heads in one actual whole row. -/
theorem exists_rich_menu (D Y : Type u) [Nonempty D] [LinearOrder Y] [WellFoundedLT Y] [Nonempty Y] :
    ∃ (T P : Type u) (M : Menu T P), M.Rich D Y := by
  classical
  obtain ⟨L,hL⟩ := shift_pencils D Y
  let J := L.ToType ×ₗ L.ToType
  let B := Alpha J D
  let : LinearOrder B := (exists_wellFoundedLT B).choose
  let M := firstMenu (A := B) (shift_guard (L := L.ToType))
  refine ⟨J → B, FRow (A := B) (shift (L := L.ToType)), M, fun g => ?_⟩
  obtain ⟨_,x,h,_,spl,_,stable⟩ := comb J D g
  obtain ⟨i,s,sm,gt,hr,hs⟩ := hL h
  let e (y : Y) := x (s y)
  have einj : Injective e := by
    intro y z eq
    rcases lt_trichotomy y z with lt|rfl|gt'
    · exact (neOfFS (spl _ _ (sm lt)) eq).elim
    · rfl
    · exact (neOfFS (spl _ _ (sm gt')) eq.symm).elim
  let p : FRow (A := B) shift := {
    lev := i
    root := x i
    heads := range e
    spokes := by rintro v ⟨y,rfl⟩; exact spl _ _ (gt y)
    bases := by
      rintro _ _ ⟨y,rfl⟩ ⟨z,rfl⟩ ne
      rcases lt_trichotomy y z with lt|rfl|gt'
      · exact ⟨s y,hr y,diffOfFS (spl _ _ (sm lt))⟩
      · exact (ne rfl).elim
      · exact ⟨s z,hr z,(diffOfFS (spl _ _ (sm gt'))).symm⟩ }
  exact ⟨p,e,h i,einj,fun y => ⟨y,rfl⟩,fun y => stable _ _ (gt y),
    fun y z lt => (stable _ _ (sm lt)).trans (hs y)⟩

end
end CorrelatedRows595
