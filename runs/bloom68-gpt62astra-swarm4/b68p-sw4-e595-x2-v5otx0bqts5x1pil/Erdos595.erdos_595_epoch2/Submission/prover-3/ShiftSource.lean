import Submission.Framework
import Submission.ErdosRado

/-! The ordered shift graph as a common rim for all vertex/edge palettes. -/
namespace Erdos595.Solution

universe u
open SimpleGraph

/-- Only increasing pairs are vertices.  The lexicographic order orients each
shift edge in the direction `(a,b) → (b,c)` when `a < b < c`. -/
private abbrev ShiftV (I : Type u) [LT I] :=
  {p : I ×ₗ I // (ofLex p).1 < (ofLex p).2}

private abbrev leftEnd {I : Type u} [LT I] (p : ShiftV I) := (ofLex p.val).1
private abbrev rightEnd {I : Type u} [LT I] (p : ShiftV I) := (ofLex p.val).2
private def seg {I : Type u} [LT I] {a b : I} (h : a < b) : ShiftV I := ⟨toLex (a,b), h⟩

private def shiftG (I : Type u) [LinearOrder I] : SimpleGraph (ShiftV I) where
  Adj p q := rightEnd p = leftEnd q ∨ rightEnd q = leftEnd p
  symm.symm _ _ := Or.symm
  loopless.irrefl p h := p.property.ne' (h.elim id id)

private theorem shift_free (I : Type u) [LinearOrder I] : (shiftG I).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
  have ha : leftEnd a < rightEnd a := a.property
  have hb : leftEnd b < rightEnd b := b.property
  have hc : leftEnd c < rightEnd c := c.property
  simp only [shiftG] at hab hac hbc
  grind

/-- Distinct indices would have distinct sets of incoming colors. -/
private theorem shift_bad (I : Type u) [LinearOrder I]
    (hbig : ∀ p : I → Set (ULift.{u} ℕ), ¬Function.Injective p)
    (f : ShiftV I → ℕ) : ∃ a b, (shiftG I).Adj a b ∧ f a = f b := by
  classical
  by_contra! hn
  let p (i : I) : Set (ULift.{u} ℕ) := {n | ∃ (j : I) (h : j < i), f (seg h) = n.down}
  have sep {i j : I} (hij : i < j) : p i ≠ p j := by
    intro h
    have hn' : ULift.up (f (seg hij)) ∈ p j := ⟨i,hij,rfl⟩
    rw [← h] at hn'
    obtain ⟨k,hki,hcol⟩ := hn'
    exact hn (seg hki) (seg hij) (Or.inl rfl) hcol
  apply hbig p
  intro i j he
  exact le_antisymm (le_of_not_gt fun h ↦ sep h he.symm) (le_of_not_gt fun h ↦ sep h he)

private theorem shift_layer (I D C : Type u) [LinearOrder I] [WellFoundedLT I] [Nontrivial I] :
    Nonempty (Layer (shiftG I) D C) := by
  classical
  -- The extra top index lets *every* pair, even a terminal one, occur as the
  -- first two coordinates of an increasing triple. `none` colors bad tuples.
  obtain ⟨X, lo, wf, arrow⟩ := Partition.erdosRado 3 (WithTop I) (Option (D × C))
  refine ⟨{ L := ShiftV X, ord := inferInstance, wf := inferInstance, G := shiftG X,
            rich := ?_ }⟩
  dsimp only
  intro v e
  let col (s : Fin 3 → X) : Option (D × C) :=
    if h : s 0 < s 1 then
      if h' : s 1 < s 2 then some (v (seg h), e (seg h) (seg h')) else none
    else none
  obtain ⟨g, o, hg⟩ := arrow col
  have canon (a b c : WithTop I) (hab : a < b) (hbc : b < c) :
      some (v (seg (g.strictMono hab)), e (seg (g.strictMono hab)) (seg (g.strictMono hbc))) = o := by
    have hs : StrictMono ![a,b,c] := (strictMono_vecEmpty.vecCons hbc).vecCons hab
    have he := hg _ hs
    change (if h : g a < g b then
      (if h' : g b < g c then some (v (seg h), e (seg h) (seg h')) else none) else none) = o at he
    simpa only [dif_pos (g.strictMono hab), dif_pos (g.strictMono hbc)] using he
  let j (i : I) := g (i : WithTop I)
  have hj : StrictMono j := fun _ _ h ↦ g.strictMono (WithTop.coe_lt_coe.mpr h)
  let k (s : ShiftV I) : ShiftV X := seg (hj s.property)
  obtain ⟨x,y,hxy⟩ := exists_pair_lt I
  let d := v (seg (hj hxy))
  let m := e (seg (hj hxy)) (seg (g.strictMono (WithTop.coe_lt_top y)))
  have ho : o = some (d,m) :=
    (canon x y ⊤ (WithTop.coe_lt_coe.mpr hxy) (WithTop.coe_lt_top y)).symm
  refine ⟨k,d,m,?_,?_,?_⟩
  · intro s t
    change (j (rightEnd s) = j (leftEnd t) ∨ j (rightEnd t) = j (leftEnd s)) ↔
      rightEnd s = leftEnd t ∨ rightEnd t = leftEnd s
    simp only [hj.injective.eq_iff]
  · intro s
    have h := canon (leftEnd s : I) (rightEnd s : I) ⊤ (WithTop.coe_lt_coe.mpr s.property)
      (WithTop.coe_lt_top (rightEnd s))
    exact congrArg Prod.fst (Option.some.inj (h.trans ho))
  · intro s t hadj hlt
    change rightEnd s = leftEnd t ∨ rightEnd t = leftEnd s at hadj
    rcases hadj with hst | hts
    · have hb : rightEnd s < rightEnd t := hst.trans_lt t.property
      have ht : seg (hj hb) = k t := by
        apply Subtype.ext
        exact congrArg toLex (Prod.ext (congrArg j hst) rfl)
      have h := canon (leftEnd s : I) (rightEnd s : I) (rightEnd t : I) (WithTop.coe_lt_coe.mpr s.property)
        (WithTop.coe_lt_coe.mpr hb)
      rw [← ht]
      exact congrArg Prod.snd (Option.some.inj (h.trans ho))
    · have hback : k t < k s := Prod.Lex.lt_iff.mpr (Or.inl (hj (t.property.trans_eq hts)))
      exact (hback.not_gt hlt).elim

/-- A single triangle-free, uncountably chromatic rim which is an ordered
induced vertex-and-edge Ramsey target for all same-universe color palettes. -/
theorem shiftSource : ∃ (U : Type u) (R : SimpleGraph U), R.CliqueFree 3 ∧
    (∀ f : U → ℕ, ∃ a b : U, R.Adj a b ∧ f a = f b) ∧
    (∀ (D C : Type u), Nonempty (Layer R D C)) := by
  let I := Set (Set (ULift.{u} ℕ))
  obtain ⟨lo, wf⟩ := exists_wellFoundedLT I
  exact ⟨_, shiftG I, shift_free I, shift_bad I (fun p ↦ Function.cantor_injective p),
    fun D C ↦ @shift_layer I D C lo wf inferInstance⟩

end Erdos595.Solution
