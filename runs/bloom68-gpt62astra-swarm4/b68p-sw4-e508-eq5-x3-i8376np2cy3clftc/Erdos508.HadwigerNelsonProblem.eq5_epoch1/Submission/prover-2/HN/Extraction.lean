import FormalConjecturesUtil
import Mathlib.Combinatorics.Compactness
import Mathlib.FieldTheory.AlgebraicClosure

/-! Reusable finite extraction and final bridge, independent of the analytic arguments.
In particular this file does NOT exhibit a finite non-5-colourable patch. -/
namespace HNAuditExtraction

variable {X : Type*}

def ProperOn (E : X → X → Prop) {L : Type*} (c : X → L) : Prop :=
  ∀ x y, E x y → c x ≠ c y

/-- Failure of finite-palette colouring on a (possibly infinite) relation has an actual
finite vertex obstruction, without edge discreteness or vertex countability. -/
theorem finite_obstruction_iff (E : X → X → Prop) (L : Type*) [Finite L] :
    (¬∃ c : X → L, ProperOn E c) ↔
      ∃ S : Finset X, ¬∃ c : S → L, ProperOn (fun x y : S => E x.val y.val) c := by
  classical
  constructor
  · intro h
    by_contra! hn
    choose col hcol using hn
    obtain ⟨c,hc⟩ := Finset.rado_selection_subtype (β:=fun _ : X => L) col
    apply h
    refine ⟨c,fun x y hxy he => ?_⟩
    let s : Finset X := {x,y}
    let a : s := ⟨x,by simp [s]⟩
    let b : s := ⟨y,by simp [s]⟩
    obtain ⟨t,ht,heq⟩ := hc s
    exact hcol t (Set.inclusion ht a) (Set.inclusion ht b) hxy
      ((heq a).symm.trans (he.trans (heq b)))
  · rintro ⟨s,hs⟩ ⟨c,hc⟩
    exact hs ⟨c ∘ Subtype.val,fun a b => hc a b⟩

noncomputable abbrev A := algebraicClosure ℚ ℂ
abbrev actualEdge (a b : A) := dist (a:ℂ) (b:ℂ) = 1
abbrev AlgebraicFive := ∃ c : A → Fin 5, ProperOn actualEdge c

/-- Under the mathematical noncolourability premise on algebraic points no real-closed
field transfer is needed to get an obstruction with algebraic coordinates. -/
theorem algebraic_finite_iff : (¬ AlgebraicFive) ↔
    ∃ S : Finset A, ¬∃ c : S → Fin 5, ProperOn (fun x y : S => actualEdge x y) c :=
  finite_obstruction_iff actualEdge (Fin 5)

/-- No numeral/graph identification assumption is hidden at the final interface. -/
theorem target_of_not_algebraicFive (ha : ¬AlgebraicFive) :
    ¬ (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 5 := by
  intro e
  have col := SimpleGraph.chromaticNumber_le_iff_colorable.mp (by simpa using e.le :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ (5:ℕ))
  obtain ⟨c⟩ := col
  let p (z:A) : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨Complex.orthonormalBasisOneI.repr (z:ℂ),Set.mem_univ _⟩
  apply ha
  refine ⟨c ∘ p,fun x y h => c.valid (v:=p x) (w:=p y) ?_⟩
  change dist (Complex.orthonormalBasisOneI.repr (x:ℂ)) (Complex.orthonormalBasisOneI.repr (y:ℂ))=1
  simpa only [LinearIsometryEquiv.dist_map] using h

/-- A literal finite algebraic obstruction, if extracted, is sufficient for the requested disproof. -/
theorem target_of_bad_patch (S : Finset A)
    (hs : ¬∃ c : S → Fin 5, ProperOn (fun x y : S => actualEdge x y) c) :
    ¬ (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 5 :=
  target_of_not_algebraicFive (algebraic_finite_iff.mpr ⟨S,hs⟩)

end HNAuditExtraction
