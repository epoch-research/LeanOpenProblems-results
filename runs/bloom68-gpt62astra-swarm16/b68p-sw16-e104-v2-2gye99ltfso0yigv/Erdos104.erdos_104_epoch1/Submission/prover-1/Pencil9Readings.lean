import Submission.PencilPinReadout
import Submission.PhysicalWitness
import Submission.SlowPins

/-! Small receiving-side rewrites, separate from the byte-exact board modules. -/
open Erdos104 Erdos104.Gaussian Erdos104.Pencil
open scoped Erdos104.Gaussian

namespace Pencil9Readings
variable {k U : Type*} [Field k] [Field U] [LinearOrder U] [IsStrictOrderedRing U] [Algebra k U]
  {F : IntermediateField k U} (p : CommonLine F)

/-- Cartesian old and new readings in the common *ambient real* field. -/
def old (a : F × F) : U × U := (a.1.val, a.2.val)
def newPos (a : F × F) : U × U := (p.view (p.realIn a.1), p.view (p.realIn a.2))

theorem second_site_fst (a : F × F) : p.second (p.site a).1 =
    (⟨(newPos p a).1, (newPos p a).2⟩ : G U) := rfl

theorem second_bar (z : p.K) : p.second (bar p.L z) = bar U (p.second z) :=
  complexify_bar p.view.toRingHom z

theorem second_site_snd (a : F × F) : p.second (p.site a).2 =
    bar U (⟨(newPos p a).1, (newPos p a).2⟩ : G U) := second_bar p (p.splitSite a)

/-- For the literal `observed`, in order: old left/right, new left/right. -/
def physical (a b : F × F) : Fin 4 → U × U := ![old a, old b, newPos p a, newPos p b]

omit [LinearOrder U] [IsStrictOrderedRing U] in
lemma omega_ne_zero : (QuadraticAlgebra.omega : G U) ≠ 0 := fun h => by
  simpa using congrArg QuadraticAlgebra.im h

omit [LinearOrder U] [IsStrictOrderedRing U] in
private lemma up_plus (x y : U) : (⟨x,y⟩ : G U) =
    algebraMap U (G U) x + QuadraticAlgebra.omega * algebraMap U (G U) y := by
  ext <;> simp

omit [LinearOrder U] [IsStrictOrderedRing U] in
private lemma up_minus (x y : U) : bar U (⟨x,y⟩ : G U) =
    algebraMap U (G U) x - QuadraticAlgebra.omega * algebraMap U (G U) y := by
  ext <;> simp

theorem observed_eq (a b : F × F) (s : Fin 4) :
    let xy := physical p a b s; let φ := algebraMap U (G U); let i := (QuadraticAlgebra.omega : G U)
    SlowEdgeWitness.observed p.first p.second s (p.site a) (p.site b) =
      ![φ xy.1 + i*φ xy.2, φ xy.1 - i*φ xy.2] := by
  dsimp only
  funext t; fin_cases s <;> fin_cases t
  · exact up_plus ..
  · exact (p.first_site_snd a).trans (up_minus ..)
  · exact up_plus ..
  · exact (p.first_site_snd b).trans (up_minus ..)
  · exact up_plus ..
  · exact (second_site_snd p a).trans (up_minus ..)
  · exact up_plus ..
  · exact (second_site_snd p b).trans (up_minus ..)

/-- No center descent needed: the existing square-of-two-bars lemma in prover-9. -/
lemma square_delta (a b q : F × F) (ha : CommonLine.dsq a q = 1) (hb : CommonLine.dsq b q = 1) :
    IsSquare (FFEndpoint.delta (p.site a) (p.site b)) :=
  SlowPins.square_of_unit_bars _ _ _ _ _ _ (p.unit_bars b q hb) (p.unit_bars a q ha)

lemma old_ne_new (a b : F × F) (h : Transcendental k (CommonLine.dsq a b)) :
    let A := p.site a; let B := p.site b; let d := (A.1-B.1)*(A.2-B.2); p.first d ≠ p.second d :=
  (p.two_dist a b h).symm
end Pencil9Readings
