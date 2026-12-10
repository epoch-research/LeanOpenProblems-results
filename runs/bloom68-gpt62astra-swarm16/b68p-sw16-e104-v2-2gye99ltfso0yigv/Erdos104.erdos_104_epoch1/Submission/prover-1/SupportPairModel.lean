import Submission.SupportPairRank
import Submission.UnaryCurve
import Submission.CurveProduct
namespace Erdos104.SupportMonodromy
noncomputable section
open Polynomial UnaryCurve
open scoped TensorProduct IntermediateField
variable {k : Type*} [Field k] (f : k[X][X])
abbrev ProductRing := A f ⊗[k] A f
abbrev ProductField := FractionRing (ProductRing f)
def left (a : A f) : ProductField f := algebraMap _ _ (a ⊗ₜ[k] (1 : A f))
def right (a : A f) : ProductField f := algebraMap _ _ ((1 : A f) ⊗ₜ[k] a)
def Wgap := left f (v f) - right f (v f)
def distance := (left f (u f) - right f (u f)) * Wgap f
def discriminant := distance f * (distance f - 4)
variable [IsDomain (ProductRing f)]
def chordPoly : (ProductField f)[X] := X^2 - C (discriminant f)
abbrev PairModel := AdjoinRoot (chordPoly f)
theorem irreducible_chord (hn : ¬ IsSquare (discriminant f)) : Irreducible (chordPoly f) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b h; exact hn ((isSquare_iff_exists_sq _).2 ⟨b,h.symm⟩)
section Markings
variable [Fact (Irreducible (chordPoly f))]
local notation "ι" => AdjoinRoot.of (chordPoly f)
local notation "s" => AdjoinRoot.root (chordPoly f)
def first := (s + ι (distance f)) / (2 * ι (Wgap f))
def second := (s - ι (distance f)) / (2 * ι (Wgap f))
def centerU := ι (left f (u f)) - first f
def centerV := ι (left f (v f)) - (first f)⁻¹
end Markings
variable {L : Type*} [Field L] [Algebra k L]
structure Contact (U V x : L) : Prop where
  ne_zero : x ≠ 0
  on_curve : OnCurve f (U+x) (V+x⁻¹)
structure Matches [Fact (Irreducible (chordPoly f))]
    (φ : PairModel f →ₐ[k] L) (U V x y : L) : Prop where
  center_u : φ (centerU f) = U
  center_v : φ (centerV f) = V
  first_eq : φ (first f) = x
  second_eq : φ (second f) = y
theorem place_pair [Fact (Irreducible (chordPoly f))] [CharZero L]
    (hf : Irreducible f) (hd : 0 < f.natDegree) {U V x y : L}
    (hi : AlgebraicIndependent k ![U,V]) (hx : Contact f U V x) (hy : Contact f U V y)
    (hxy : x ≠ y) : ∃ φ : PairModel f →ₐ[k] L, Matches f φ U V x y := by
  have := genericFact hf hd
  have h := contact_abscissas_independent hi hx.ne_zero hy.ne_zero hxy
    (isAlgebraic_of_onCurve hf hd hx.on_curve) (isAlgebraic_of_onCurve hf hd hy.on_curve)
  let l := place f (h.transcendental 0) hx.on_curve
  let r := place f (h.transcendental 1) hy.on_curve
  have h' : AlgebraicIndependent k ![l (u f),r (u f)] := by simpa [l,r] using h
  let g := CurveProduct.lift l r h'
  have glz : g (left f (u f)) = U+x := by simp [g,left,l]
  have grz : g (right f (u f)) = U+y := by simp [g,right,r]
  have glw : g (left f (v f)) = V+x⁻¹ := by simp [g,left,l]
  have grw : g (right f (v f)) = V+y⁻¹ := by simp [g,right,r]
  have gb : g (Wgap f) = x⁻¹-y⁻¹ := by simp [Wgap,glw,grw]
  have gd : g (distance f) = (x-y)*(x⁻¹-y⁻¹) := by simp [distance,gb,glz,grz]
  have hs : (chordPoly f).eval₂ g.toRingHom (orient x y) = 0 := by
    simp [chordPoly, discriminant, gd,map_ofNat,orient_sq hx.ne_zero hy.ne_zero]
  let φ := AdjoinRoot.liftAlgHom (chordPoly f) g (orient x y) hs
  have base (a : ProductField f) : φ (AdjoinRoot.of (chordPoly f) a) = g a :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have rad : φ (AdjoinRoot.root (chordPoly f)) = orient x y := AdjoinRoot.liftAlgHom_root _ _ _ _
  have h1 : φ (first f) = x := by simpa [first,base,rad,map_ofNat,gd,gb] using recover_first hxy
  have h2 : φ (second f) = y := by simpa [second,base,rad,map_ofNat,gd,gb] using recover_second hxy
  refine ⟨φ, ⟨?_,?_,h1,h2⟩⟩
  · simp only [centerU,map_sub,h1]; rw [base, glz, add_sub_cancel_right]
  · simp only [centerV,map_sub,map_inv₀,h1]; rw [base, glw, add_sub_cancel_right]
end
end Erdos104.SupportMonodromy
