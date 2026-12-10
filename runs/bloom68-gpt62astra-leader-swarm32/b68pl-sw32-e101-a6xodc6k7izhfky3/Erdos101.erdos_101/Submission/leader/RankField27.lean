import Submission.TotalType27
import Submission.BorelField8

/-! Pointwise equivariant Borel ordered coordinate fields of the stationary rank charts,
with the exact agreement ties needed by the real redraw and row-decoding layers. -/
namespace Erdos101.RankField27
open MvPolynomial MeasureTheory Filter
open PrimaryMarks27 TotalType27 StationaryLimit27 PrimaryType8
noncomputable section
variable {A D K : Type*}

def diag (ω : Space A K) : Diagram (Rank × K) where
  zeroSet := {p | bit ω p = 0}
  consistent P := by
    obtain ⟨x,h⟩ := TotalType27.realize ω P
    exact ⟨x,fun p hp => (h p hp).1⟩

def sig (ω : Space A K) : PrimaryType8.Signs (diag ω) where
  nonnegative := {p | bit ω p ≠ 1}
  realize := TotalType27.realize ω

def family [MeasurableSpace A] [Countable K] : FieldFamily (Space A K) (Rank × K) where
  D := diag
  S := sig
  mz p := (bit_measurable p) (measurableSet_singleton 0)
  ms p := ((bit_measurable p) (measurableSet_singleton 1)).compl

abbrev F (ω : Space A K) := (diag ω).CoordField
abbrev coords (ω : Space A K) := (diag ω).x
abbrev order (ω : Space A K) : LinearOrder (F ω) := (sig ω).order

theorem field_strict (ω : Space A K) : letI := order ω; IsStrictOrderedRing (F ω) := (sig ω).strictOrdered

theorem poly_zero (ω : Space A K) (p : PrimaryMarks27.Poly K) :
    aeval (coords ω) p = 0 ↔ bit ω p = 0 := (diag ω).eval_x_zero p

theorem poly_nonneg (ω : Space A K) (p : PrimaryMarks27.Poly K) :
    (order ω).le 0 (aeval (coords ω) p) ↔ bit ω p ≠ 1 := (sig ω).poly_nonneg p

/-- The original ancestor of a variable is obtained by positive displacement in the
old chart, since shift(g)(ω)(h)=ω(g+h). -/
def translate (g : Rank) : Rank × K ≃ Rank × K := (Equiv.addLeft g).prodCongr (Equiv.refl K)

lemma translate_apply (g : Rank) (x : Rank × K) : translate g x = move g x := rfl

lemma preserves (g : Rank) (ω : Space A K) : (diag (shift g ω)).Preserves (diag ω) (translate g) := by
  intro p
  change bit (shift g ω) p = 0 ↔ bit ω (rename (translate g) p) = 0
  rw [bit_shift]; rfl

lemma sig_preserves (g : Rank) (ω : Space A K) (p : PrimaryMarks27.Poly K) :
    p ∈ (sig (shift g ω)).nonnegative ↔ rename (translate g) p ∈ (sig ω).nonnegative := by
  change bit (shift g ω) p ≠ 1 ↔ bit ω (rename (translate g) p) ≠ 1
  rw [bit_shift]; rfl

/-- Relabeling is a canonical field isomorphism *for every world*, so a polynomial chart
constructed at a non-fixed host event can be rerooted without further null-set choices. -/
def relabel (g : Rank) (ω : Space A K) : F (shift g ω) ≃ₐ[ℚ] F ω :=
  (diag (shift g ω)).relabel (diag ω) (translate g) (preserves g ω)

theorem relabel_coords (g : Rank) (ω : Space A K) (i : Rank × K) :
    relabel g ω (coords (shift g ω) i) = coords ω (move g i) :=
  (diag (shift g ω)).relabel_x _ (translate g) _ i

theorem relabel_le (g : Rank) (ω : Space A K) (x y : F (shift g ω)) :
    (order ω).le (relabel g ω x) (relabel g ω y) ↔ (order (shift g ω)).le x y :=
  (sig _).relabel_le _ (translate g) (preserves _ _) (sig_preserves _ _) x y

lemma coords_section [MeasurableSpace A] [Countable K] (i : Rank × K) :
    (family (A:=A) (K:=K)).Section (fun ω => coords ω i) := by
  have h := (family (A:=A) (K:=K)).eval_poly (X i)
  change (family (A:=A) (K:=K)).Section (fun ω => aeval (coords ω) (X (R:=ℚ) i)) at h
  simpa only [aeval_X] using h

section Model
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
open RankLaw27 JumpClock27
variable [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [CompactSpace A] [BorelSpace A]
  [Countable D] [Countable K]
local instance bs : BorelSpace Stamp := inferInstance
local instance bsd : BorelSpace (D → Stamp) := Pi.borelSpace
local instance bs2 : BorelSpace (Fin 2 × (D → Stamp)) := Prod.borelSpace
local instance bsA : BorelSpace (Meta A D) := Prod.borelSpace
local instance polycnt : Countable (PrimaryMarks27.Poly K) :=
  (AddMonoidAlgebra.coeff_injective (R:=ℚ) (M:=(Rank × K) →₀ ℕ)).countable
local instance scs : SecondCountableTopology Stamp := inferInstance
local instance scD : SecondCountableTopology (D → Stamp) := inferInstance
local instance sc2 : SecondCountableTopology (Fin 2 × (D → Stamp)) := inferInstance
local instance sca : SecondCountableTopology (Meta A D) := inferInstance
local instance scm : SecondCountableTopology (Mark (Meta A D) K) := inferInstance
local instance scw : SecondCountableTopology (World A D K) := inferInstance
local instance ts3 : T3Space (Meta A D) := inferInstance
local instance tsP : T3Space (Mark (Meta A D) K) := inferInstance
local instance tw : T3Space (World A D K) := inferInstance
local instance met : TopologicalSpace.MetrizableSpace (World A D K) := inferInstance
local instance bsP : BorelSpace (Mark (Meta A D) K) := Prod.borelSpace
local instance bsW : BorelSpace (World A D K) := Pi.borelSpace


set_option linter.unusedSectionVars false

variable (side : ℕ → ℕ) (c : (j : ℕ) → Chart A D K (side j))

theorem coords_observed (hs : Tendsto side atTop atTop) :
    ∀ᵐ ω ∂(μ side c : Measure (World A D K)), ∀ (g : Rank) (p : PrimaryMarks27.Poly K),
    (aeval (coords ω ∘ move g) p = 0 ↔ test (g,p) ω = 0) ∧
    ((order ω).le 0 (aeval (coords ω ∘ move g) p) ↔ test (g,p) ω ≠ 1) := by
  filter_upwards [bit_eq_observed side c hs] with ω h g p
  rw [← aeval_rename,poly_zero,poly_nonneg,← bit_shift, h]; exact ⟨Iff.rfl,Iff.rfl⟩

/-- Signed realization at a finite list of occurrent query positions in one actual chart,
with simultaneous auxiliary conditions, arbitrary fixed collar and lower index bound.
The rational algebraic language can involve arbitrarily many previous ancestor sites. -/
theorem witnesses (hs : Tendsto side atTop atTop) :
    ∀ᵐ ω ∂(μ side c : Measure (World A D K)), ∀ (keys : Finset (Key K)) (r N : ℕ) (V : Set (World A D K)),
    V ∈ nhds ω → ∃ j ≥ N, ∃ z : Torus (side j), z ∉ collar (side j) r ∧ states side c j z ∈ V ∧
     ∀ q ∈ keys, let α := aeval (rooted (c j).raw z ∘ move q.1) q.2
                  let β := aeval (coords ω ∘ move q.1) q.2
                  (α = 0 ↔ β = 0) ∧ (0 ≤ α ↔ (order ω).le 0 β) := by
  filter_upwards [PrimaryMarks27.common_root side (fun j => (c j).aux) (fun j => (c j).raw) hs,
    coords_observed side c hs] with ω hroot hcoords keys r N V hV
  obtain ⟨j,hj,z,hz,hV',hkeys⟩ := hroot keys r N V hV
  refine ⟨j,hj,z,hz,hV',fun q hq => ?_⟩
  dsimp only
  have ht := hkeys q hq
  rw [aeval_rename] at ht
  obtain ⟨hzero,hge⟩ := hcoords q.1 q.2
  rw [← ht,encodeSign_zero] at hzero
  rw [← ht,Ne,encodeSign_neg,not_lt] at hge
  exact ⟨hzero.symm,hge.symm⟩

end Model
end
end Erdos101.RankField27
#print axioms Erdos101.RankField27.family
#print axioms Erdos101.RankField27.relabel_coords
#print axioms Erdos101.RankField27.relabel_le
#print axioms Erdos101.RankField27.coords_section
#print axioms Erdos101.RankField27.coords_observed
#print axioms Erdos101.RankField27.witnesses
