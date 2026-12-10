import Submission.PacketSelection104
import Submission.PacketReal104
import Submission.PacketCurve104

/-! # From actual Euclidean packet incidences to the independent row and column fields

The fields and their real forms are built from the original Euclidean samples. The extraction
can be used with a fixed finite list of slots of any cardinality, with or without a required
condition of distinct matched displacements. On failing dominance of an individual slot, the
alternative is one real polynomial curve of bounded degree with a positive density of *actual*
marked packet pairs. On failing transcendence, an actual single primary has positive density.
-/

namespace Erdos104.PacketInput
open Filter Set PacketSelection PacketTensor PacketGerm PacketReal DenseSampling
open scoped EuclideanGeometry TensorProduct Erdos104.PacketTensor ComplexConjugate

noncomputable section

universe u
variable {I A B H : Type u}

/-- Ordinary complex coordinate of a real point. -/
abbrev zEu : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- Both split coordinates; `false` denotes `z` and `true` denotes `conj z`. -/
abbrev splitScalar (z : ℂ) (b : Bool) : ℂ := cond b (conj z) z

abbrev dict {Γ : Type*} (a : I → Γ → H → ℝ²) (i : I) (g : Γ) (t : H × Bool) : ℂ :=
  splitScalar (zEu (a i g t.1)) t.2

abbrev zd (v : I → H → ℂ) (f : Filter I) (t : H × Bool) : f.Germ ℂ :=
  ((fun i => splitScalar (v i t.1) t.2) : f.Germ ℂ)

private theorem zd_stable (v : I → H → ℂ) (f : Filter I) (t : H × Bool) :
    conjugation f (zd v f t) = zd v f (t.1, !t.2) := by
  obtain ⟨t,b⟩ := t
  cases b
  · rfl
  · exact Germ.coe_eq.mpr (.of_forall fun i => star_star _)

private theorem zd_range (v : I → H → ℂ) (f : Filter I) (t : H × Bool) :
    conjugation f (zd v f t) ∈ Set.range (zd v f) := ⟨_,(zd_stable ..).symm⟩

/-- The actual slot in the witnessed germ field. -/
abbrev point (v : I → H → ℂ) (f : Filter I) (i : H) : f.Germ ℂ × f.Germ ℂ :=
  (zd v f (i,false),zd v f (i,true))

/-- The actual slot in its own coordinate field. -/
abbrev fieldPt {U : Ultrafilter I} {J : Type u} (V : Ultrafilter J)
    [Algebra (K U ℂ) (K V ℂ)] (v : J → H → ℂ) (i : H) :
    coordField (K U ℂ) (zd v V) × coordField (K U ℂ) (zd v V) :=
  (coord (K U ℂ) (zd v V) (i,false),coord (K U ℂ) (zd v V) (i,true))

section Model
variable {J : Type u} (U : Ultrafilter I) (V : Ultrafilter J) (π : J → I) (h : Tendsto π ↑V ↑U)
  (v : J → H → ℂ)

/-- Conjugation on the field of a whole list of split slots. -/
abbrev starSlots := coordConj V U π h (zd v V) (zd_range _ _)

/-- Coefficient compatibility. -/
theorem starSlots_commutes (a : K U ℂ) :
    letI := pullAlgebra (C := ℂ) π h
    starSlots U V π h v (algebraMap (K U ℂ) _ a) = algebraMap _ _ (conjugation (U : Filter I) a) := by
  let := pullAlgebra (C := ℂ) π h
  exact Subtype.ext (commutes π h a)

/-- This is a genuine involutive positive real form, not a formal split pairing. -/
theorem starSlots_positive (x y : model V U π h (zd v V)) :
    starSlots U V π h v x * x + starSlots U V π h v y * y = 0 → x = 0 ∧ y = 0 :=
  coord_hermitian V U π h (zd v V) (zd_range v V) x y

theorem paired_slots (t : H) :
    letI := pullAlgebra (C := ℂ) π h
    let p := fieldPt (U := U) V v t
    starSlots U V π h v p.1 = p.2 ∧ starSlots U V π h v p.2 = p.1 := by
  let := pullAlgebra (C := ℂ) π h
  exact ⟨Subtype.ext (zd_stable v V (t,false)), Subtype.ext (zd_stable v V (t,true))⟩

end Model

abbrev sqLen {C : Type*} [Field C] (a b : C × C) : C := (a.1-b.1)*(a.2-b.2)

/-- Genuine slots at one packet pair, written as split incidences. -/
structure Inc {C : Type*} [Field C] (a b q : H → C × C) (c : C × C) : Prop where
  injQ : Function.Injective q
  neAB : ∀ t, a t ≠ b t
  neAC : ∀ t, a t ≠ c
  neBC : ∀ t, b t ≠ c
  left_unit : ∀ t, sqLen (a t) (q t) = 1
  right_unit : ∀ t, sqLen (b t) (q t) = 1
  hub_unit : ∀ t, sqLen (q t) c = 1

/-- Finite source data at one pair of row and column labels. -/
structure EuInc (a b q : H → ℝ²) (c : ℝ²) : Prop where
  injQ : Function.Injective q
  neAB : ∀ t, a t ≠ b t
  neAC : ∀ t, a t ≠ c
  neBC : ∀ t, b t ≠ c
  left_unit : ∀ t, dist (a t) (q t) = 1
  right_unit : ∀ t, dist (b t) (q t) = 1
  hub_unit : ∀ t, dist (q t) c = 1

private abbrev sitePt (f : Filter I) (p : I → ℝ²) : f.Germ ℂ × f.Germ ℂ :=
  (((fun i => zEu (p i)) : f.Germ ℂ), ((fun i => conj (zEu (p i))) : f.Germ ℂ))

private theorem sitePt_eq_iff (f : Filter I) (p q : I → ℝ²) :
    sitePt f p = sitePt f q ↔ ∀ᶠ i in f, p i = q i := by
  refine ⟨fun h => (Germ.coe_eq.mp (congrArg Prod.fst h)).mono (fun i e => zEu.injective e),?_⟩
  intro h
  exact Prod.ext (Germ.coe_eq.mpr (h.mono fun i e => congrArg zEu e))
    (Germ.coe_eq.mpr (h.mono fun i e => congrArg (fun r => conj (zEu r)) e))

private theorem sitePt_ne {f : Filter I} [f.NeBot] {p q : I → ℝ²} (hn : ∀ᶠ i in f, p i ≠ q i) :
    sitePt f p ≠ sitePt f q := fun he => (hn.and ((sitePt_eq_iff ..).mp he)).exists.elim
      fun _i hi => hi.1 hi.2

private theorem sitePt_dist {f : Ultrafilter I} {p q : I → ℝ²} (h : ∀ᶠ i in f, dist (p i) (q i) = 1) :
    sqLen (sitePt f p) (sitePt f q) = 1 := by
  apply Germ.coe_eq.mpr
  filter_upwards [h] with i hi
  change (zEu (p i) - zEu (q i)) * (conj (zEu (p i)) - conj (zEu (q i))) = 1
  rw [← map_sub conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← dist_eq_norm, zEu.dist_map, hi]
  norm_num

theorem inc_ultra (f : Ultrafilter I) (a b q : I → H → ℝ²) (c : I → ℝ²)
    (h : ∀ᶠ i in f, EuInc (a i) (b i) (q i) (c i)) : Inc
      (fun t => sitePt f (a · t)) (fun t => sitePt f (b · t)) (fun t => sitePt f (q · t)) (sitePt f c) := by
  refine ⟨?_,fun t => sitePt_ne (h.mono fun i hi => hi.neAB t),
    fun t => sitePt_ne (h.mono fun i hi => hi.neAC t),fun t => sitePt_ne (h.mono fun i hi => hi.neBC t),
    fun t => sitePt_dist (h.mono fun i hi => hi.left_unit t),
    fun t => sitePt_dist (h.mono fun i hi => hi.right_unit t),
    fun t => sitePt_dist (h.mono fun i hi => hi.hub_unit t)⟩
  intro i j e
  obtain ⟨x,hx,hq⟩ := (h.and ((sitePt_eq_iff ..).mp e)).exists
  exact hx.injQ hq

/-- Distinctness of matched actual displacements is preserved separately from `inc_ultra`. -/
theorem shift_ultra (f : Ultrafilter I) (a b : I → H → ℝ²)
    (h : ∀ᶠ i in f, Function.Injective (fun t => b i t - a i t)) :
    Function.Injective (fun t => sitePt f (b · t) - sitePt f (a · t)) := by
  intro i j e
  have eq : ∀ᶠ k in f, b k i - a k i = b k j - a k j := by
    have hh : ∀ᶠ k in f, zEu (b k i) - zEu (a k i) = zEu (b k j) - zEu (a k j) :=
      Germ.coe_eq.mp (congrArg Prod.fst e)
    simpa only [← map_sub, zEu.injective.eq_iff] using hh
  obtain ⟨k,hk,he⟩ := (h.and eq).exists
  exact hk he


/-- The coordinates used in the coefficient-field and sample constructions. -/
abbrev atRow (a : I → A → H → ℝ²) (j : Joint I A B) (t : H) := zEu (a j.1 j.2.1 t)
abbrev atCol (b : I → B → H → ℝ²) (j : Joint I A B) (t : H) := zEu (b j.1 j.2.2 t)

variable {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset (A × B)}
  {hN : ∀ᶠ i in U, 0 < N i}

/-- A rich *real* curve alternative in the specified slot. -/
def Heavy (U : Ultrafilter I) (N : I → ℕ) (w : I → Finset (A × B)) (p : Joint I A B → ℂ) : Prop :=
  ∃ D d : ℕ, ∀ᶠ i in U, ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
    N i ≤ d * ((w i).filter (fun m => MvPolynomial.eval ![(p (i,m)).re,(p (i,m)).im] P = 0)).card

/-- A positive-density atom in the specified actual slot. -/
def Atom (U : Ultrafilter I) (N : I → ℕ) (w : I → Finset (A × B)) (p : Joint I A B → ℂ) : Prop :=
  ∃ d : ℕ, ∀ᶠ i in U, ∃ c : ℂ, N i ≤ d * ((w i).filter fun m => p (i,m) = c).card

/-- No heavy real curve implies algebraic independence in the actual coordinate field. -/
theorem dominant_or_heavy (T : Samples U N w hN) (p : Joint I A B → H → ℂ) (t : H) :
    letI := sampleAlg (C := ℂ) T
    let a := fieldPt (U := U) T.val p t
    AlgebraicIndependent (K U ℂ) ![a.1,a.2] ∨ Heavy U N w (p · t) := by
  let := sampleAlg (C := ℂ) T
  by_cases h : Heavy U N w (p · t)
  · exact .inr h
  left
  have hd := not_not.mp (mt (PacketCurve.heavy_curve T.property (p · t)) h)
  apply AlgebraicIndependent.of_comp (coordField (K U ℂ) (zd p T.val)).val
  convert! hd using 1
  ext i; fin_cases i <;> rfl

/-- An algebraic scalar in a row or column coordinate field instead gives an actual atom. -/
theorem transc_or_atom (T : Samples U N w hN) (p : Joint I A B → H → ℂ) (t : H) :
    letI := sampleAlg (C := ℂ) T
    let a := fieldPt (U := U) T.val p t
    Transcendental (K U ℂ) a.1 ∨ Atom U N w (p · t) := by
  let := sampleAlg (C := ℂ) T
  by_cases h : Atom U N w (p · t)
  · exact .inr h
  left; intro he
  apply h <| PacketCurve.heavy_scalar T.property (p · t) ?_
  exact IsAlgebraic.algHom ((coordField (K U ℂ) (zd p T.val)).val) he

/-- All evidence needed in the independent-product argument, obtained on one joint sample.
The common host and lens sites live directly in the selected germ field. -/
structure Chosen (U : Ultrafilter I) (N : I → ℕ) (w : I → Finset (A × B))
    (hN : ∀ᶠ i in U, 0 < N i) (a : I → A → H → ℝ²) (b : I → B → H → ℝ²) where
  T : Samples U N w hN
  tests : letI := sampleAlg (C := ℂ) T
          PolynomialTests (K U ℂ) (zd (atRow (B := B) a) (T.val : Filter (Joint I A B))) (zd (atCol (A := A) b) (T.val : Filter (Joint I A B)))
  q : H → K T.val ℂ × K T.val ℂ
  c : K T.val ℂ × K T.val ℂ
  inc : Inc (point (atRow (B := B) a) (T.val : Filter (Joint I A B))) (point (atCol (A := A) b) (T.val : Filter (Joint I A B))) q c
  clean : (∀ᶠ i in U, ∀ m ∈ w i, Function.Injective (fun t => b i m.2 t - a i m.1 t)) →
    Function.Injective (fun t => point (atCol (A := A) b) (T.val : Filter (Joint I A B)) t - point (atRow (B := B) a) (T.val : Filter (Joint I A B)) t)

/-- Self-contained extraction of a real and linearly-disjoint field model from a dense
packet graph, preserving all within-packet incidences on the original witnesses. -/
theorem exists_chosen [Finite H] (X : I → Finset A) (Y : I → Finset B)
    (a : I → A → H → ℝ²) (b : I → B → H → ℝ²)
    (hXY : ∀ᶠ i in U, (X i).card*(Y i).card ≤ N i) (hw : ∀ᶠ i in U, w i ⊆ X i ×ˢ Y i)
    (hden : Dense U N w univ)
    (hinc : ∀ᶠ i in U, ∀ m ∈ w i, ∃ q c, EuInc (a i m.1) (b i m.2) q c) :
    Nonempty (Chosen U N w hN a b) := by
  obtain ⟨T,hT,hwT⟩ := generic_product (hN := hN) (dict a) X Y hXY hw hden (dict b)
  let a' (j : Joint I A B) := a j.1 j.2.1
  let b' (j : Joint I A B) := b j.1 j.2.2
  have he : ∀ᶠ j : Joint I A B in T.val, ∃ q c, EuInc (a' j) (b' j) q c := by
    filter_upwards [(tendsto_fst T.property).eventually hinc,hwT] with j hj hm using hj _ hm
  obtain ⟨q,hq⟩ := he.choice
  obtain ⟨c,hc⟩ := hq.choice
  let Q : H → K T.val ℂ × K T.val ℂ := fun t => sitePt (T.val : Filter (Joint I A B)) (q · t)
  let C : K T.val ℂ × K T.val ℂ := sitePt (T.val : Filter (Joint I A B)) c
  refine ⟨{T := T, tests := hT, q := Q, c := C, inc := ?_, clean := ?_}⟩
  · exact inc_ultra T.val a' b' q c hc
  · intro hh
    apply shift_ultra T.val a' b'
    filter_upwards [(tendsto_fst T.property).eventually hh,hwT] with j hj hm using hj _ hm

end
end Erdos104.PacketInput
