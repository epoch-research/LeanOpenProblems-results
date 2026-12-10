import Submission.LDIndep22
import Submission.SplitMotion104

/-! # Rank constraints for a pair of actual twin sites

Two sites `q,r` through the same `a,b` have `q+r=a+b`. A third primary `c` through
`q` has a partner `d` through `r`. On the independent pair marginals, an equation on
`a` forces an equation on `b`. In the constant-`c+d` case this forces an equation on
`c` as well. The argument uses no *joint* independence assertion on the three roles.
-/
namespace Erdos104.PairedRank
open IntermediateField Polynomial
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- A finite tuple dominating an independent tuple of the same arity via an algebraic
extension is itself algebraically independent. -/
theorem independent_of_algebraic_adjoin {ι : Type*} [Finite ι] {x y : ι → E}
    (hx : AlgebraicIndependent k x)
    (h : ∀ i, IsAlgebraic (adjoin k (Set.range y)) (x i)) : AlgebraicIndependent k y := by
  let B := adjoin k (Set.range y)
  let H := algebraicClosure B E
  let : Algebra k H := ((algebraMap B H).comp (algebraMap k B)).toAlgebra
  let : IsScalarTower k B H := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower k H E := IsScalarTower.of_algebraMap_eq fun c ↦
    IsScalarTower.algebraMap_apply k B E c
  let y' (i : ι) : B := ⟨_,subset_adjoin _ _ (Set.mem_range_self i)⟩
  let x' (i : ι) : H := ⟨_,mem_algebraicClosure_iff.mpr (h i)⟩
  have hin : AlgebraicIndependent k x' := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k H E) hx
  let : FaithfulSMul B H := (faithfulSMul_iff_algebraMap_injective B H).2 (algebraMap B H).injective
  let : Algebra.IsAlgebraic B H := algebraicClosure.isAlgebraic B E
  have eq : Algebra.trdeg k H = Algebra.trdeg k B := by
    rw [← trdeg_add_eq k B (A := H), trdeg_eq_zero (R := B), add_zero]
  let B' := adjoin k (Set.range y')
  have he : B' = ⊤ := by
    apply IntermediateField.map_injective B.val
    change (adjoin k _).map _ = _
    rw [adjoin_map, ← Set.range_comp]
    change B = _
    ext z
    constructor
    · intro hz; exact ⟨⟨z,hz⟩,IntermediateField.mem_top,rfl⟩
    · rintro ⟨w,-,rfl⟩; exact w.property
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y')) B := ⟨fun u ↦ by
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    have hmem : u ∈ B' := he ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (A := B) (⟨u,hmem⟩ : B')⟩
  have hy := (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k y'
    (eq ▸ hin.lift_cardinalMk_le_trdeg)).1
  exact hy.map' (f := B.val) B.val.injective

abbrev Pt (E : Type*) := E × E
abbrev UnitHit (p q : Pt E) := SplitMotion.sqLen p q = 1

def Based (A : IntermediateField k E) (p : Pt E) : Prop := p.1 ∈ A ∧ p.2 ∈ A

def AlgPoint (k : Type*) [Field k] [Algebra k E] (p : Pt E) : Prop :=
  IsAlgebraic k p.1 ∧ IsAlgebraic k p.2

/-- Both coordinates of a site common to two distinct algebraic split primaries are
algebraic. Works in arbitrary characteristic, and on a diameter as well. -/
theorem lens_algebraic {a b q : Pt E} (ha : AlgPoint k a) (hb : AlgPoint k b)
    (hne : a ≠ b) (e₁ : UnitHit a q) (e₂ : UnitHit b q) : AlgPoint k q := by
  change (a.1-q.1)*(a.2-q.2) = 1 at e₁
  change (b.1-q.1)*(b.2-q.2) = 1 at e₂
  have root : (a.2-b.2)*(q.1-a.1)*(q.1-b.1) = b.1-a.1 := by
    linear_combination (b.1-q.1)*e₁ - (a.1-q.1)*e₂
  have hd : a.2-b.2 ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at root
    exact hne (Prod.ext ((sub_eq_zero.mp root.symm).symm) (sub_eq_zero.mp h))
  let M := algebraicClosure k E
  let u : M := ⟨a.1,mem_algebraicClosure_iff.mpr ha.1⟩
  let v : M := ⟨b.1,mem_algebraicClosure_iff.mpr hb.1⟩
  let c : M := ⟨(b.1-a.1)/(a.2-b.2),M.div_mem (mem_algebraicClosure_iff.mpr (hb.1.sub ha.1)) (mem_algebraicClosure_iff.mpr (ha.2.sub hb.2))⟩
  have po : IsAlgebraic M q.1 := by
    refine ⟨(X-C u)*(X-C v)-C c, ?_, ?_⟩
    · intro h
      have h₂ := congrArg (fun p : M[X] ↦ p.coeff 2) h
      simp [sub_mul, mul_sub] at h₂
    · simp only [map_sub, map_mul, aeval_X, aeval_C]
      change (q.1 - a.1)*(q.1-b.1) - (b.1-a.1)/(a.2-b.2) = 0
      apply sub_eq_zero.mpr
      rw [eq_div_iff hd]
      linear_combination root
  have hs := po.restrictScalars k
  have hw : q.2 = a.2 - (a.1-q.1)⁻¹ := by
    have hn := left_ne_zero_of_mul_eq_one e₁
    field_simp
    linear_combination -e₁
  exact ⟨hs,hw ▸ ha.2.sub ((ha.1.sub hs).inv)⟩

abbrev coords (p : Pt E) : Fin 2 → E := ![p.1, p.2]

abbrev Dominant (k : Type*) [Field k] [Algebra k E] (p : Pt E) := AlgebraicIndependent k (coords p)

theorem dominant_over {A B : IntermediateField k E} (disj : A.LinearDisjoint B)
    {p : Pt E} (hp : Based A p) (h : Dominant k p) : Dominant B p :=
  algebraicIndependent_of_linearDisjoint disj (fun i ↦ by fin_cases i; exact hp.1; exact hp.2) h

theorem based_alg {A : IntermediateField k E} {p : Pt E} (h : Based A p) : AlgPoint A p :=
  ⟨isAlgebraic_algebraMap (A := E) (⟨_,h.1⟩ : A),isAlgebraic_algebraMap (A := E) (⟨_,h.2⟩ : A)⟩

abbrev ptField (F : Type*) [Field F] [Algebra F E] (p : Pt E) := adjoin F (Set.range (coords p))

theorem alg_over_self (k : Type*) [Field k] [Algebra k E] (p : Pt E) : AlgPoint (ptField k p) p :=
  based_alg ⟨subset_adjoin _ _ (Set.mem_range_self (0 : Fin 2)),
    subset_adjoin _ _ (Set.mem_range_self (1 : Fin 2))⟩

theorem AlgPoint.overField {F : Type*} [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    {p : Pt E} (h : AlgPoint k p) : AlgPoint F p := ⟨h.1.tower_top F, h.2.tower_top F⟩

theorem dominant_of_alg {A : IntermediateField k E} {x y : Pt E} (hx : Dominant A x)
    (hxy : AlgPoint (ptField A y) x) : Dominant k y :=
  (independent_of_algebraic_adjoin hx (y := coords y)
    (fun i ↦ by fin_cases i; exact hxy.1; exact hxy.2)).restrictScalars (algebraMap k A).injective

/-- The split coordinates of the two sites and their true primaries. We only require
one of the endpoint labels, `a`, to be different from the other three. -/
structure Twin (E : Type*) [Field E] where
  a : Pt E
  b : Pt E
  c : Pt E
  d : Pt E
  q : Pt E
  r : Pt E
  qr : q ≠ r
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  aq : UnitHit a q
  bq : UnitHit b q
  cq : UnitHit c q
  ar : UnitHit a r
  br : UnitHit b r
  dr : UnitHit d r

namespace Twin
variable (m : Twin E)

theorem other_eq : m.r = SplitMotion.other m.a m.b m.q :=
  (SplitMotion.lens_cases m.ab m.aq m.bq m.ar m.br).resolve_left m.qr.symm

theorem sum_fst : m.q.1 + m.r.1 = m.a.1 + m.b.1 := by rw [m.other_eq]; simp [SplitMotion.other]
theorem sum_snd : m.q.2 + m.r.2 = m.a.2 + m.b.2 := by rw [m.other_eq]; simp [SplitMotion.other]

/-- A plane-dominant `b` on a column margin independent of the joint `(c,d)` field
would require a plane-dominant `a`. Only the B-column margin is used. -/
theorem dependent_b {B M : IntermediateField k E} (disj : B.LinearDisjoint M)
    (hb : Based B m.b) (hc : Based M m.c) (hd : Based M m.d) (ha : ¬ Dominant k m.a) :
    ¬ Dominant k m.b := by
  intro hbdom
  let F := ptField M m.a
  have aa : AlgPoint F m.a := alg_over_self M m.a
  have cq := lens_algebraic aa ((based_alg hc).overField (F := F)) m.ac m.aq m.cq
  have dr := lens_algebraic aa ((based_alg hd).overField (F := F)) m.ad m.ar m.dr
  have eb₁ : m.b.1 = m.q.1 + m.r.1 - m.a.1 := by linear_combination -m.sum_fst
  have eb₂ : m.b.2 = m.q.2 + m.r.2 - m.a.2 := by linear_combination -m.sum_snd
  have b_alg : AlgPoint F m.b := ⟨eb₁ ▸ (cq.1.add dr.1).sub aa.1,eb₂ ▸ (cq.2.add dr.2).sub aa.2⟩
  exact ha (dominant_of_alg (dominant_over disj hb hbdom) b_alg)

/-- If `c+d` is based at the constants, `c` belongs to two *different* circles over
the field algebraic over `A(b)`. Hence a column-dominant `c` would require a
dominant `b`. The `A,B` disjointness is used only to exclude the coincident-center
case; the `M,A` disjointness is used only for the rank comparison. -/
theorem dependent_c_of_const_sum {A B M : IntermediateField k E} (ab : A.LinearDisjoint B)
    (ma : M.LinearDisjoint A) (ha : Based A m.a) (hb : Based B m.b) (hc : Based M m.c)
    (hat : Transcendental k m.a.1) (hbd : ¬ Dominant k m.b)
    (z w : k) (hz : algebraMap k E z = m.c.1 + m.d.1) (hw : algebraMap k E w = m.c.2 + m.d.2) :
    ¬ Dominant k m.c := by
  intro hcdom
  let F := ptField A m.b
  have aa : AlgPoint F m.a := (based_alg ha).overField
  have bb : AlgPoint F m.b := alg_over_self A m.b
  have qa := lens_algebraic aa bb m.ab m.aq m.bq
  have ra := lens_algebraic aa bb m.ab m.ar m.br
  let p : Pt E := (algebraMap k E z - m.r.1, algebraMap k E w - m.r.2)
  have zp : IsAlgebraic F (algebraMap k E z) := ((isAlgebraic_algebraMap (A := E) z).tower_top A).tower_top F
  have wp : IsAlgebraic F (algebraMap k E w) := ((isAlgebraic_algebraMap (A := E) w).tower_top A).tower_top F
  have pa : AlgPoint F p := ⟨zp.sub ra.1,wp.sub ra.2⟩
  have ne : m.q ≠ p := by
    intro he
    have e : m.q.1 = algebraMap k E z - m.r.1 := congrArg Prod.fst he
    have e' : m.a.1 = algebraMap k E z - m.b.1 := by linear_combination -m.sum_fst + e
    exact transcendental_of_linearDisjoint ab ha.1 hat (e' ▸ (isAlgebraic_algebraMap (A := E)
      (⟨_,B.sub_mem (B.algebraMap_mem z) hb.1⟩ : B)))
  have e₁ : UnitHit m.q m.c := (SplitMotion.sqLen_comm m.q m.c).trans m.cq
  have e₂ : UnitHit p m.c := by
    change (algebraMap k E z - m.r.1 - m.c.1) * (algebraMap k E w - m.r.2 - m.c.2) = 1
    rw [hz,hw]
    have hdr : (m.d.1-m.r.1)*(m.d.2-m.r.2)=1 := m.dr
    linear_combination hdr
  exact hbd (dominant_of_alg (dominant_over ma hc hcdom) (lens_algebraic qa pa ne e₁ e₂))

/-- Complete constant-sum marginal obstruction, with no independence of the three
fields jointly and no pole-height or number-field assumptions. -/
theorem dependent_c_of_paired {A B M : IntermediateField k E} (ab : A.LinearDisjoint B)
    (bm : B.LinearDisjoint M) (ma : M.LinearDisjoint A) (ha : Based A m.a) (hb : Based B m.b)
    (hc : Based M m.c) (hd : Based M m.d) (hat : Transcendental k m.a.1) (had : ¬ Dominant k m.a)
    (z w : k) (hz : algebraMap k E z = m.c.1 + m.d.1) (hw : algebraMap k E w = m.c.2 + m.d.2) :
    ¬ Dominant k m.c :=
  m.dependent_c_of_const_sum ab ma ha hb hc hat (m.dependent_b bm hb hc hd had) z w hz hw

end Twin
end Erdos104.PairedRank
