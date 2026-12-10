import Submission.MarginalLine104
import Submission.LDLensDisc22
import Submission.PairedFlags104

/-! # The static paired-curve alternative on a single sampled field

In the actual six-incidence paired diagram, pairwise linear disjointness of the three
role fields and one supported endpoint imply either three bounded-rank roles or a
common line on the two endpoints. Neither a Galois hypothesis on the ambient field
nor a reality involution is necessary. The distinction between the two sites is used.
-/
namespace Erdos104.PairedRank
open IntermediateField
universe u
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

private theorem based_mono {A M : IntermediateField k E} (le : A ≤ M) {p : Pt E}
    (h : Based A p) : Based M p := ⟨le h.1,le h.2⟩

private theorem based_self (p : Pt E) : Based (ptField k p) p :=
  ⟨subset_adjoin _ _ (Set.mem_range_self (0 : Fin 2)), subset_adjoin _ _ (Set.mem_range_self (1 : Fin 2))⟩

private theorem ptField_le {A : IntermediateField k E} {p : Pt E} (h : Based A p) : ptField k p ≤ A := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i; exact h.1; exact h.2

private theorem const_of_alg [IsAlgClosed k] {x : E} (hx : IsAlgebraic k x) : ∃ t : k, algebraMap k E t = x := by
  have he := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k E)
  exact IntermediateField.mem_bot.mp (he ▸ mem_algebraicClosure_iff.mpr hx)

private theorem point_ne {A M : IntermediateField k E} (am : A.LinearDisjoint M) {a c : Pt E}
    (ha : Based A a) (hc : Based M c) (ht : Transcendental k a.1) : a ≠ c := by
  intro h
  have hmem : a.1 ∈ M := h ▸ hc.1
  exact transcendental_of_linearDisjoint am ha.1 ht (isAlgebraic_algebraMap (A := E) (⟨_,hmem⟩ : M))

private theorem dominant_ptIn {F : IntermediateField k E} {p : Pt E} (hp : Based F p) (h : Dominant k p) :
    AlgebraicIndependent k (coords (ptIn F hp)) := by
  apply AlgebraicIndependent.of_comp F.val
  convert! h using 1
  funext i; fin_cases i <;> rfl

variable [IsAlgClosed k] [CharZero k]

private theorem two_flags (m : Twin E) {A M : IntermediateField k E} [FinTrdeg k A]
    (am : A.LinearDisjoint M) (ha : Based A m.a) (hc : Based M m.c) (hd : Based M m.d)
    (ta : Transcendental k m.a.1) (gc : Dominant k m.c) (gd : Dominant k m.d) :
    Flags k m.b (rflPt (m.c+m.d) m.b) := by
  have ta' : Transcendental k (ptIn A ha).1 := (transcendental_algebraMap_iff (algebraMap A E).injective).mp ta
  exact m.flags_b_of_nonsquare (A ⊔ M) (based_mono le_sup_left ha) (based_mono le_sup_right hc)
    (based_mono le_sup_right hd)
    (LDLensDisc.not_square A M am _ _ ta' (dominant_ptIn hc gc))
    (LDLensDisc.not_square A M am _ _ ta' (dominant_ptIn hd gd))

/-- For a nonconstant independent origin, a reflection with constant first coordinate
must have constant second coordinate too. No conjugacy hypothesis is needed here. -/
private theorem const_snd {A M : IntermediateField k E} (am : A.LinearDisjoint M) {a s : Pt E}
    (ha : Based A a) (hs : Based M s) (ta : Transcendental k a.1) (na : ¬ Dominant k a)
    (fa : Flags k a (rflPt s a)) {z : k} (hz : algebraMap k E z = s.1) : ∃ w : k, algebraMap k E w = s.2 := by
  let : CharZero E := Algebra.charZero_of_charZero k E
  have tsz : IsAlgebraic k s.1 := hz ▸ isAlgebraic_algebraMap z
  have htr : Transcendental k (rflPt s a).1 := by
    change ¬ IsAlgebraic k (s.1-a.1)
    intro h
    exact ta (by simpa only [sub_sub_cancel] using tsz.sub h)
  obtain ⟨v,_,dv⟩ := unary_slope htr (fa.dependent na)
  apply const_of_alg
  by_contra ht
  obtain ⟨D,hD⟩ := FiberDeriv.exists_derivation_eq_one A (transcendental_of_linearDisjoint am.symm hs.2 ht)
  have H := dv (D.restrictScalars k)
  have zero (x : E) (hx : x ∈ A) : D x = 0 := D.map_algebraMap (⟨x,hx⟩ : A)
  have hx : s.1 ∈ A := hz ▸ A.algebraMap_mem z
  simp only [rflPt,Derivation.restrictScalars_apply,map_sub,hD,zero _ ha.1,zero _ ha.2,zero _ hx,
    sub_zero,mul_zero,one_ne_zero] at H

/-- Exact affine line outcome in split coordinates, with coefficients in the base
field and with the same equation on both first-role points. -/
def CommonLine (k : Type*) [Field k] [Algebra k E] (a b : Pt E) : Prop :=
  ∃ l t : k, a.2 = algebraMap k E l * a.1 + algebraMap k E t ∧
    b.2 = algebraMap k E l * b.1 + algebraMap k E t

/-- Paired trichotomy: in one sampler, `b` is constrained; in addition either `c` is
constrained (three supports on the first site), `d` is constrained (three on its
companion), or the same split-affine equation holds at `a` and `b`. No independent
three-dimensional product or separate sampler choices occur. -/
theorem Twin.alternative (m : Twin E) {A B M : IntermediateField k E}
    (ab : A.LinearDisjoint B) (am : A.LinearDisjoint M) (bm : B.LinearDisjoint M)
    (ha : Based A m.a) (hb : Based B m.b) (hc : Based M m.c) (hd : Based M m.d)
    (ta : Transcendental k m.a.1) (tb : Transcendental k m.b.1) (na : ¬ Dominant k m.a) :
    ¬ Dominant k m.b ∧ (¬ Dominant k m.c ∨ ¬ Dominant k m.d ∨ CommonLine k m.a m.b) := by
  have nb := m.dependent_b bm hb hc hd na
  refine ⟨nb,?_⟩
  by_cases gc : Dominant k m.c
  · by_cases gd : Dominant k m.d
    · right; right
      have finitePt (p : Pt E) : Algebra.EssFiniteType k (ptField k p) :=
        essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range _))
      let : Algebra.EssFiniteType k (ptField k m.a) := finitePt _
      let : Algebra.EssFiniteType k (ptField k m.b) := finitePt _
      have fb := two_flags m (am.of_le_left (ptField_le ha)) (based_self _) hc hd ta gc gd
      let m' : Twin E := ⟨m.b,m.a,m.c,m.d,m.q,m.r,m.qr,m.ab.symm,
        point_ne bm hb hc tb,point_ne bm hb hd tb,m.bq,m.aq,m.cq,m.br,m.ar,m.dr⟩
      have fa : Flags k m.a (rflPt (m.c+m.d) m.a) :=
        two_flags m' (bm.of_le_left (ptField_le hb)) (based_self _) hc hd tb gc gd
      have hs : Based M (m.c + m.d) := ⟨M.add_mem hc.1 hd.1,M.add_mem hc.2 hd.2⟩
      by_cases ts : Transcendental k (m.c + m.d).1
      · exact same_line_of_moving_reflection am bm ha hb hs ta tb ts na nb fa fb
      · obtain ⟨z,hz⟩ := const_of_alg (not_not.mp ts)
        obtain ⟨w,hw⟩ := const_snd am ha hs ta na fa hz
        exact (m.dependent_c_of_const_sum ab am.symm ha hb hc ta nb z w hz hw gc).elim
    · exact .inr (.inl gd)
  · exact .inl gc

end Erdos104.PairedRank
