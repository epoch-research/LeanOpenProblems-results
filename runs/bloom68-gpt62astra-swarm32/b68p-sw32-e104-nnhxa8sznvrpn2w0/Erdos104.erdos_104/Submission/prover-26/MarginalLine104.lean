import Submission.UnarySlope22
import Submission.LocusRank22

/-! # A moving reflection shared by independent curve marginals

For a pair on a curve, recover its intrinsic scalar slope over the point's own field.
Differentiate the reflection separately in the two margins; the two curves then have
the same intrinsic slope in independent fields, hence that slope is a constant. This
works inside a single field. It requires no curve normalization or specialization.
-/
namespace Erdos104.PairedRank
open IntermediateField
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

private theorem base_of_alg [IsAlgClosed k] {x : E} (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k E c = x := by
  have hm : x ∈ algebraicClosure k E := mem_algebraicClosure_iff.mpr hx
  have he : algebraicClosure k E = (⊥ : IntermediateField k E) :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  exact IntermediateField.mem_bot.mp (he ▸ hm)

private theorem based_field {p : Pt E} {A : IntermediateField k E} (h : Based A p) :
    ptField k p ≤ A := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i; exact h.1; exact h.2

private theorem trans_sub_of_indep {M A : IntermediateField k E} (disj : M.LinearDisjoint A)
    {s x : E} (hs : s ∈ M) (hx : x ∈ A) (ht : Transcendental k s) : Transcendental k (s-x) := by
  intro alg
  apply transcendental_of_linearDisjoint disj hs ht
  have t := (alg.tower_top A).add (isAlgebraic_algebraMap (A := E) (⟨x,hx⟩ : A))
  simpa only [IntermediateField.algebraMap_apply, sub_add_cancel] using t

private theorem zero_on_base {F : IntermediateField k E} (D : Derivation F E E) {x : E} (hx : x ∈ F) :
    D x = 0 := D.map_algebraMap (⟨x,hx⟩ : F)

variable [CharZero k] [IsAlgClosed k]

private theorem line_of_slope {A M : IntermediateField k E} (am : A.LinearDisjoint M)
    {p s : Pt E} (hp : Based A p) (hs : Based M s) (tx : Transcendental k p.1)
    (ts : Transcendental k s.1) (hd : ¬ Dominant k p) (hr : Flags k p (rflPt s p))
    {v : E} (hv : v ∈ M) (ds : ∀ D : Derivation k E E, D s.2 = v * D s.1) :
    ∃ l t : k, algebraMap k E l = v ∧ p.2 = v*p.1 + algebraMap k E t ∧
      s.2 = v*s.1 + 2*algebraMap k E t := by
  let : CharZero E := Algebra.charZero_of_charZero k E
  obtain ⟨u,hu,dp⟩ := unary_slope tx hd
  obtain ⟨w,_hw,dq⟩ := unary_slope (p := rflPt s p) (trans_sub_of_indep am.symm hs.1 hp.1 ts)
    (hr.dependent hd)
  have dif (D : Derivation k E E) : D s.2 - D p.2 = w*(D s.1 - D p.1) := by
    simpa only [rflPt,map_sub] using dq D
  have eq₁ : v = w := by
    obtain ⟨d,hs₁⟩ := FiberDeriv.exists_derivation_eq_one A (transcendental_of_linearDisjoint am.symm hs.1 ts)
    have H := dif (d.restrictScalars k)
    simpa only [ds,Derivation.restrictScalars_apply,hs₁, zero_on_base d hp.1,zero_on_base d hp.2,
      sub_zero,mul_one] using H
  have eq₂ : u = w := by
    obtain ⟨d,hp₁⟩ := FiberDeriv.exists_derivation_eq_one M (transcendental_of_linearDisjoint am hp.1 tx)
    have H := dif (d.restrictScalars k)
    simpa only [dp, Derivation.restrictScalars_apply, hp₁, zero_on_base d hs.1,zero_on_base d hs.2,
      zero_sub,mul_neg,mul_one, neg_inj] using H
  have uv : u=v := eq₂.trans eq₁.symm
  rw [uv] at hu dp
  have vA : v ∈ A := based_field hp hu
  obtain ⟨l,hl⟩ := (IntermediateField.mem_bot.mp (am.inf_eq_bot ▸ (mem_inf.mpr ⟨vA,hv⟩)))
  have alg : IsAlgebraic k (p.2-v*p.1) := by
    by_contra ht
    obtain ⟨d,hd₁⟩ := FiberDeriv.exists_derivation_eq_one k ht
    have zv : d v = 0 := hl ▸ d.map_algebraMap l
    rw [map_sub, d.leibniz, smul_eq_mul, smul_eq_mul, zv, dp] at hd₁
    simp at hd₁
  obtain ⟨t,ht⟩ := base_of_alg alg
  have pe : p.2 = algebraMap k E l * p.1 + algebraMap k E t := by rw [ht,hl]; ring
  have qe := hr.line pe
  change s.2-p.2 = algebraMap k E l * (s.1-p.1) + algebraMap k E t at qe
  rw [hl] at pe qe
  exact ⟨l,t,hl,pe,by linear_combination qe + pe⟩

/-- Two independent marginals with the same moving reflection parameter have an
identical line *over k*. The fields need not be jointly independent; neither `A`
nor `B` is even required to be disjoint from the other. -/
theorem same_line_of_moving_reflection {A B M : IntermediateField k E}
    (am : A.LinearDisjoint M) (bm : B.LinearDisjoint M) {a b s : Pt E}
    (ha : Based A a) (hb : Based B b) (hs : Based M s) (ta : Transcendental k a.1)
    (tb : Transcendental k b.1) (ts : Transcendental k s.1)
    (na : ¬ Dominant k a) (nb : ¬ Dominant k b) (fa : Flags k a (rflPt s a))
    (fb : Flags k b (rflPt s b)) : ∃ l t : k,
      a.2 = algebraMap k E l * a.1 + algebraMap k E t ∧ b.2 = algebraMap k E l * b.1 + algebraMap k E t := by
  let : CharZero E := Algebra.charZero_of_charZero k E
  have ns := not_dom_of_sub am.symm ha hs (fa.dependent na)
  obtain ⟨v,hv,dv⟩ := unary_slope ts ns
  have hm : v ∈ M := based_field hs hv
  obtain ⟨l,t,hl,pe,se⟩ := line_of_slope am ha hs ta ts na fa hm dv
  obtain ⟨_,t',_,pe',se'⟩ := line_of_slope bm hb hs tb ts nb fb hm dv
  refine ⟨l,t,?_,?_⟩
  · simpa only [hl] using pe
  rw [hl,pe']
  congr 1
  linear_combination (se - se') / 2

end Erdos104.PairedRank
