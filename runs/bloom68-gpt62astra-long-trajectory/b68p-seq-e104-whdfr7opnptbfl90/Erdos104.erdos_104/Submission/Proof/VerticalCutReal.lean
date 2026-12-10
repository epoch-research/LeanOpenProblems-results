import Submission.Proof.VerticalCutAtlas

/-! A retained real component is absolutely irreducible. A complex factor
of lower degree has a nonzero real or imaginary coefficient polynomial
of lower degree; finite-witness real Bézout forbids it from vanishing on
an infinite subset. Components with only isolated real points do not need
this assertion and are not passed off as real arcs. -/
namespace Research104.VerticalCut
noncomputable section
open MvPolynomial Finset Set
open scoped Classical
abbrev CP := MvPolynomial (Fin 2) ℂ
abbrev complexify : PP →+* CP := map Complex.ofRealHom
private def part (l : ℂ →+ ℝ) (f : CP) : PP := AddMonoidAlgebra.map l f
private theorem part_deg (l : ℂ →+ ℝ) (f : CP) : (part l f).totalDegree≤f.totalDegree := by
  apply Finset.sup_le; intro m hm; apply le_totalDegree; contrapose! hm; simp only [mem_support_iff,not_not,part,coeff_addMonoidAlgebraMap] at hm ⊢; simp [hm]
private theorem split_sum (f : CP) : complexify (part Complex.reAddGroupHom f)+ C Complex.I*complexify (part Complex.imAddGroupHom f)=f := by
  ext m; simp only [coeff_add,coeff_C_mul,complexify,coeff_map,part,coeff_addMonoidAlgebraMap]; apply Complex.ext <;> simp
private theorem complex_degree (q : PP) : (complexify q).totalDegree=q.totalDegree := by
  unfold totalDegree; rw [support_map_of_injective _ Complex.ofReal_injective]
private theorem part_zero (f : CP) (x : XY) (h : eval (Complex.ofRealHom ∘ x) f=0) :
    eval x (part Complex.reAddGroupHom f)=0 ∧ eval x (part Complex.imAddGroupHom f)=0 := by
  rw [←split_sum f,map_add,map_mul,eval_C,←map_eval,←map_eval] at h
  exact ⟨by simpa using congrArg Complex.re h,by simpa using congrArg Complex.im h⟩

theorem absolute {q : PP} (ir : Irreducible q) {S : Set ℂ} (inf : S.Infinite) (zero : ∀ x∈S,eval (xy x) q=0) : Irreducible (complexify q) := by
  have base := inf.nonempty; obtain ⟨x,hx⟩ := base
  have proper : ¬IsUnit (complexify q) := fun unit ↦ (unit.map (eval (Complex.ofRealHom ∘ xy x))).ne_zero (by rw [←map_eval,zero _ hx,map_zero])
  have nz : complexify q≠0 := (map_ne_zero_iff _ (map_injective _ Complex.ofReal_injective)).mpr ir.ne_zero
  refine ⟨proper,?_⟩; intro f g eq; by_contra! both
  have non := mul_ne_zero_iff.mp (eq ▸ nz)
  have positive {p : CP} (np : p≠0) (unit : ¬IsUnit p) : 0<p.totalDegree := by
    by_contra! h; have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h); apply unit
    have nn : p.coeff 0≠0 := fun z ↦ np (e.trans (by rw [z,map_zero])); rw [e]; exact (isUnit_iff_ne_zero.mpr nn).map C
  have degree := congrArg totalDegree eq; rw [complex_degree,totalDegree_mul_of_isDomain non.1 non.2] at degree
  let locus (p : CP) := {z : ℂ | z∈S ∧ eval (Complex.ofRealHom ∘ xy z) p=0}
  have small (p : CP) (np : p≠0) (lt : p.totalDegree<q.totalDegree) : (locus p).Finite := by
    have one : ∃ a : PP, a≠0 ∧ a.totalDegree<q.totalDegree ∧ ∀ x∈locus p,eval (xy x) a=0 := by
      by_cases e : part Complex.reAddGroupHom p=0
      · have ne : part Complex.imAddGroupHom p≠0 := fun z ↦ np (by simpa [e,z] using (split_sum p).symm)
        exact ⟨_,ne,(part_deg _ _).trans_lt lt,fun z hz ↦ (part_zero _ _ hz.2).2⟩
      · exact ⟨_,e,(part_deg _ _).trans_lt lt,fun z hz ↦ (part_zero _ _ hz.2).1⟩
    obtain ⟨a,na,de,read⟩ := one
    have nd : ¬q∣a := by rintro ⟨r,e⟩; have n : r≠0 := fun z ↦ na (by rw [e,z,mul_zero]); rw [e,totalDegree_mul_of_isDomain ir.ne_zero n] at de; omega
    by_contra! hi; obtain ⟨U,su,sz⟩ := hi.exists_subset_card_eq (2*q.totalDegree*a.totalDegree+1)
    have b := Bezout.degree ir nd (fun u : U ↦ xy u.val) (fun u v h ↦ Subtype.ext (Complex.ext (congrFun h 0) (congrFun h 1))) (fun u ↦ ⟨zero _ (su u.property).1,read _ (su u.property)⟩)
    simp only [Fintype.card_coe,sz] at b; omega
  have a := positive non.1 both.1; have b := positive non.2 both.2
  apply inf; apply ((small f non.1 (by omega)).union (small g non.2 (by omega))).subset
  intro z hz; have h : eval (Complex.ofRealHom ∘ xy z) (complexify q)=0 := by rw [←map_eval,zero _ hz,map_zero]
  rw [eq,map_mul] at h; exact (mul_eq_zero.mp h).elim (fun e ↦ Or.inl ⟨hz,e⟩) (fun e ↦ Or.inr ⟨hz,e⟩)

namespace BaseData
variable {T : MesoPack.Table} {D t : ℕ} {C : Chart T D} (F : BaseData C t) (G : F.Atlas)
theorem window_absolute (j : F.Index G) : Irreducible (complexify j.1.val) := by
  let S := (F.basePoint G j) '' F.segment G j
  have inj : Function.Injective (F.basePoint G j) := fun a b h ↦ congrArg Prod.fst (((F.face_read G j a).symm.trans (congrArg (faces _) h)).trans (F.face_read G j b))
  have inf : S.Infinite := Set.Infinite.image inj.injOn ((Set.Ioo_infinite ((G j.1).order j.2)).mono Ioo_subset_Icc_self)
  exact absolute (comp_ir j.1.property) inf (fun _ ⟨s,hs,e⟩ ↦ e ▸ (F.base_regular G j hs).1)
end BaseData
end
end Research104.VerticalCut
