import Mathlib

/-! If two distinct hidden pins each admit a unit star on the same supported
site and the same second site, then the second site's two split coordinates
cannot be algebraically independent over the pins and the support coefficients.
No reality, algebraic-closedness or separability hypotheses are needed. -/

namespace Erdos104.SupportAmbField

abbrev Pt (k : Type*) := k × k

noncomputable def val {k L : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
    (F : MvPolynomial (Fin 2) k) (a : Pt L) := MvPolynomial.aeval ![a.1,a.2] F

def unit {L : Type*} [Field L] (q a : Pt L) : Prop := (q.1-a.1)*(q.2-a.2)=1

def lift {k L : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] (b : Pt k) : Pt L :=
  (algebraMap k L b.1,algebraMap k L b.2)

private theorem unit_symm {L : Type*} [Field L] {q a : Pt L} (h : unit q a) : unit a q := by
  unfold unit at *; linear_combination h

private def Over {k L : Type*} [Field k] [Field L] [Algebra k L] (p : Pt L) : Prop :=
  p.1 ∈ algebraicClosure k L ∧ p.2 ∈ algebraicClosure k L

private theorem lift_over {k L : Type*} [Field k] [Field L] [Algebra k L] (p : Pt k) :
    Over (k := k) (lift (L := L) p) := ⟨(algebraicClosure k L).algebraMap_mem _,
                                         (algebraicClosure k L).algebraMap_mem _⟩

private theorem meet_over {k L : Type*} [Field k] [Field L] [Algebra k L] {a b q : Pt L}
    (hab : a ≠ b) (ha : Over (k := k) a) (hb : Over (k := k) b)
    (hqa : unit q a) (hqb : unit q b) : Over (k := k) q := by
  let A := algebraicClosure k L
  let U : A := ⟨b.1 - a.1, A.sub_mem hb.1 ha.1⟩
  let V : A := ⟨b.2 - a.2, A.sub_mem hb.2 ha.2⟩
  let s := q.1-a.1
  let t := q.2-a.2
  have hst : s*t=1 := hqa
  have hlin : (V:L)*s+(U:L)*t=(U:L)*(V:L) := by
    unfold unit at hqa hqb
    dsimp [V,U,s,t]
    linear_combination hqa - hqb
  have hV : V ≠ 0 := by
    intro hz
    have hz' : (V:L)=0 := congrArg Subtype.val hz
    rw [hz', zero_mul, zero_add, mul_zero] at hlin
    have hU := (mul_eq_zero.mp hlin).resolve_right (right_ne_zero_of_mul_eq_one hst)
    exact hab (Prod.ext (sub_eq_zero.mp hU).symm (sub_eq_zero.mp hz').symm)
  have hsa : IsAlgebraic A s := by
    let P := Polynomial.C V * Polynomial.X ^ 2 + Polynomial.C (-(U*V)) * Polynomial.X + Polynomial.C U
    have hd : P.degree = 2 := Polynomial.degree_quadratic hV
    refine ⟨P, fun h => by simp [h] at hd, ?_⟩
    simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change (V:L)*s^2+(-((U:L)*V))*s+(U:L)=0
    linear_combination s*hlin - (U:L)*hst
  have hs : s ∈ A := mem_algebraicClosure_iff.mpr (hsa.restrictScalars k)
  have ht : t ∈ A := (inv_eq_of_mul_eq_one_right hst) ▸ A.inv_mem hs
  exact ⟨by simpa only [s,sub_add_cancel] using A.add_mem hs ha.1,
         by simpa only [t,sub_add_cancel] using A.add_mem ht ha.2⟩

private theorem range_pair {L : Type*} (a : Pt L) :
    Set.range ![a.1,a.2] = {a.1,a.2} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  · rintro (rfl|h)
    · exact ⟨0,rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨1,rfl⟩

private theorem dep_over_dep {k L : Type*} [Field k] [Field L] [Algebra k L] (a c : Pt L)
    (hA : ¬ AlgebraicIndependent k ![a.1,a.2])
    (hc : Over (k := IntermediateField.adjoin k (Set.range ![a.1,a.2])) c) :
    ¬ AlgebraicIndependent k ![c.1,c.2] := by
  intro ind
  let M := AlgebraicIndependent.matroid k L
  let A := Set.range ![a.1,a.2]
  let C := Set.range ![c.1,c.2]
  have h0 : M.Indep C := ind.to_subtype_range
  have hcl : C ⊆ M.closure A := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro x ⟨i,rfl⟩
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    apply mem_algebraicClosure_iff.mp
    fin_cases i
    · exact hc.1
    · exact hc.2
  have hne : c.1 ≠ c.2 := ind.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have hC : C.encard = 2 := by dsimp only [C]; exact (congrArg Set.encard (range_pair c)).trans (Set.encard_pair hne)
  have hlow := h0.encard_le_eRk_of_subset hcl
  rw [M.eRk_closure_eq, hC] at hlow
  have hhigh : A.encard ≤ 2 := by
    dsimp only [A]
    rw [range_pair]
    simpa only [Set.encard_singleton, one_add_one_eq_two] using Set.encard_insert_le ({a.2} : Set L) a.1
  have hneA : a.1 ≠ a.2 := by
    intro h
    have hbad := hlow.trans (M.eRk_le_encard A)
    simp [A,h] at hbad
  have hindA := (Matroid.indep_iff_eRk_eq_encard_of_finite (M := M) (Set.finite_range ![a.1,a.2])).mpr
    (le_antisymm (M.eRk_le_encard A) (hhigh.trans hlow))
  apply hA
  apply AlgebraicIndependent.of_subtype_range _ hindA
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem dep_of_pair_stars {k L : Type*} [Field k] [Field L] [Algebra k L]
    (F : MvPolynomial (Fin 2) k) (hF : F ≠ 0) (b x : Pt k) (hbx : b ≠ x)
    (a c q r : Pt L) (ha : val F a = 0) (hab : a ≠ lift b) (hax : a ≠ lift x)
    (hqb : unit q (lift b)) (hqx : unit r (lift x)) (hqa : unit q a) (hra : unit r a)
    (hqc : unit q c) (hrc : unit r c) : ¬ AlgebraicIndependent k ![c.1,c.2] := by
  by_cases hqr : q = r
  · subst r
    have bl : lift (L := L) b ≠ lift x := by
      intro h
      exact hbx (Prod.ext ((algebraMap k L).injective (congrArg Prod.fst h))
        ((algebraMap k L).injective (congrArg Prod.snd h)))
    obtain ⟨hu,hv⟩ := meet_over bl (lift_over b) (lift_over x) hqb hqx
    let K := algebraicClosure k L
    let u : K := ⟨q.1,hu⟩
    let v : K := ⟨q.2,hv⟩
    let P : MvPolynomial (Fin 2) K := (MvPolynomial.C u - MvPolynomial.X 0) *
      (MvPolynomial.C v - MvPolynomial.X 1) - 1
    have hn : P ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.eval ![u,v]) h
      simp [P] at this
    intro hi
    apply hn ((algebraicIndependent_iff.mp hi.algebraicClosure) P ?_)
    simp only [P,map_sub,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,map_one]
    exact sub_eq_zero.mpr hqc
  · let E := IntermediateField.adjoin k (Set.range ![a.1,a.2])
    have hE : Over (k := E) a := by
      have mkE (j : Fin 2) : ![a.1,a.2] j ∈ E := IntermediateField.subset_adjoin k _ (Set.mem_range_self j)
      exact ⟨(algebraicClosure E L).algebraMap_mem (⟨_,mkE 0⟩ : E),
        (algebraicClosure E L).algebraMap_mem (⟨_,mkE 1⟩ : E)⟩
    have hl (p : Pt k) : Over (k := E) (lift (L := L) p) :=
      ⟨(algebraicClosure E L).algebraMap_mem (⟨_,E.algebraMap_mem p.1⟩ : E),
       (algebraicClosure E L).algebraMap_mem (⟨_,E.algebraMap_mem p.2⟩ : E)⟩
    have hq := meet_over hab hE (hl b) hqa hqb
    have hr := meet_over hax hE (hl x) hra hqx
    exact dep_over_dep a c (fun hi => hF (algebraicIndependent_iff.mp hi F ha))
      (meet_over hqr hq hr (unit_symm hqc) (unit_symm hrc))

end Erdos104.SupportAmbField
