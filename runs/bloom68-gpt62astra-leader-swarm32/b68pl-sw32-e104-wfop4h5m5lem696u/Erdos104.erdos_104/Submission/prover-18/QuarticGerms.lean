import Submission.MarkGeneric

/-!
# Bounded plane quartic equations in a marked germ field

The row and mark fields have the `MarkGeneric` scalar structure, and row
coefficients need not stabilize as ordinary complex numbers. A bounded
two-variable table has a single coefficient lift that preserves irreducibility,
the ordinate-degree bound, the nonzero top form, and all actual marked hits.
-/
noncomputable section
open Filter Polynomial Finset
namespace Erdos104.QuarticGerms
open MarkGeneric
variable {I K : Type*} [Field K]

private abbrev tower {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) := mapRingHom (mapRingHom f)
private abbrev ev (n : I) : (I→K) →+* K := Pi.evalRingHom _ n

/-- Lifting a coefficient test to a polynomial test uses only the finite union
of the two supports, regardless of the polynomial factor degrees. -/
private theorem poly_eq {A B C : Type*} [Semiring A] [Semiring B] [Semiring C]
    (l : Filter I) (f : A →+* B) (e : I → A →+* C) (hf : ∀ a b, f a=f b ↔ ∀ᶠ i in l,e i a=e i b)
    (p q : A[X]) : mapRingHom f p=mapRingHom f q ↔ ∀ᶠ i in l, mapRingHom (e i) p=mapRingHom (e i) q := by
  classical
  have eqcoeff (t : ℕ) (h : mapRingHom f p = mapRingHom f q) : f (p.coeff t)=f (q.coeff t) := by
    simpa only [coe_mapRingHom,coeff_map] using congrArg (fun P : B[X] => P.coeff t) h
  constructor
  · intro h
    have ht := (eventually_all_finset (p.support ∪ q.support)).mpr (fun t _ => (hf ..).mp (eqcoeff t h))
    filter_upwards [ht] with i hi
    ext t; simp only [coe_mapRingHom,coeff_map]
    by_cases h : t∈p.support ∪ q.support
    · exact hi _ h
    · simp only [mem_union,not_or] at h
      rw [notMem_support_iff.mp h.1, notMem_support_iff.mp h.2]
  · intro h
    ext t; simp only [coe_mapRingHom,coeff_map]
    apply (hf ..).mpr
    filter_upwards [h] with i hi
    simpa only [coe_mapRingHom,coeff_map] using congrArg (fun P : C[X] => P.coeff t) hi

private theorem eqTower (U : Ultrafilter I) (p q : (I→K)[X][X]) :
    tower (Germ.coeRingHom U.toFilter) p=tower (Germ.coeRingHom U.toFilter) q ↔
    ∀ᶠ i in U.toFilter, tower (ev i) p=tower (ev i) q :=
  poly_eq _ _ _ (poly_eq _ _ _ fun _ _ => Germ.coe_eq) p q

private theorem eqCC {F : Type*} [Field F] (p : F[X][X]) :
    IsUnit p ↔ p=C (C ((p.coeff 0).coeff 0)) ∧ (p.coeff 0).coeff 0≠0 := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Polynomial.isUnit_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Polynomial.isUnit_iff.mp hu
    simp [hv.ne_zero]
  · rintro ⟨hp,hv⟩
    exact hp ▸ Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hv))

private theorem unitTower (U : Ultrafilter I) (p : (I→K)[X][X]) :
    IsUnit (tower (Germ.coeRingHom U.toFilter) p) ↔ ∀ᶠ i in U.toFilter, IsUnit (tower (ev i) p) := by
  let t := (p.coeff 0).coeff 0
  let T := C (C t)
  have h₀ : Germ.coeRingHom U.toFilter t ≠ 0 ↔ ∀ᶠ i in U.toFilter,t i≠0 := by
    rw [Ultrafilter.eventually_not]; exact not_congr Germ.coe_eq
  have heq := eqTower U p T
  simp only [T,tower,coe_mapRingHom,map_C] at heq
  simp only [eqCC,tower,coe_mapRingHom,coeff_map,Pi.evalRingHom_apply,ev]
  rw [eventually_and]
  exact and_congr heq h₀

private theorem irredTower (U : Ultrafilter I) (p : (I→K)[X][X]) (h : ∀i, Irreducible (tower (ev i) p)) :
    Irreducible (tower (Germ.coeRingHom U.toFilter) p) := by
  let f := Germ.coeRingHom (R:=K) U.toFilter
  have sf : Function.Surjective f := fun t => Germ.inductionOn t (fun g => ⟨g,rfl⟩)
  have st : Function.Surjective (tower f) := map_surjective _ (map_surjective _ sf)
  refine ⟨fun hu => ?_, fun {a b} hab => ?_⟩
  · obtain ⟨i,hi⟩ := ((unitTower U p).mp hu).exists
    exact (h i).not_isUnit hi
  · obtain ⟨P,rfl⟩ := st a
    obtain ⟨Q,rfl⟩ := st b
    have he := (eqTower U p (P*Q)).mp (by simpa only [map_mul] using hab)
    have ho := he.mono (fun i hi => (h i).isUnit_or_isUnit (by simpa only [map_mul] using hi))
    rcases Ultrafilter.eventually_or.mp ho with hp|hq
    · exact Or.inl ((unitTower U P).mpr hp)
    · exact Or.inr ((unitTower U Q).mpr hq)

private def box {R : Type*} [Semiring R] (d : ℕ) (g : ℕ → R) : R[X] :=
  ∑ i ∈ range (d+1), monomial i (g i)
private lemma box_coeff {R : Type*} [Semiring R] (d) (g : ℕ → R) (j) :
    (box d g).coeff j=if j≤d then g j else 0 := by classical simp [box,coeff_monomial]

/-- Encode each column in a triangular table, so total degrees need not be
estimated by an exterior bidegree after passing to the row field. -/
private def encode (d : ℕ) (P : I → K[X][X]) : (I→K)[X][X] :=
  box d (fun j => box (d-j) (fun i n => ((P n).coeff j).coeff i))

def Bounded {A : Type*} [Semiring A] (p : A[X][X]) (d : ℕ) := p.natDegree≤d ∧ ∀ j≤d, (p.coeff j).natDegree≤d-j

private lemma encode_row {d : ℕ} (P : I → K[X][X]) (hb : ∀n, Bounded (P n) d) (n : I) :
    tower (ev n) (encode d P) = P n := by
  classical
  ext j i
  simp only [tower,coe_mapRingHom,coeff_map,ev,Pi.evalRingHom_apply,encode,box_coeff]
  by_cases hj : j≤d
  · rw [if_pos hj,box_coeff]
    by_cases hi : i≤d-j
    · simp [hi]
    · rw [if_neg hi, coeff_eq_zero_of_natDegree_lt ((hb n).2 j hj |>.trans_lt <| lt_of_not_ge hi)]; rfl
  · rw [if_neg hj, coeff_eq_zero_of_natDegree_lt ((hb n).1.trans_lt <| lt_of_not_ge hj)]; simp

/-- Coordinatewise polynomial degrees stabilize along the row ultrafilter,
including when some top coefficients of the representing family cancel in it. -/
private theorem deg_mem {A B C : Type*} [Semiring A] [Semiring B] [Semiring C]
    (U : Ultrafilter I) (f : A →+* B) (e : I → A →+* C) (hf : ∀ a b, f a=f b ↔ ∀ᶠ i in U.toFilter,e i a=e i b)
    (p : A[X]) : ∀ᶠ i in U.toFilter,(mapRingHom f p).natDegree=(mapRingHom (e i) p).natDegree := by
  have match₀ (r : A) : ∀ᶠ i in U.toFilter, (f r≠0 ↔ e i r≠0) := by
    have eq : f r=0 ↔ ∀ᶠ i in U.toFilter,e i r=0 := by simpa only [map_zero] using hf r 0
    by_cases h : f r=0
    · exact (eq.mp h).mono (fun _ t => (iff_of_false (not_not_intro h) (not_not_intro t)))
    · exact (Ultrafilter.eventually_not.mpr (mt eq.mpr h)).mono (fun _ t => iff_of_true h t)
  filter_upwards [(eventually_all_finset p.support).mpr (fun j _ => match₀ (p.coeff j))] with i hi
  have hs : (mapRingHom f p).support=(mapRingHom (e i) p).support := by
    ext j
    by_cases h : j∈p.support
    · simpa only [coe_mapRingHom,mem_support_iff,coeff_map] using hi j h
    · simp [coe_mapRingHom,mem_support_iff,notMem_support_iff.mp h]
  simp only [natDegree,degree,hs]

/-- Translate a bounded row polynomial once; all points over the changing
mark field can subsequently be tested on this same lift. -/
private theorem eval_row {S : Type*} (V : Ultrafilter S) (π : S → I) (Q : (I→K)[X][X]) (x y : S → K) :
    let _ : Algebra (BaseGerm V π K) (MarkGerm V K) := (pull V π).toAlgebra
    (tower (Germ.coeRingHom (V.map π).toFilter) Q).eval₂
      (aeval (Germ.ofFun x : MarkGerm V K)).toRingHom (Germ.ofFun y) =
        Germ.ofFun (fun i => (tower (ev (π i)) Q).eval₂ (aeval (x i)).toRingHom (y i)) := by
  let _ : Algebra (BaseGerm V π K) (MarkGerm V K) := (pull V π).toAlgebra
  let f := Germ.coeRingHom (R:=K) (V.map π).toFilter
  let g := Germ.coeRingHom (R:=K) V.toFilter
  let X := (Germ.ofFun x : MarkGerm V K)
  let Y := (Germ.ofFun y : MarkGerm V K)
  let A := (eval₂RingHom (aeval X : (BaseGerm V π K)[X] →ₐ[BaseGerm V π K] _).toRingHom Y).comp (tower f)
  let F : (I→K)[X][X] →+* (S→K) := RingHom.pi (fun i =>
    (eval₂RingHom (aeval (x i) : K[X] →ₐ[K] K).toRingHom (y i)).comp (tower (ev (π i))))
  let B := g.comp F
  have Fa (p : (I → K)[X][X]) (i : S) : F p i = (tower (ev (π i)) p).eval₂ (aeval (x i)).toRingHom (y i) := rfl
  have eq : A=B := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro t
        change (tower f (C (C t))).eval₂ _ Y = g (F (C (C t)))
        simp only [tower,coe_mapRingHom,map_C,eval₂_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
        apply Germ.coe_eq.mpr (Eventually.of_forall _)
        intro i
        change t (π i)=F (C (C t)) i
        simp [Fa,tower,ev]
      · change (tower f (C Polynomial.X)).eval₂ _ Y = g (F (C Polynomial.X))
        simp only [tower,coe_mapRingHom,map_C,map_X,eval₂_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
        apply Germ.coe_eq.mpr (Eventually.of_forall _)
        intro i; simp [Fa,tower,ev]
    · change (tower f Polynomial.X).eval₂ _ Y = g (F Polynomial.X)
      simp only [tower,coe_mapRingHom,map_X,eval₂_X]
      apply Germ.coe_eq.mpr (Eventually.of_forall _)
      intro i; simp [Fa,tower,ev]
  exact DFunLike.congr_fun eq Q

/-- The bounded-degree polynomial law needed by the independent-anchored-mark
contradiction, with arbitrary index, row field, and degree budget. The final
statement is an actual evaluation identity, not just preservation of witnesses. -/
theorem transfer {S : Type*} (V : Ultrafilter S) (π : S → I) (P : I → K[X][X]) {d m : ℕ}
    (hp : ∀n, Irreducible (P n)) (hY : ∀n,m≤(P n).natDegree) (hb : ∀n,Bounded (P n) d)
    (ht : ∀n,∃j≤d, ((P n).coeff j).coeff (d-j)≠0) :
    let _ : Algebra (BaseGerm V π K) (MarkGerm V K) := (pull V π).toAlgebra
    ∃ p : (BaseGerm V π K)[X][X], Irreducible p ∧ m≤p.natDegree ∧ Bounded p d ∧
      (∃j≤d, (p.coeff j).coeff (d-j)≠0) ∧
      ∀ a : S → K × K, p.eval₂ (aeval (Germ.ofFun (fun i => (a i).1) : MarkGerm V K)).toRingHom
        (Germ.ofFun (fun i => (a i).2)) = Germ.ofFun (fun i => (P (π i)).eval₂ (aeval (a i).1).toRingHom (a i).2) := by
  let U := V.map π
  let f := Germ.coeRingHom (R:=K) U.toFilter
  let Q := encode d P
  let p := tower f Q
  have rows (i : I) : tower (ev i) Q = P i := encode_row P hb i
  have eqp := poly_eq U.toFilter f ev (fun _ _ => Germ.coe_eq)
  have ho : ∀ᶠ i in U.toFilter,p.natDegree=(P i).natDegree := by
    simpa only [p,← rows] using deg_mem U (mapRingHom f) (fun i => mapRingHom (ev i)) eqp Q
  have hi (j : ℕ) : ∀ᶠ i in U.toFilter,(p.coeff j).natDegree=((P i).coeff j).natDegree := by
    simpa only [p,← rows,tower,coe_mapRingHom,coeff_map] using deg_mem U f ev (fun _ _ => Germ.coe_eq) (Q.coeff j)
  have hcoeff (j u : ℕ) : (p.coeff j).coeff u = Germ.ofFun (fun i => ((P i).coeff j).coeff u) := by
    simp only [p,coe_mapRingHom,coeff_map]
    apply Germ.coe_eq.mpr <| Eventually.of_forall (fun i => ?_)
    rw [← rows]; simp only [tower,coe_mapRingHom,coeff_map,ev,Pi.evalRingHom_apply]
  refine ⟨p,irredTower U Q (fun i => rows i ▸ hp i),?_,⟨?_,?_⟩,?_,fun a => ?_⟩
  · obtain ⟨i,he⟩ := ho.exists; exact (hY i).trans_eq he.symm
  · obtain ⟨i,he⟩ := ho.exists; exact he.le.trans (hb i).1
  · intro j hj; obtain ⟨i,he⟩ := (hi j).exists; exact he.le.trans ((hb i).2 j hj)
  · by_contra! hn
    have he (j : ℕ) (hj : j∈range (d+1)) : ∀ᶠ i in U.toFilter,((P i).coeff j).coeff (d-j)=0 := by
      apply Germ.coe_eq.mp (show (Germ.ofFun _ : Germ U.toFilter K) = 0 from (hcoeff j _).symm.trans (hn j (by simpa using hj)))
    obtain ⟨i,hi⟩ := ((eventually_all_finset (range (d+1))).mpr he).exists
    obtain ⟨j,hj,hne⟩ := ht i
    exact hne (hi j (by simpa using hj))
  · simpa only [p,rows] using eval_row V π Q (fun i => (a i).1) (fun i => (a i).2)

/-- Quartic specialization on the sigma type of true marks. The top test is
in coefficient form and hence independent of conventions for the slope variable. -/
theorem quartic {J : ℕ → Type*} (V : Ultrafilter (Sigma J)) (P : ℕ → ℂ[X][X])
    (hp : ∀n,Irreducible (P n)) (hy : ∀n,2≤(P n).natDegree) (hb : ∀n,Bounded (P n) 4)
    (ht : ∀n,∃ j ≤ 4, ((P n).coeff j).coeff (4-j)≠0) :
    let _ : Algebra (BaseGerm V Sigma.fst ℂ) (MarkGerm V ℂ) := (pull V Sigma.fst).toAlgebra
    ∃ p : (BaseGerm V Sigma.fst ℂ)[X][X], Irreducible p ∧ 2≤p.natDegree ∧ Bounded p 4 ∧
      (∃ j ≤ 4, (p.coeff j).coeff (4-j) ≠ 0) ∧
      ∀ a : Sigma J → ℂ × ℂ, (∀e,(P e.1).eval₂ (aeval (a e).1).toRingHom (a e).2=0) →
        p.eval₂ (aeval (Germ.ofFun (fun e => (a e).1) : MarkGerm V ℂ)).toRingHom (Germ.ofFun (fun e => (a e).2))=0 := by
  obtain ⟨p,hir,hy,hb,ht,he⟩ := transfer V Sigma.fst P hp hy hb ht
  exact ⟨p,hir,hy,hb,ht,fun a ha => (he a).trans (Germ.coe_eq.mpr (Eventually.of_forall ha))⟩

end Erdos104.QuarticGerms
