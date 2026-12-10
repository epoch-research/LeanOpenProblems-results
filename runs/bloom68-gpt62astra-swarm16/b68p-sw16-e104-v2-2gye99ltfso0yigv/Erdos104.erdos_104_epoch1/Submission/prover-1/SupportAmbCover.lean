import Submission.SupportAmbField

/-!
# Uniform curve covers for pairs of unit stars

The pins and the coefficients of the input curve are constant *per instance*. The
marked sites and the two centers can vary independently on each row. To separate
these two kinds of parameters, take germs on rows and on their projection to the
instance space. The degree bound on the input is what lets the varying polynomial
be interpreted as a single nonzero polynomial over the latter field.
-/

namespace Erdos104.SupportAmbCover

noncomputable section
open Filter MvPolynomial
open SupportAmbField (Pt val unit)
open scoped ComplexConjugate

section Germs
variable {I J σ k : Type*} [Field k]

private abbrev Base (v : Ultrafilter J) (idx : J → I) (k : Type*) :=
  Germ (v.map idx : Filter I) k
private abbrev Ambient (v : Ultrafilter J) (k : Type*) := Germ (v : Filter J) k

private def pull (v : Ultrafilter J) (idx : J → I) : Base v idx k →+* Ambient v k where
  toFun f := f.compTendsto idx tendsto_map
  map_zero' := rfl
  map_one' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl

private abbrev baseAlg (v : Ultrafilter J) (idx : J → I) (k : Type*) [Field k] :
    Algebra (Base v idx k) (Ambient v k) := (pull v idx).toAlgebra

private abbrev specAt (i : I) : MvPolynomial σ (I → k) →+* MvPolynomial σ k :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : I => k) i)

private abbrev germVec (v : Ultrafilter J) (z : J → σ → k) : σ → Ambient v k :=
  fun s => Germ.ofFun (fun j => z j s)

private theorem eval_germ (v : Ultrafilter J) (idx : J → I) (z : J → σ → k)
    (P : MvPolynomial σ (I → k)) :
    let := baseAlg v idx k
    aeval (germVec v z) (MvPolynomial.map (Germ.coeRingHom (v.map idx)) P) =
      Germ.ofFun (fun j => eval (z j) (specAt (idx j) P)) := by
  let := baseAlg v idx k
  induction P using MvPolynomial.induction_on with
  | C a => simp only [specAt, map_C, aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p s hp => simp only [specAt, map_mul, map_X, aeval_X, eval_X, hp]; rfl

private theorem germ_poly_zero (u : Filter I) (P : MvPolynomial σ (I → k)) :
    MvPolynomial.map (Germ.coeRingHom u) P = 0 ↔ ∀ᶠ i in u, specAt i P = 0 := by
  classical
  constructor
  · intro h
    have hcoeff (m : σ →₀ ℕ) : ∀ᶠ i in u, P.coeff m i = 0 := by
      apply Germ.coe_eq.mp
      have hh := congrArg (coeff m) h
      rw [coeff_map, coeff_zero] at hh
      exact hh
    filter_upwards [(eventually_all_finset P.support).mpr (fun m _ => hcoeff m)] with i hi
    ext m
    rw [specAt, coeff_map, coeff_zero]
    by_cases hm : m ∈ P.support
    · exact hi m hm
    · rw [notMem_support_iff.mp hm, map_zero]
  · intro h
    ext m
    rw [coeff_map, coeff_zero]
    apply Germ.coe_eq.mpr
    filter_upwards [h] with i hi
    have hh := congrArg (coeff m) hi
    rw [specAt, coeff_map, coeff_zero] at hh
    exact hh

private def testFilter (idx : J → I) (z : J → σ → k) : Filter J where
  sets := {s | ∃ H : ℕ, ∃ P : I → MvPolynomial σ k,
    (∀ i, P i ≠ 0 ∧ (P i).totalDegree ≤ H) ∧ ∀ j, eval (z j) (P (idx j)) ≠ 0 → j ∈ s}
  univ_sets := ⟨0, fun _ => 1, fun _ => ⟨one_ne_zero, totalDegree_one.le⟩, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨H, P, hP, hs⟩ h
    exact ⟨H, P, hP, fun j hj => h (hs j hj)⟩
  inter_sets := by
    rintro _ _ ⟨H, P, hP, hs⟩ ⟨K, Q, hQ, ht⟩
    refine ⟨H + K, fun i => P i * Q i, fun i => ⟨mul_ne_zero (hP i).1 (hQ i).1,
      (totalDegree_mul ..).trans (Nat.add_le_add (hP i).2 (hQ i).2)⟩, ?_⟩
    intro j hj
    rw [map_mul, mul_ne_zero_iff] at hj
    exact ⟨hs j hj.1, ht j hj.2⟩

private theorem cover_of_dep (idx : J → I) (z : J → σ → k)
    (dep : ∀ v : Ultrafilter J, letI := baseAlg v idx k
      ¬ AlgebraicIndependent (Base v idx k) (germVec v z)) :
    ∃ H : ℕ, ∃ P : I → MvPolynomial σ k,
      (∀ i, P i ≠ 0 ∧ (P i).totalDegree ≤ H) ∧ ∀ j, eval (z j) (P (idx j)) = 0 := by
  classical
  by_contra noCover
  let f := testFilter idx z
  have : f.NeBot := by
    refine ⟨fun hf => ?_⟩
    obtain ⟨H, P, hP, hs⟩ := empty_mem_iff_bot.mpr hf
    exact noCover ⟨H, P, hP, fun j => not_ne_iff.mp (hs j)⟩
  obtain ⟨v, hv⟩ := Ultrafilter.exists_le f
  let := baseAlg v idx k
  apply dep v
  apply algebraicIndependent_iff.mpr
  intro p he
  have hπ : Function.Surjective (Germ.coeRingHom (R := k) (v.map idx : Filter I)) :=
    fun g => Quotient.exists_rep g
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ hπ p
  by_contra hp
  have hne : ∀ᶠ i in v.map idx, specAt i P ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun h => hp ((germ_poly_zero _ P).mpr h))
  -- Off the large set on which specialization stays nonzero, use the harmless test `1`.
  let Q i := if specAt i P = 0 then 1 else specAt i P
  have avoid : ∀ᶠ j in v, eval (z j) (Q (idx j)) ≠ 0 := by
    apply hv
    refine ⟨P.totalDegree, Q, ?_, fun _ hj => hj⟩
    intro i
    dsimp only [Q]
    split_ifs with hz
    · simp
    · exact ⟨hz, Finset.sup_mono (support_map_subset _ _)⟩
  rw [eval_germ] at he
  have hz : ∀ᶠ j in v, eval (z j) (specAt (idx j) P) = 0 := Germ.coe_eq.mp he
  exact (avoid.and ((eventually_map.mp hne).and hz)).exists.elim fun j ⟨hj, hn, hz'⟩ =>
    hj (by simpa only [Q, if_neg hn] using hz')

end Germs

structure StarPair {k : Type*} [Field k] (a c b x q r : Pt k) : Prop where
  ab : a ≠ b
  ax : a ≠ x
  qb : unit q b
  rx : unit r x
  qa : unit q a
  ra : unit r a
  qc : unit q c
  rc : unit r c

private structure Params (k : Type*) [Field k] (D : ℕ) where
  F : MvPolynomial (Fin 2) k
  nonzero : F ≠ 0
  degree : F.totalDegree ≤ D
  b : Pt k
  x : Pt k
  apart : b ≠ x

private structure Mark (k : Type*) [Field k] (D : ℕ) where
  par : Params k D
  a : Pt k
  c : Pt k
  q : Pt k
  r : Pt k
  onCurve : val par.F a = 0
  stars : StarPair a c par.b par.x q r

private theorem pack_poly {I σ k : Type*} [Field k] [Finite σ] (F : I → MvPolynomial σ k)
    (D : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D) :
    ∃ P : MvPolynomial σ (I → k), ∀ i, specAt i P = F i := by
  classical
  let S := (Finsupp.finite_of_degree_le (σ := σ) D).toFinset
  refine ⟨∑ m ∈ S, monomial m (fun i => (F i).coeff m), ?_⟩
  intro i
  simp only [specAt, map_sum, map_monomial, Pi.evalRingHom_apply]
  refine Eq.trans ?_ (support_sum_monomial_coeff _)
  symm
  apply Finset.sum_subset
  · intro m hm
    have h : Finsupp.degree m ≤ D := (le_totalDegree hm).trans (hD i)
    simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using h
  · intro m _ hm
    rw [notMem_support_iff.mp hm, map_zero]

private abbrev germPt {I k : Type*} (u : Filter I) (z : I → Pt k) : Pt (Germ u k) :=
  (Germ.ofFun (fun i => (z i).1), Germ.ofFun (fun i => (z i).2))

private theorem pair_vec {J k : Type*} (v : Ultrafilter J) (z : J → Pt k) :
    germVec v (fun j => ![(z j).1, (z j).2]) = ![(germPt v z).1, (germPt v z).2] := by
  funext i
  fin_cases i <;> rfl

private theorem germ_ne {I k : Type*} (u : Filter I) [u.NeBot] {z w : I → Pt k}
    (h : ∀ i, z i ≠ w i) : germPt u z ≠ germPt u w := by
  intro hh
  have h₁ : ∀ᶠ i in u, (z i).1 = (w i).1 := Germ.coe_eq.mp (congrArg Prod.fst hh)
  have h₂ : ∀ᶠ i in u, (z i).2 = (w i).2 := Germ.coe_eq.mp (congrArg Prod.snd hh)
  obtain ⟨i, he, he'⟩ := (h₁.and h₂).exists
  exact h i (Prod.ext he he')

private theorem germ_unit {I k : Type*} [Field k] (u : Ultrafilter I) {z w : I → Pt k}
    (h : ∀ i, unit (z i) (w i)) : unit (germPt u z) (germPt u w) :=
  Germ.coe_eq.mpr (Eventually.of_forall h)

private theorem mark_dep {k : Type*} [Field k] {D : ℕ} (v : Ultrafilter (Mark k D)) :
    letI := baseAlg v Mark.par k
    ¬ AlgebraicIndependent (Base v Mark.par k)
      (germVec v (fun j => ![j.c.1, j.c.2])) := by
  let := baseAlg v Mark.par k
  obtain ⟨P, hP⟩ := pack_poly (Params.F (k := k) (D := D)) D Params.degree
  let u := v.map Mark.par
  let G := MvPolynomial.map (Germ.coeRingHom (u : Filter (Params k D))) P
  have hG : G ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := ((germ_poly_zero _ P).mp h).exists
    exact i.nonzero ((hP i).symm.trans hi)
  have ha : val G (germPt (v : Filter (Mark k D)) Mark.a) = 0 := by
    unfold val
    rw [← pair_vec, eval_germ]
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun j => ?_
    change eval ![j.a.1, j.a.2] (specAt j.par P) = 0
    rw [hP]
    exact j.onCurve
  rw [pair_vec]
  let paramPt := germPt (k := k) (u : Filter (Params k D))
  let rowPt := germPt (k := k) (v : Filter (Mark k D))
  exact SupportAmbField.dep_of_pair_stars G hG (paramPt Params.b) (paramPt Params.x)
    (germ_ne _ Params.apart) (rowPt Mark.a) (rowPt Mark.c) (rowPt Mark.q) (rowPt Mark.r) ha
    (germ_ne _ (fun j => j.stars.ab)) (germ_ne _ (fun j => j.stars.ax))
    (germ_unit _ (fun j => j.stars.qb)) (germ_unit _ (fun j => j.stars.rx))
    (germ_unit _ (fun j => j.stars.qa)) (germ_unit _ (fun j => j.stars.ra))
    (germ_unit _ (fun j => j.stars.qc)) (germ_unit _ (fun j => j.stars.rc))

theorem split_locus_cover (k : Type*) [Field k] (D : ℕ) :
    ∃ H : ℕ, ∀ (F : MvPolynomial (Fin 2) k), F ≠ 0 → F.totalDegree ≤ D →
      ∀ (b x : Pt k), b ≠ x → ∃ P : MvPolynomial (Fin 2) k,
        P ≠ 0 ∧ P.totalDegree ≤ H ∧ ∀ a c q r : Pt k,
          val F a = 0 → StarPair a c b x q r → val P c = 0 := by
  obtain ⟨H, Q, hQ, hz⟩ := cover_of_dep (Mark.par (k := k) (D := D))
    (fun j => ![j.c.1, j.c.2]) mark_dep
  refine ⟨H, ?_⟩
  intro F hF hd b x hbx
  let s : Params k D := ⟨F, hF, hd, b, x, hbx⟩
  exact ⟨Q s, (hQ s).1, (hQ s).2, fun a c q r ha h => hz ⟨s, a, c, q, r, ha, h⟩⟩

def split (z : ℂ) : Pt ℂ := (z, conj z)

def Genuine {k : Type*} [Field k] (a c b q : Pt k) : Prop :=
  (unit q a ∧ unit q c) ∧ unit q b ∧
  (c.1 - a.1) * (b.2 - a.2) - (c.2 - a.2) * (b.1 - a.1) ≠ 0

theorem Genuine.ne_last {k : Type*} [Field k] {a c b q : Pt k} (h : Genuine a c b q) :
    a ≠ b := by
  rintro rfl
  exact h.2.2 (by simp)

theorem starPair_of_genuine {k : Type*} [Field k] {a c b x q r : Pt k}
    (hb : Genuine a c b q) (hx : Genuine a c x r) : StarPair a c b x q r :=
  ⟨hb.ne_last, hx.ne_last, hb.2.1, hx.2.1, hb.1.1, hx.1.1, hb.1.2, hx.1.2⟩

def PhysicalPair (a c b x : ℂ) : Prop := ∃ q r : Pt ℂ,
  Genuine (split a) (split c) (split b) q ∧ Genuine (split a) (split c) (split x) r

theorem physical_cover (D : ℕ) :
    ∃ H : ℕ, ∀ (F : MvPolynomial (Fin 2) ℂ), F ≠ 0 → F.totalDegree ≤ D →
      ∀ (b x : ℂ), b ≠ x → ∀ S : Finset ℂ,
      (∀ c ∈ S, ∃ a : ℂ, val F (split a) = 0 ∧ PhysicalPair a c b x) →
      ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.totalDegree ≤ H ∧
        ∀ c ∈ S, val P (split c) = 0 := by
  obtain ⟨H, hH⟩ := split_locus_cover ℂ D
  refine ⟨H, ?_⟩
  intro F hF hD b x hbx S hS
  obtain ⟨P, hP, hd, hz⟩ := hH F hF hD (split b) (split x) (fun h => hbx (congrArg Prod.fst h))
  refine ⟨P, hP, hd, ?_⟩
  intro c hc
  obtain ⟨a, ha, q, r, hb, hx⟩ := hS c hc
  exact hz _ _ _ _ ha (starPair_of_genuine hb hx)

private theorem degree_linear_subst {k σ τ : Type*} [CommSemiring k]
    (s : σ → MvPolynomial τ k) (hs : ∀ i, (s i).totalDegree ≤ 1) (P : MvPolynomial σ k) :
    (aeval s P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  apply (totalDegree_mul ..).trans
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  apply (totalDegree_finsetProd ..).trans
  apply le_trans _ (le_totalDegree hm)
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (m i) (hs i))

private abbrev CPoly := MvPolynomial (Fin 2) ℂ
private abbrev RPoly := MvPolynomial (Fin 2) ℝ

private def splitForms : Fin 2 → CPoly :=
  ![X 0 + X 1 * C Complex.I, X 0 - X 1 * C Complex.I]

private def cartForms : Fin 2 → CPoly :=
  ![C (2 : ℂ)⁻¹ * (X 0 + X 1), C (2 * Complex.I)⁻¹ * (X 0 - X 1)]

private theorem degree_splitForms (i : Fin 2) : (splitForms i).totalDegree ≤ 1 := by
  have h : (X 1 * C Complex.I : CPoly).totalDegree ≤ 1 :=
    (totalDegree_mul ..).trans (by simp)
  fin_cases i
  · exact (totalDegree_add ..).trans (max_le (by simp) h)
  · exact (totalDegree_sub ..).trans (max_le (by simp) h)

private theorem degree_cartForms (i : Fin 2) : (cartForms i).totalDegree ≤ 1 := by
  have hp : (X 0 + X 1 : CPoly).totalDegree ≤ 1 := (totalDegree_add ..).trans (by simp)
  have hm : (X 0 - X 1 : CPoly).totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simp)
  fin_cases i
  · exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using hp)
  · exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using hm)

private abbrev coordsOf (s : Fin 2 → CPoly) (v : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => eval v (s i)

private theorem cart_split (v : Fin 2 → ℂ) : coordsOf cartForms (coordsOf splitForms v) = v := by
  funext i
  fin_cases i <;> simp [coordsOf, cartForms, splitForms] <;> field_simp <;> ring_nf
  norm_num

private theorem split_cart (v : Fin 2 → ℂ) : coordsOf splitForms (coordsOf cartForms v) = v := by
  funext i
  fin_cases i <;> simp [coordsOf, cartForms, splitForms] <;> field_simp <;> ring_nf <;> norm_num <;> ring

private theorem subst_ne_zero (s : Fin 2 → CPoly) (hs : Function.Surjective (coordsOf s))
    (P : CPoly) (hP : P ≠ 0) : aeval s P ≠ 0 := by
  intro h
  apply hP
  apply MvPolynomial.funext
  intro z
  obtain ⟨v, rfl⟩ := hs z
  have he : eval v (aeval s P) = eval (coordsOf s v) P := aeval_bind₁ v s P
  rw [h, map_zero] at he
  exact he.symm

def cart (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

private theorem split_cart_physical (z : ℂ) :
    coordsOf splitForms (Complex.ofReal ∘ cart z) = ![z, conj z] := by
  funext i
  fin_cases i
  · simp [coordsOf, splitForms, cart]
  · have he := Complex.re_add_im (conj z)
    rw [Complex.conj_re, Complex.conj_im, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at he
    simpa [coordsOf, splitForms, cart] using he

private theorem eval_ofReal {σ : Type*} (t : σ → ℝ) (P : MvPolynomial σ ℝ) :
    eval (Complex.ofReal ∘ t) (MvPolynomial.map Complex.ofRealHom P) = (eval t P : ℂ) :=
  (eval_map ..).trans (eval₂_comp Complex.ofRealHom t P).symm

private abbrev coeffPart (f : ℂ →+ ℝ) (P : CPoly) : RPoly := AddMonoidAlgebra.map f P

private theorem degree_coeffPart (f : ℂ →+ ℝ) (P : CPoly) :
    (coeffPart f P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_mono
  intro m hm
  apply mem_support_iff.mpr
  intro h
  exact mem_support_iff.mp hm (by rw [coeffPart, coeff_addMonoidAlgebraMap, h, map_zero])

private theorem decomp (P : CPoly) :
    P = MvPolynomial.map Complex.ofRealHom (coeffPart Complex.reAddGroupHom P) +
      C Complex.I * MvPolynomial.map Complex.ofRealHom (coeffPart Complex.imAddGroupHom P) := by
  ext m
  rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeffPart, coeffPart,
    coeff_addMonoidAlgebraMap, coeff_addMonoidAlgebraMap, mul_comm]
  exact (Complex.re_add_im _).symm

private theorem parts_vanish (P : CPoly) (t : Fin 2 → ℝ) (ht : eval (Complex.ofReal ∘ t) P = 0) :
    eval t (coeffPart Complex.reAddGroupHom P) = 0 ∧ eval t (coeffPart Complex.imAddGroupHom P) = 0 := by
  have he := congrArg (eval (Complex.ofReal ∘ t)) (decomp P)
  rw [ht, map_add, map_mul, eval_C, eval_ofReal, eval_ofReal] at he
  exact ⟨by simpa using congrArg Complex.re he.symm, by simpa using congrArg Complex.im he.symm⟩

private theorem real_shadow (P : CPoly) (hP : P ≠ 0) :
    ∃ Q : RPoly, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧
      ∀ v : Fin 2 → ℝ, eval (Complex.ofReal ∘ v) P = 0 → eval v Q = 0 := by
  by_cases h : coeffPart Complex.reAddGroupHom P = 0
  · refine ⟨_, ?_, degree_coeffPart Complex.imAddGroupHom P, fun v hv => (parts_vanish P v hv).2⟩
    intro h'
    apply hP
    simpa only [h, h', map_zero, mul_zero, add_zero] using decomp P
  · exact ⟨_, h, degree_coeffPart _ P, fun v hv => (parts_vanish P v hv).1⟩

theorem cartesian_of_split (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧
      ∀ z : ℂ, val P (split z) = 0 → eval (cart z) Q = 0 := by
  have hne := subst_ne_zero splitForms (fun v => ⟨_, split_cart v⟩) P hP
  obtain ⟨Q, hQ, hd, hz⟩ := real_shadow _ hne
  refine ⟨Q, hQ, hd.trans (degree_linear_subst _ degree_splitForms P), ?_⟩
  intro z h
  apply hz
  have he : eval (Complex.ofReal ∘ cart z) (aeval splitForms P) =
      eval (coordsOf splitForms (Complex.ofReal ∘ cart z)) P := aeval_bind₁ ..
  rwa [he, split_cart_physical]

theorem split_of_cartesian (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.totalDegree ≤ F.totalDegree ∧
      ∀ z : ℂ, val P (split z) = (eval (cart z) F : ℂ) := by
  let G := MvPolynomial.map Complex.ofRealHom F
  have hG : G ≠ 0 := by
    intro h
    apply hF
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    simpa only [map_zero] using h
  refine ⟨aeval cartForms G, subst_ne_zero cartForms (fun v => ⟨_, cart_split v⟩) _ hG,
    (degree_linear_subst _ degree_cartForms G).trans (Finset.sup_mono (support_map_subset _ _)), ?_⟩
  intro z
  change eval ![z, conj z] (aeval cartForms G) = _
  calc
    _ = eval (coordsOf cartForms ![z, conj z]) G := aeval_bind₁ ..
    _ = eval (Complex.ofReal ∘ cart z) G := by rw [← split_cart_physical, cart_split]
    _ = _ := eval_ofReal _ _

theorem cartesian_output_cover (D : ℕ) :
    ∃ H : ℕ, ∀ (F : MvPolynomial (Fin 2) ℂ), F ≠ 0 → F.totalDegree ≤ D →
      ∀ (b x : ℂ), b ≠ x → ∀ S : Finset ℂ,
      (∀ c ∈ S, ∃ a : ℂ, val F (split a) = 0 ∧ PhysicalPair a c b x) →
      ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ H ∧
        ∀ c ∈ S, eval (cart c) Q = 0 := by
  obtain ⟨H, hH⟩ := physical_cover D
  refine ⟨H, ?_⟩
  intro F hF hd b x hbx S hS
  obtain ⟨P, hP, hdeg, hz⟩ := hH F hF hd b x hbx S hS
  obtain ⟨Q, hQ, hdeg', hz'⟩ := cartesian_of_split P hP
  exact ⟨Q, hQ, hdeg'.trans hdeg, fun c hc => hz' c (hz c hc)⟩

theorem cartesian_cover (D : ℕ) :
    ∃ H : ℕ, ∀ (F : MvPolynomial (Fin 2) ℝ), F ≠ 0 → F.totalDegree ≤ D →
      ∀ (b x : ℂ), b ≠ x → ∀ S : Finset ℂ,
      (∀ c ∈ S, ∃ a : ℂ, eval (cart a) F = 0 ∧ PhysicalPair a c b x) →
      ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ H ∧
        ∀ c ∈ S, eval (cart c) Q = 0 := by
  obtain ⟨H, hH⟩ := cartesian_output_cover D
  refine ⟨H, ?_⟩
  intro F hF hd b x hbx S hS
  obtain ⟨P, hP, hdeg, hp⟩ := split_of_cartesian F hF
  apply hH P hP (hdeg.trans hd) b x hbx S
  intro c hc
  obtain ⟨a, ha, hs⟩ := hS c hc
  exact ⟨a, by rw [hp, ha]; rfl, hs⟩

end
end Erdos104.SupportAmbCover
