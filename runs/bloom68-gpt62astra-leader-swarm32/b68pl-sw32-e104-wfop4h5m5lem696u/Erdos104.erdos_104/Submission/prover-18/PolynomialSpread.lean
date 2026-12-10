import FormalConjecturesUtil

/-! # Finite-coefficient spread of hypersurfaces

Unpacks polynomial carriers from a field of (possibly dependent) unary germs.
Evaluation is functorial for pullback to a separate marked filter, so the
coefficients really depend only on the unary indices.
-/

open Filter MvPolynomial
namespace Erdos104.PolynomialSpread

/-- A presentation of a field of row scalars by its representatives. -/
structure Rows {I : Type*} (U : Ultrafilter I) (K : I → Type*) [(i : I) → Field (K i)]
    (E : Type*) [Field E] where
  mk' : (∀ i, K i) →+* E
  onto : Function.Surjective mk'
  equal : ∀ x y, mk' x = mk' y ↔ ∀ᶠ i in U, x i = y i

namespace Rows
variable {I : Type*} {U : Ultrafilter I} {K : I → Type*} [(i : I) → Field (K i)]
    {E : Type*} [Field E] (M : Rows U K E) {σ : Type*}

/-- Canonical rows for Mathlib's ordinary germ field. -/
def germ (U : Ultrafilter I) (K : Type*) [Field K] : Rows U (fun _ => K) (Germ (U:Filter I) K) :=
  ⟨Germ.coeRingHom _,fun a => Germ.inductionOn a (fun x => ⟨x,rfl⟩), fun _ _ => Germ.coe_eq⟩

/-- Choose a finite standard scalar-representative polynomial. -/
noncomputable def coeffLift (p : MvPolynomial σ E) : MvPolynomial σ (∀ i, K i) :=
  (map_surjective _ M.onto p).choose

@[simp] theorem map_coeffLift (p : MvPolynomial σ E) : map M.mk' (M.coeffLift p) = p :=
  (map_surjective _ M.onto p).choose_spec

noncomputable abbrev atRow (i:I) : MvPolynomial σ (∀ i, K i) →+* MvPolynomial σ (K i) :=
  map (Pi.evalRingHom K i)

noncomputable def poly (p : MvPolynomial σ E) (i:I) : MvPolynomial σ (K i) :=
  atRow i (M.coeffLift p)

lemma ev_scalar (x : ∀ i, K i) : ∀ᶠ i in U, (x i = 0 ↔ M.mk' x = 0) := by
  by_cases h : M.mk' x = 0
  · have he := (M.equal x 0).1 (h.trans (map_zero _).symm)
    filter_upwards [he] with i hi; simp [hi,h]
  · have he : ¬ ∀ᶠ i in U, x i = 0 := fun he => h (((M.equal x 0).2 he).trans (map_zero _))
    filter_upwards [Ultrafilter.eventually_not.mpr he] with i hi; simp [hi,h]

/-- The whole Newton support (not only an upper bound) is preserved eventually. -/
lemma ev_support (A : MvPolynomial σ (∀ i, K i)) :
    ∀ᶠ i in U, (atRow i A).support = (map M.mk' A).support := by
  classical
  filter_upwards [(Finset.eventually_all A.support).mpr (fun d _ => M.ev_scalar (coeff d A))] with i h
  ext d
  simp only [mem_support_iff,atRow,coeff_map,ne_eq]
  by_cases hd : d ∈ A.support
  · exact not_congr (h d hd)
  · have hh := not_ne_iff.mp (mem_support_iff.not.mp hd); simp [hh]

lemma degree_support {S T : Type*} [CommSemiring S] [CommSemiring T]
    {p : MvPolynomial σ S} {q : MvPolynomial σ T} (h : p.support=q.support) :
    p.totalDegree=q.totalDegree := by unfold totalDegree; rw [h]

lemma ev_totalDegree (A : MvPolynomial σ (∀ i, K i)) :
    ∀ᶠ i in U, (atRow i A).totalDegree = (map M.mk' A).totalDegree :=
  (M.ev_support A).mono fun _ h => degree_support h

lemma ev_poly_eq (A B : MvPolynomial σ (∀ i, K i)) :
    map M.mk' A = map M.mk' B ↔ ∀ᶠ i in U, atRow i A = atRow i B := by
  have h := M.ev_support (A-B)
  have he : ∀ᶠ i in U, (atRow i A = atRow i B ↔ map M.mk' A = map M.mk' B) := by
    filter_upwards [h] with i hi
    simpa only [map_sub,support_eq_empty,sub_eq_zero] using congrArg (·=(∅:Finset _)) hi |> Eq.to_iff
  exact ⟨fun h' => he.mono fun _ hi => hi.mpr h',fun h' => by
    obtain ⟨i,hi,h⟩ := (he.and h').exists
    exact hi.mp h⟩

/-- Evaluation at arbitrary points from a possibly larger marked field commutes
with taking the chosen *unary* polynomial representatives. -/
theorem evaluate {J : Type*} {V : Ultrafilter J} {L : J → Type*} [(j:J) → Field (L j)]
    {F : Type*} [Field F] (N : Rows V L F) (r : J → I)
    (ι : ∀ j, K (r j) →+* L j) (f : E →+* F)
    (comm : ∀ a, N.mk' (fun j => ι j (a (r j))) = f (M.mk' a))
    (p : MvPolynomial σ E) (x : ∀ j, σ → L j) :
    eval₂ f (fun s => N.mk' (fun j => x j s)) p =
      N.mk' (fun j => eval₂ (ι j) (x j) (M.poly p (r j))) := by
  let h : (∀ i,K i) →+* ∀j,L j := RingHom.pi (fun j => (ι j).comp (Pi.evalRingHom K (r j)))
  let A := M.coeffLift p
  have hv : (fun j => eval₂ (ι j) (x j) (M.poly p (r j))) =
      eval₂Hom h (fun s j => x j s) A := by
    funext j
    have H := map_eval₂Hom h (fun s j => x j s) (Pi.evalRingHom L j) A
    rw [poly,atRow,eval₂_map]; exact H.symm
  have hH : N.mk'.comp h = f.comp M.mk' := RingHom.ext comm
  rw [hv, map_eval₂Hom, hH, ← M.map_coeffLift p,eval₂_map]
  rfl

lemma evaluate_zero_iff {J : Type*} {V : Ultrafilter J} {L : J → Type*} [(j:J) → Field (L j)]
    {F : Type*} [Field F] (N : Rows V L F) (r : J → I)
    (ι : ∀ j, K (r j) →+* L j) (f : E →+* F)
    (comm : ∀ a, N.mk' (fun j => ι j (a (r j))) = f (M.mk' a))
    (p : MvPolynomial σ E) (x : ∀ j, σ → L j) :
    eval₂ f (fun s => N.mk' (fun j => x j s)) p = 0 ↔
      ∀ᶠ j in V, eval₂ (ι j) (x j) (M.poly p (r j)) = 0 := by
  rw [M.evaluate N r ι f comm, ← N.mk'.map_zero, N.equal]; rfl

/-- Any bounded-degree row family lifts to a polynomial before quotienting coefficients. -/
theorem collect [Finite σ] (D : ℕ) (p : ∀ i, MvPolynomial σ (K i)) :
    ∃ A : MvPolynomial σ (∀ i, K i), ∀ i, (p i).totalDegree ≤ D → atRow i A = p i := by
  classical
  let S := (Finsupp.finite_of_degree_le (σ:=σ) D).toFinset
  refine ⟨∑ d∈S, monomial d (fun i => coeff d (p i)),?_⟩
  intro i hi
  ext d
  simp only [atRow,map_sum,map_monomial,coeff_sum,coeff_monomial,Pi.evalRingHom_apply]
  by_cases hd : d ∈ S
  · simp [hd]
  · have hn : d ∉ (p i).support := by
      intro hh; apply hd
      exact (Set.Finite.mem_toFinset _).2 ((le_totalDegree hh).trans hi)
    simp [hd,not_ne_iff.mp (mem_support_iff.not.mp hn)]

lemma ev_isUnit (A : MvPolynomial σ (∀ i, K i)) :
    ∀ᶠ i in U, IsUnit (atRow i A) ↔ IsUnit (map M.mk' A) := by
  filter_upwards [M.ev_totalDegree A, M.ev_scalar (coeff 0 A)] with i h h0
  simp only [isUnit_iff_totalDegree_of_isReduced, coeff_map, isUnit_iff_ne_zero, atRow,
    Pi.evalRingHom_apply,ne_eq, h, h0]

/-- An irreducible polynomial over the field of germs remains irreducible in
almost all rows. Reducible row witnesses admit a common finite support bound. -/
theorem ev_irreducible_lift [Finite σ] (A : MvPolynomial σ (∀ i, K i))
    (hp : Irreducible (map M.mk' A)) : ∀ᶠ i in U, Irreducible (atRow i A) := by
  classical
  by_contra hn
  let D := (map M.mk' A).totalDegree
  have hne : ∀ᶠ i in U, atRow i A ≠ 0 := Ultrafilter.eventually_not.mpr fun he => hp.ne_zero (by
    simpa using (M.ev_poly_eq A 0).mpr (by simpa using he))
  let Fac i (B C : MvPolynomial σ (K i)) : Prop := atRow i A = B*C ∧
    ¬IsUnit B ∧ ¬IsUnit C ∧ B.totalDegree ≤ D ∧ C.totalDegree ≤ D
  have fac : ∀ᶠ i in U, ∃ B C, Fac i B C := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn, M.ev_isUnit A, M.ev_totalDegree A,hne] with i h hu hd h0
    rw [irreducible_iff,not_and_or] at h
    have h' := h.resolve_left (fun hh => hh (fun hh' => hp.not_isUnit (hu.mp hh')))
    push Not at h'
    obtain ⟨B,C,hBC,hnB,hnC⟩ := h'
    rw [hBC] at h0 hd
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hd
    exact ⟨B,C,hBC,hnB,hnC,by dsimp [D]; omega,by dsimp [D]; omega⟩
  choose B C hbc using fun i => show ∃ B C, (∃ B' C', Fac i B' C') → Fac i B C by
    by_cases he : ∃ B C, Fac i B C
    · exact he.imp fun _ ⟨C,h⟩ => ⟨C,fun _ => h⟩
    · exact ⟨0,0,he.elim⟩
  obtain ⟨PB,hB⟩ := collect D B
  obtain ⟨PC,hC⟩ := collect D C
  have hall := fac.mono (fun i hi => hbc i hi)
  have hrec : ∀ᶠ i in U, atRow i PB = B i ∧ atRow i PC = C i := hall.mono fun i h =>
    ⟨hB _ h.2.2.2.1, hC _ h.2.2.2.2⟩
  have hprod : map M.mk' A = map M.mk' PB * map M.mk' PC := by
    rw [← map_mul, M.ev_poly_eq]
    filter_upwards [hall,hrec] with i h h'
    simpa only [map_mul,h'.1,h'.2] using h.1
  rcases hp.isUnit_or_isUnit hprod with hu|hu
  · have := (M.ev_isUnit PB).mono fun i h => h.mpr hu
    obtain ⟨i,h,h',h''⟩ := (this.and (hrec.and hall)).exists
    exact h''.2.1 (h'.1 ▸ h)
  · have := (M.ev_isUnit PC).mono fun i h => h.mpr hu
    obtain ⟨i,h,h',h''⟩ := (this.and (hrec.and hall)).exists
    exact h''.2.2.1 (h'.2 ▸ h)

/-- The chosen genuine row polynomials are irreducible and preserve *all*
coordinate degrees, simultaneously. -/
theorem irreducible [Finite σ] (p : MvPolynomial σ E) (hp : Irreducible p) :
    ∀ᶠ i in U, Irreducible (M.poly p i) ∧ (M.poly p i).totalDegree = p.totalDegree ∧
      ∀ s, (M.poly p i).degreeOf s = p.degreeOf s := by
  filter_upwards [M.ev_irreducible_lift (M.coeffLift p) (by simpa using hp),
    M.ev_support (M.coeffLift p)] with i hi hs
  rw [M.map_coeffLift] at hs
  refine ⟨hi,degree_support hs,fun s => ?_⟩
  simp only [degreeOf_eq_sup,poly,hs]

/-- An everywhere-irreducible roster: replace only exceptional unary rows by one coordinate. -/
theorem roster [Finite σ] (s : σ) (p : MvPolynomial σ E) (hp : Irreducible p) :
    ∃ Q : ∀ i, MvPolynomial σ (K i),
      (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ max p.totalDegree 1) ∧
      ∀ᶠ i in U, Q i = M.poly p i := by
  classical
  let good i := Irreducible (M.poly p i) ∧ (M.poly p i).totalDegree=p.totalDegree
  have hg : ∀ᶠ i in U, good i := (M.irreducible p hp).mono (fun i h => ⟨h.1,h.2.1⟩)
  refine ⟨fun i => if good i then M.poly p i else X s, fun i => ?_,?_⟩
  · dsimp only
    split_ifs with h
    · exact ⟨h.1,h.2.le.trans (le_max_left ..)⟩
    · exact ⟨(X_prime ..).irreducible,by simp⟩
  · exact hg.mono (fun i h => if_pos h)

end Rows

/-- Pull back scalar germs to a query filter and apply a field hom in each row. -/
def pull {I J k l : Type*} [Field k] [Field l] {U : Ultrafilter I} {V : Ultrafilter J}
    (r : J → I) (hr : Tendsto r V U) (e : k →+* l) :
    Germ (U:Filter I) k →+* Germ (V:Filter J) l where
  toFun a := Germ.map e (a.compTendsto r hr)
  map_one' := Germ.coe_eq.mpr <| .of_forall fun _ => e.map_one
  map_zero' := Germ.coe_eq.mpr <| .of_forall fun _ => e.map_zero
  map_add' a b := Germ.inductionOn₂ a b (fun _ _ => Germ.coe_eq.mpr <| .of_forall fun _ => e.map_add ..)
  map_mul' a b := Germ.inductionOn₂ a b (fun _ _ => Germ.coe_eq.mpr <| .of_forall fun _ => e.map_mul ..)

open scoped Polynomial.Bivariate

/-- `R[X][Y]` to the standard pair of coordinate slots, including evaluation over ANY extension. -/
lemma eval₂_equivMvPolynomial {S T : Type*} [CommSemiring S] [CommSemiring T]
    (f : S →+* T) (x y : T) (p : S[X][Y]) :
    MvPolynomial.eval₂ f ![x,y] (Polynomial.Bivariate.equivMvPolynomial S p) =
      Polynomial.eval₂ (Polynomial.eval₂RingHom f x) y p := by
  have h : (eval₂Hom f ![x,y]).comp (Polynomial.Bivariate.equivMvPolynomial S).toRingEquiv.toRingHom =
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f x) y := by
    ext <;> simp
  exact RingHom.congr_fun h p

/-- Simultaneous specialization of an irreducible static carrier. The family `Q`
comes from the *unary* filter; it works on every marked query filter along a
map `r`, with arbitrary overfield `l` for its coordinates. -/
theorem carrier {I k : Type*} [Field k] (U : Ultrafilter I)
    (p : (Germ (U:Filter I) k)[X][Y]) (hp : Irreducible p) :
    ∃ (D : ℕ) (Q : I → MvPolynomial (Fin 2) k),
      (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ D) ∧
      ∀ {J l : Type*} [Field l] (V : Ultrafilter J) (r : J → I) (hr : Tendsto r V U)
          (e : k →+* l) (x y : J → l),
        Polynomial.eval₂ (Polynomial.eval₂RingHom (pull r hr e) (Germ.ofFun x)) (Germ.ofFun y) p = 0 ↔
          ∀ᶠ j in V, MvPolynomial.eval₂ e ![x j,y j] (Q (r j)) = 0 := by
  classical
  let M := Rows.germ U k
  let P := Polynomial.Bivariate.equivMvPolynomial _ p
  obtain ⟨Q,hQ,hrep⟩ := M.roster (0:Fin 2) P ((MulEquiv.irreducible_iff _).mpr hp)
  refine ⟨_,Q,hQ,?_⟩
  intro J l _ V r hr e x y
  let N := Rows.germ V l
  have hC : ∀ a, N.mk' (fun j => e (a (r j))) = pull r hr e (M.mk' a) := fun _ => rfl
  have h := M.evaluate_zero_iff N r (fun _ => e) (pull r hr e) hC P (fun j => ![x j,y j])
  have hvec : (fun s => N.mk' (fun j => ![x j,y j] s)) = ![Germ.ofFun x,Germ.ofFun y] := by
    funext s; fin_cases s <;> rfl
  rw [hvec,show P = Polynomial.Bivariate.equivMvPolynomial _ p from rfl,eval₂_equivMvPolynomial] at h
  apply h.trans
  apply Filter.eventually_congr
  filter_upwards [hr.eventually hrep] with j hj
  rw [hj]

end Erdos104.PolynomialSpread
