import Submission.TangentMotion11
import Submission.CurveJetPlace11

/-! # A good ordinary tangent cannot occur in a pinned collinear quartet -/
namespace Erdos101.MovingPencil
open Polynomial TrivSqZeroExt TauCeti
open scoped Polynomial.Bivariate
variable {k R S : Type*} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

lemma bi_natural (φ : R →ₐ[k] S) (x y : R) (p : k[X][Y]) :
    φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  have h : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) := by
    apply (aevalAevalEquiv k S).symm.injective
    simp [aevalAevalEquiv_symm_apply]
  exact DFunLike.congr_fun h p

noncomputable abbrev cut (p : k[X][Y]) (m b : R) : R[X] :=
  aevalAeval (X : R[X]) (C m * X + C b) p

lemma map_cut (φ : R →ₐ[k] S) (p : k[X][Y]) (m b : R) :
    (cut p m b).map φ.toRingHom = cut p (φ m) (φ b) := by
  have h := bi_natural (Polynomial.mapAlgHom φ) (X : R[X]) (C m * X + C b) p
  simp only [map_add,map_mul,Polynomial.coe_mapAlgHom,Polynomial.map_X,Polynomial.map_C] at h
  exact h

lemma eval_cut (p : k[X][Y]) (m b z : R) :
    (cut p m b).eval z = aevalAeval z (m*z+b) p := by
  let φ := (aeval z : R[X] →ₐ[R] R).restrictScalars k
  have h := bi_natural φ (X : R[X]) (C m * X + C b) p
  have ex : φ X = z := aeval_X z
  have ec (r : R) : φ (C r) = r := aeval_C ..
  rw [map_add,map_mul,ec,ec,ex] at h
  exact h

/-- Conversion to the `slice` convention `eval₂ (mapRingHom _) (C m * X + C b)`. -/
lemma cut_as_slice (p : k[X][Y]) (m b : R) : cut p m b = p.eval₂ (mapRingHom (algebraMap k R)) (C m*X+C b) := by
  have e : (aevalAeval (X : R[X]) (C m*X+C b)).toRingHom =
      eval₂RingHom (mapRingHom (algebraMap k R)) (C m*X+C b) := by
    ext <;> simp
  exact DFunLike.congr_fun e p

/-- Conversion to the `point` convention `(p.map (aeval x).toRingHom).eval y`. -/
lemma bi_as_point (p : k[X][Y]) (x y : R) : aevalAeval x y p = (p.map (aeval x).toRingHom).eval y := by
  have e : (aevalAeval x y).toRingHom = (evalRingHom y).comp (mapRingHom (aeval (R:=k) x).toRingHom) := by
    ext <;> simp
  exact DFunLike.congr_fun e p

lemma fst_eval (x : DualNumber k) (p : k[X]) : (aeval x p).fst = p.eval x.fst := by
  simpa using (Polynomial.aeval_algHom_apply (fstHom k k k) x p).symm

lemma d_eval (p : k[X]) (x : DualNumber k) : (aeval x p).snd = p.derivative.eval x.fst * x.snd := by
  have step (f : k[X]) (hf : (aeval x f).snd = f.derivative.eval x.fst*x.snd) :
      (aeval x (f*X)).snd = (f*X).derivative.eval x.fst * x.snd := by
    simp only [map_mul,aeval_X,DualNumber.snd_mul,hf,fst_eval,derivative_mul,eval_add,
      eval_mul,eval_X,derivative_X,mul_one]
    ring
  induction p using Polynomial.induction_on with
  | C a => simp [algebraMap_eq_inl k k]
  | add p q h g => simp [h,g,add_mul]
  | monomial n a h =>
    rw [pow_succ,←mul_assoc]; exact step _ h

lemma fst_bieval (x y : DualNumber k) (p : k[X][Y]) :
    (aevalAeval x y p).fst = aevalAeval x.fst y.fst p := bi_natural (fstHom k k k) x y p

/-- Differential at `(x,y)` split into motion along the fixed line of slope `m`
through that point, and displacement normal to the fixed line. -/
lemma along_line (p : k[X][Y]) (x y : DualNumber k) (m b : k) (hy : y.fst = m*x.fst+b) :
    (aevalAeval x y p).snd = (cut p m b).derivative.eval x.fst * x.snd +
      aevalAeval x.fst y.fst p.derivative * (y.snd - m*x.snd) := by
  classical
  have along (f : k[X][Y]) : (cut f m b).eval x.fst = aevalAeval x.fst y.fst f := by
    rw [eval_cut,←hy]
  have H (f : k[X][Y]) (hf : (aevalAeval x y f).snd = (cut f m b).derivative.eval x.fst * x.snd +
      aevalAeval x.fst y.fst f.derivative * (y.snd-m*x.snd)) :
      (aevalAeval x y (f*Y)).snd = (cut (f*Y) m b).derivative.eval x.fst*x.snd +
        aevalAeval x.fst y.fst (f*Y).derivative * (y.snd-m*x.snd) := by
    have HC : cut (f*Y) m b = cut f m b * (C m*X+C b) := by simp [cut]
    rw [HC]
    simp only [map_mul,aevalAeval_Y,DualNumber.snd_mul,hf,fst_bieval,derivative_mul,
      eval_add,eval_mul,eval_C,eval_X,along,derivative_X,mul_one,derivative_C,add_zero,eval_zero,map_add]
    rw [←hy]; ring
  induction p using Polynomial.induction_on with
  | C p =>
    have hc : cut (C p) m b = p := by
      rw [cut,aevalAeval_C]; exact aeval_X_left_apply p
    rw [hc]; simp only [aevalAeval_C,d_eval,derivative_C,map_zero,zero_mul,add_zero]
  | add p q h g =>
    have hc : cut (p+q) m b = cut p m b + cut q m b := map_add _ _ _
    rw [hc,map_add,snd_add,h,g,derivative_add,derivative_add,eval_add,map_add]; ring
  | monomial n a h => rw [pow_succ,←mul_assoc]; exact H _ h


lemma vanishes_second {T : Type*} [CommRing T] {g : T[X]} {q : T}
    (hq : (X-C q)^3 ∣ g) : g.derivative.derivative.eval q = 0 := by
  obtain ⟨w,rfl⟩ := hq
  simp [pow_succ,derivative_mul]

/-- Let three distinct moving points with finite regular jets lie on a pencil
through `(s,t)`, and assume the first hits `q` on a smooth ordinary tangent.
If every other branch of the three prescribed curves on that line is transverse,
then at least one of their horizontal velocities vanishes. The comparison curves
may be unequal; a double root on them must be the original ordinary tangency. -/
theorem quartet_collision [IsDomain R] (J : R →ₐ[k] DualNumber k)
    (s t m q : k) (u : R) (x y : Fin 3 → R) (p : Fin 3 → k[X][Y])
    (hx : Function.Injective x) (line : ∀ i, y i = u*(x i-algebraMap k R s)+algebraMap k R t)
    (onp : ∀ i, aevalAeval (x i) (y i) (p i) = 0)
    (hm : (J u).fst = m) (hq : (J (x 0)).fst = q) (hoff : q ≠ s)
    (hys : aevalAeval q (m*q+(t-m*s)) (p 0).derivative ≠ 0)
    (tan : (cut (p 0) m (t-m*s)).derivative.eval q = 0)
    (ord : (cut (p 0) m (t-m*s)).derivative.derivative.eval q ≠ 0)
    (simple : ∀ i z, (cut (p i) m (t-m*s)).eval z = 0 →
      (cut (p i) m (t-m*s)).derivative.eval z = 0 → z = q ∧ p i = p 0)
    (imm : ∀ i, (J (x i)).snd ≠ 0) : False := by
  let z := fun i => (J (x i)).fst
  let w := fun i => (J (y i)).fst
  have yv (i) : J (y i) = J u * (J (x i) - algebraMap k (DualNumber k) s) + algebraMap k _ t := by
    rw [line,map_add,map_mul,map_sub,J.commutes,J.commutes]
  have wy (i) : w i = m*z i+(t-m*s) := by
    dsimp [w,z]; rw [yv]
    simp only [fst_add,fst_mul,fst_sub,algebraMap_eq_inl k k,fst_inl,hm]; ring
  have dy (i) : (J (y i)).snd - m*(J (x i)).snd = (J u).snd*(z i-s) := by
    dsimp [z]; rw [yv]
    simp only [snd_add,DualNumber.snd_mul,fst_sub,snd_sub,algebraMap_eq_inl k k,
      fst_inl,snd_inl,sub_zero,add_zero,hm]; ring
  have hJ (i) : aevalAeval (J (x i)) (J (y i)) (p i) = 0 := by rw [←bi_natural J,onp,map_zero]
  have vel (i) := along_line (p i) (J (x i)) (J (y i)) m (t-m*s) (wy i)
  have vi (i) : (cut (p i) m (t-m*s)).derivative.eval (z i) * (J (x i)).snd +
      aevalAeval (z i) (w i) (p i).derivative * ((J u).snd * (z i-s)) = 0 := by
    rw [←dy]; exact (vel i).symm.trans (congrArg snd (hJ i))
  have hit (i) : (cut (p i) m (t-m*s)).eval (z i) = 0 := by
    rw [eval_cut,←wy]; exact (fst_bieval ..).symm.trans (congrArg fst (hJ i))
  have hq' : z 0 = q := hq
  have v0 := vi 0
  rw [wy,hq',tan,zero_mul,zero_add] at v0
  have du := ((mul_eq_zero.mp ((mul_eq_zero.mp v0).resolve_left hys)).resolve_right (sub_ne_zero.mpr hoff))
  have stop (i) : (cut (p i) m (t-m*s)).derivative.eval (z i) = 0 := by
    have h := vi i; rw [du,zero_mul,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (imm i)
  have same (i) := simple i _ (hit i) (stop i)
  let b := algebraMap k R t - u*algebraMap k R s
  let sp := (fstHom k k k).comp J
  have eqB : sp b = t-m*s := by dsimp [b,sp]; simp [hm,algebraMap_eq_inl k k]
  have root (i) : (cut (p 0) u b).IsRoot (x i) := by
    rw [Polynomial.IsRoot,eval_cut,←(same i).2]
    have e : u*x i+b = y i := by rw [line]; dsimp [b]; ring
    rw [e,onp]
  have h := TangentMotion.specialize_three sp.toRingHom (cut (p 0) u b) (hx.ne (by decide : (0:Fin 3) ≠ 1))
    (hx.ne (by decide : (0:Fin 3) ≠ 2)) (hx.ne (by decide : (1:Fin 3) ≠ 2))
    (root 0) (root 1) (root 2) ((same 0).1) ((same 1).1) ((same 2).1)
  have mu : sp u = m := hm
  rw [map_cut,eqB,mu] at h
  exact ord (vanishes_second h)


section Places
open CurveJetPlace
variable {F : Type*} [Field F] [Algebra k F] [IsAlgClosed k]

/-- For *any* time, even a pole of an affine coordinate, the reduced point lies on
a reduced pencil line. Encode its projective residue by a forbidden finite point
or by a forbidden slope, whichever chart contains it. Uniformly two tests suffice. -/
theorem bad_time_tag (hF : IsFunctionField k F) (P : Place k F) (x y : F) :
    ∃ (w : k × k) (v : k), ∀ (s t : k) (u : F) (hu : u ∈ P.integers),
    y = u * (x-algebraMap k F s) + algebraMap k F t →
    let m := specialize hF P ⟨u,hu⟩
    w.2 = m*w.1+(t-m*s) ∨ m=v := by
  classical
  let V : Fin 3 → F := ![x,y,1]
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => P.valuation (V j)) Finset.univ_nonempty
  have ho : 1 ≤ P.valuation (V j) := by simpa [V] using hj 2 (Finset.mem_univ _)
  have hp : 0 < P.valuation (V j) := zero_lt_one.trans_le ho
  have hn : V j ≠ 0 := fun z => by rw [z,map_zero] at hp; exact (lt_irrefl _ hp)
  have good (i : Fin 3) : V i / V j ∈ P.integers :=
    P.mem_integers_iff.mpr (by simp only [map_div₀]; exact (div_le_one₀ hp).mpr (hj i (Finset.mem_univ _)))
  let a (i) : P.integers := ⟨V i / V j, good i⟩
  let r (i) := specialize hF P (a i)
  have ja : a j = 1 := Subtype.ext (div_self hn)
  have jr : r j = 1 := by change specialize hF P (a j) = 1; rw [ja,map_one]
  refine ⟨(r 0/r 2,r 1/r 2),r 1/r 0,?_⟩
  intro s t u hu h
  let m := specialize hF P ⟨u,hu⟩
  have e : (a 1) = (⟨u,hu⟩:P.integers) * (a 0-algebraMap k P.integers s * a 2) + algebraMap k P.integers t * a 2 := by
    apply Subtype.ext
    change y/V j = u*(x/V j - algebraMap k F s * (1/V j)) + algebraMap k F t * (1/V j)
    rw [h]; ring
  have red := congrArg (specialize hF P) e
  change r 1 = _ at red
  simp only [map_add,map_mul,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply] at red
  change r 1 = m*(r 0-s*r 2)+t*r 2 at red
  change r 1 / r 2 = m * (r 0 / r 2) + (t-m*s) ∨ m = r 1 / r 0
  by_cases hz : r 2 = 0
  · rw [hz,mul_zero,sub_zero,mul_zero,add_zero] at red
    have hx : r 0 ≠ 0 := by
      intro h0; have h1 : r 1 = 0 := by simp [red,h0]
      have hZ : ∀ j' : Fin 3, r j' = 0 := by intro j'; fin_cases j' <;> assumption
      exact zero_ne_one ((hZ j).symm.trans jr)
    exact Or.inr ((eq_div_iff hx).mpr red.symm)
  · left; field_simp [hz]; linear_combination red

/-- A finite exceptional place family for one label admits two finite static
lists of forbidden features. If the tangent misses these features, a slope
regular there can specialize to the tangent only at a nonexceptional place. -/
theorem avoid_tagged (hF : IsFunctionField k F) (bad : Finset (Place k F)) (x y : F) :
    ∃ (W : Finset (k × k)) (V : Finset k), W.card ≤ bad.card ∧ V.card ≤ bad.card ∧
    ∀ (P : Place k F) (s t : k) (u : F) (hu : u ∈ P.integers),
      y = u*(x-algebraMap k F s)+algebraMap k F t →
      let m := specialize hF P ⟨u,hu⟩
      (∀ w ∈ W, w.2 ≠ m*w.1+(t-m*s)) → m ∉ V → P ∉ bad := by
  classical
  choose w v h using (fun P : Place k F => bad_time_tag hF P x y)
  refine ⟨bad.image w,bad.image v,Finset.card_image_le,Finset.card_image_le,?_⟩
  intro P s t u hu line m hW hV hP
  rcases h P s t u hu line with hw | hv
  · exact hW (w P) (Finset.mem_image_of_mem w hP) hw
  · exact hV (by rw [show m = v P from hv]; exact Finset.mem_image_of_mem v hP)

omit [IsAlgClosed k] in
/-- Match the two evaluation conventions used for an implicit plane curve. -/
lemma beval_symm (x y : R) (Q : MvPolynomial (Fin 2) k) :
    aevalAeval x y ((Bivariate.equivMvPolynomial k).symm Q) = MvPolynomial.aeval ![x,y] Q := by
  have e : (aevalAeval x y).comp (Bivariate.equivMvPolynomial k).symm.toAlgHom =
      MvPolynomial.aeval ![x,y] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  exact DFunLike.congr_fun e Q

lemma place_above (hF : IsFunctionField k F) (x y : F) (q z : k) (p : k[X][Y])
    (hn : x ≠ algebraMap k F q) (generate : ∀ f : k[X][Y], aevalAeval x y f = 0 → p ∣ f)
    (onp : aevalAeval q z p = 0) :
    ∃ (P : Place k F) (hx : x ∈ P.integers) (hy : y ∈ P.integers),
      specialize hF P ⟨x,hx⟩ = q ∧ specialize hF P ⟨y,hy⟩ = z := by
  have rs (Q : MvPolynomial (Fin 2) k) (r : MvPolynomial.aeval ![x,y] Q = 0) :
      MvPolynomial.aeval ![q,z] Q = 0 := by
    rw [←beval_symm] at r ⊢
    obtain ⟨w,h⟩ := generate _ r
    rw [h,map_mul,onp,zero_mul]
  obtain ⟨P,hP,h⟩ := point_place hF ![x,y] ![q,z] ⟨0,hn⟩ rs
  exact ⟨P,hP 0,hP 1,h 0,h 1⟩

lemma denominator_unit (hF : IsFunctionField k F) (P : Place k F) {x : F} (hx : x ∈ P.integers)
    {s : k} (hn : specialize hF P ⟨x,hx⟩ ≠ s) :
    P.valuation (x-algebraMap k F s) = 1 := by
  let d : P.integers := (⟨x,hx⟩ : P.integers)-algebraMap k P.integers s
  have nz : specialize hF P d ≠ 0 := by simpa [d] using sub_ne_zero.mpr hn
  exact le_antisymm (P.mem_integers_iff.mp d.property) (le_of_not_gt (mt (spec_zero_iff hF P d).mpr nz))

/-- At a place where one trajectory reaches the contact different from the
static center, the pencil slope is regular regardless of its critical time
status, and reduces to the desired `m`. Once both coordinates are good jets
the slope itself is a jet. This order avoids a circular test on `u`. -/
lemma recover_slope (hF : IsFunctionField k F) (P : Place k F) (s t m q : k) (u x y : F)
    (hx : x ∈ P.integers) (hy : y ∈ P.integers) (xq : specialize hF P ⟨x,hx⟩ = q)
    (yq : specialize hF P ⟨y,hy⟩ = m*q+(t-m*s)) (hoff : q ≠ s)
    (line : y = u*(x-algebraMap k F s)+algebraMap k F t) :
    ∃ hu : u ∈ P.integers, specialize hF P ⟨u,hu⟩ = m ∧
      ∀ D : Derivation k F F, x ∈ jetDomain P D → y ∈ jetDomain P D → u ∈ jetDomain P D := by
  have val := denominator_unit hF P hx (s:=s) (xq ▸ hoff)
  have ne : x-algebraMap k F s ≠ 0 := fun z => by rw [z,map_zero] at val; exact zero_ne_one val
  have eq : u = (y-algebraMap k F t)*(x-algebraMap k F s)⁻¹ := by rw [line]; field_simp; ring
  have hu : u ∈ P.integers := by
    rw [eq]
    exact P.integers.toSubring.mul_mem (P.integers.toSubring.sub_mem hy (P.algebraMap_mem_integers t))
      (P.mem_integers_iff.mpr (by rw [map_inv₀,val,inv_one]))
  refine ⟨hu,?_,?_⟩
  · have e : (⟨y,hy⟩:P.integers) = ⟨u,hu⟩ * ((⟨x,hx⟩:P.integers)-algebraMap k P.integers s) + algebraMap k P.integers t := Subtype.ext line
    have r := congrArg (specialize hF P) e
    rw [yq,map_add,map_mul,map_sub,xq,AlgHom.commutes,AlgHom.commutes] at r
    change m*q+(t-m*s) = _*(q-s)+t at r
    apply mul_right_cancel₀ (sub_ne_zero.mpr hoff)
    linear_combination -r
  · intro D hX hY; rw [eq]
    apply (jetDomain P D).mul_mem ((jetDomain P D).sub_mem hY ((jetDomain P D).algebraMap_mem t))
    exact inv_mem_jetDomain P D ((jetDomain P D).sub_mem hX ((jetDomain P D).algebraMap_mem s)) val

/-- Finite forbidden points and slopes protecting a single trajectory against
all of its own exceptional times. Chosen once per label, before seeing the
center, tangent, partner positions, or place. -/
structure Guard (hF : IsFunctionField k F) (D : Derivation k F F) (x y : F) where
  points : Finset (k × k)
  slopes : Finset k
  protects : ∀ (P : Place k F) (s t : k) (u : F) (hu : u ∈ P.integers),
    y = u*(x-algebraMap k F s)+algebraMap k F t →
    let m := specialize hF P ⟨u,hu⟩
    (∀ w ∈ points, w.2 ≠ m*w.1+(t-m*s)) → m ∉ slopes →
      ∃ (hx : x ∈ jetDomain P D) (_hy : y ∈ jetDomain P D), (locJet hF P D ⟨x,hx⟩).snd ≠ 0

/-- With a fixed finite constant-linear catalogue of homogeneous section
coordinates, all labels admit guards of a common standard size. -/
theorem bounded_guards (hF : IsFunctionField k F) (D : Derivation k F F)
    {ι : Type*} [Fintype ι] (seed : ι → F) : ∃ C : ℕ, ∀ (a b c : F),
    a ∈ Submodule.span k (Set.range seed) → b ∈ Submodule.span k (Set.range seed) →
    c ∈ Submodule.span k (Set.range seed) → c ≠ 0 → D (a/c) ≠ 0 →
    ∃ L : Guard hF D (a/c) (b/c), L.points.card ≤ C ∧ L.slopes.card ≤ C := by
  obtain ⟨C,hC⟩ := uniform_critical hF D seed
  refine ⟨C,?_⟩; intro a b c ha hb hc hne hd
  obtain ⟨bad,hbad,hreg⟩ := hC a b c ha hb hc hne hd
  obtain ⟨W,V,hW,hV,h⟩ := avoid_tagged hF bad (a/c) (b/c)
  refine ⟨⟨W,V,?_⟩, hW.trans hbad, hV.trans hbad⟩
  intro P s t u hu line m h₁ h₂; exact hreg P (h P s t u hu line h₁ h₂)

/-- Local visiting endgame on the true function field. Three distinct moving
positions on one pencil through `(s,t)` cannot have an available ordinary tangent
on their first curve with simple intersections elsewhere, once that line evades
per-position guards. The base may have any genus, and the trajectories may
have poles or singularities; all bad-place quantifiers are internal here. -/
theorem guarded_contradiction (hF : IsFunctionField k F) (D : Derivation k F F)
    (s t m q : k) (u : F) (x y : Fin 3 → F) (p : Fin 3 → k[X][Y]) (L : ∀ i, Guard hF D (x i) (y i))
    (hx : Function.Injective x) (line : ∀ i, y i = u*(x i-algebraMap k F s)+algebraMap k F t)
    (onp : ∀ i, aevalAeval (x i) (y i) (p i) = 0)
    (hn : x 0 ≠ algebraMap k F q) (generate : ∀ f : k[X][Y], aevalAeval (x 0) (y 0) f = 0 → p 0 ∣ f)
    (hoff : q ≠ s) (onq : (cut (p 0) m (t-m*s)).eval q = 0)
    (hys : (cut (p 0).derivative m (t-m*s)).eval q ≠ 0)
    (tan : (cut (p 0) m (t-m*s)).derivative.eval q = 0)
    (ord : (cut (p 0) m (t-m*s)).derivative.derivative.eval q ≠ 0)
    (simple : ∀ i z, (cut (p i) m (t-m*s)).eval z = 0 →
      (cut (p i) m (t-m*s)).derivative.eval z = 0 → z = q ∧ p i = p 0)
    (hp : ∀ i w, w ∈ (L i).points → w.2 ≠ m*w.1+(t-m*s)) (hv : ∀ i, m ∉ (L i).slopes) : False := by
  rw [eval_cut] at onq hys
  obtain ⟨P,hX₀,hY₀,xf,yf⟩ := place_above hF (x 0) (y 0) q _ (p 0) hn generate onq
  obtain ⟨hu,hm,hjet⟩ := recover_slope hF P s t m q u (x 0) (y 0) hX₀ hY₀ xf yf hoff (line 0)
  have good (i) := (L i).protects P s t u hu (line i)
  simp only [hm] at good
  choose hX hY him using fun i => good i (hp i) (hv i)
  let xc (i) : jetDomain P D := ⟨x i,hX i⟩
  let yc (i) : jetDomain P D := ⟨y i,hY i⟩
  let uc : jetDomain P D := ⟨u,hjet D (hX 0) (hY 0)⟩
  have hxm : Function.Injective xc := fun i j h => hx (congrArg Subtype.val h)
  have hline (i) : yc i = uc*(xc i-algebraMap k _ s)+algebraMap k _ t := Subtype.ext (line i)
  have hp' (i) : aevalAeval (xc i) (yc i) (p i) = 0 := by
    apply Subtype.ext; change (jetDomain P D).val (aevalAeval (xc i) (yc i) (p i)) = 0
    exact (bi_natural (jetDomain P D).val (xc i) (yc i) (p i)).trans (onp i)
  exact quartet_collision (locJet hF P D) s t m q uc xc yc p hxm hline hp' hm xf hoff hys
    tan ord simple him
end Places

end Erdos101.MovingPencil
#print axioms Erdos101.MovingPencil.along_line
#print axioms Erdos101.MovingPencil.quartet_collision
#print axioms Erdos101.MovingPencil.avoid_tagged
#print axioms Erdos101.MovingPencil.bounded_guards
#print axioms Erdos101.MovingPencil.guarded_contradiction
