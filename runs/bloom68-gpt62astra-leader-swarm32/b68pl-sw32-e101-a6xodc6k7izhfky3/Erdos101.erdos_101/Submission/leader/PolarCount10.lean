import Submission.PlaneOverlap10

/-! # Uniform polar avoidance at residual centers of tangents

For a fixed irreducible plane curve, a moving tangent from the generic model
is neither of fixed slope nor incident to a fixed affine point. Evaluating
polars at this generic point proves nondivisibility by the curve equation.
The affine intersection bound then bounds *all* centers on any tangent that
hits a forbidden point or has a forbidden slope. In particular different
finite exceptional lists supplied per moving label need not be internally
parameterized. -/

namespace Erdos101.PolarCount
open Polynomial Finset Erdos101.PlaneOverlap
open scoped Polynomial.Bivariate Classical
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

noncomputable def width (f : k[X][Y]) : ℕ := max f.natDegree (f.support.sup fun i ↦ (f.coeff i).natDegree)
lemma bounded_width (f : k[X][Y]) : Bounded (width f) f := by
  classical
  refine ⟨le_max_left ..,fun i ↦ ?_⟩
  by_cases h : i ∈ f.support
  · exact (Finset.le_sup (f := fun t ↦ (f.coeff t).natDegree) h).trans (le_max_right ..)
  · rw [notMem_support_iff.mp h,natDegree_zero]; exact Nat.zero_le _

lemma mono {f : k[X][Y]} {d e : ℕ} (hd : Bounded d f) (h : d ≤ e) : Bounded e f :=
  ⟨hd.1.trans h,fun i ↦ (hd.2 i).trans h⟩
lemma bound_add {f g : k[X][Y]} {d : ℕ} (hf : Bounded d f) (hg : Bounded d g) : Bounded d (f+g) :=
  ⟨natDegree_add_le_of_degree_le hf.1 hg.1,fun i ↦ by rw [coeff_add]; exact natDegree_add_le_of_degree_le (hf.2 _) (hg.2 _)⟩
lemma bound_scale (x : k) {f : k[X][Y]} {d : ℕ} (hf : Bounded d f) : Bounded d (CC x * f) :=
  ⟨(natDegree_C_mul_le _ _).trans hf.1,fun i ↦ by rw [CC,coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (hf.2 _)⟩

/-- `fx` and `fy` can be presented in any polynomial chart giving the
coordinate-gradient values. -/
noncomputable def pPoint (fx fy : k[X][Y]) (P : k × k) : k[X][Y] :=
  (C X * fx + Y * fy) + CC (-P.1) * fx + CC (-P.2) * fy
noncomputable def pSlope (fx fy : k[X][Y]) (t : k) : k[X][Y] := fx + CC t * fy

noncomputable def constant (f fx fy : k[X][Y]) : ℕ :=
  max 2 (max (width f) (max (width fx) (max (width fy) (width (C X * fx + Y*fy)))))

lemma all_bounded (f fx fy : k[X][Y]) (P : k × k) (t : k) :
    let d := constant f fx fy
    2 ≤ d ∧ Bounded d f ∧ Bounded d (pPoint fx fy P) ∧ Bounded d (pSlope fx fy t) := by
  dsimp only
  have hf : Bounded (constant f fx fy) f := mono (bounded_width _) (by unfold constant; omega)
  have hfx : Bounded (constant f fx fy) fx := mono (bounded_width _) (by unfold constant; omega)
  have hfy : Bounded (constant f fx fy) fy := mono (bounded_width _) (by unfold constant; omega)
  have h : Bounded (constant f fx fy) (C X * fx + Y*fy) := mono (bounded_width _) (by unfold constant; omega)
  exact ⟨le_max_left ..,hf,bound_add (bound_add h (bound_scale _ hfx)) (bound_scale _ hfy),bound_add hfx (bound_scale _ hfy)⟩

/-- The input is available from the generic ordinary tangent. The point
`(u,v)` can be in any suitable extension field `L` of `k`. -/
structure Generic (f fx fy : k[X][Y]) (L : Type*) [Field L] [Algebra k L] where
  u : L
  v : L
  m : L
  b : L
  on_curve : aevalAeval u v f = 0
  dy : aevalAeval u v fy ≠ 0
  tangent : aevalAeval u v fx + m * aevalAeval u v fy = 0
  online : v=m*u+b
  noPoint : ∀ x y : k, m*algebraMap k L x + b ≠ algebraMap k L y
  noSlope : ∀ t : k, m ≠ algebraMap k L t

private lemma no_dvd (x y : L) (f g : k[X][Y]) (hf : aevalAeval x y f = 0) (hg : aevalAeval x y g ≠ 0) : ¬ f ∣ g := by
  rintro ⟨r,rfl⟩; apply hg; rw [map_mul,hf,zero_mul]

lemma pPoint_nd {f fx fy : k[X][Y]} (g : Generic f fx fy L) (P : k × k) : ¬f ∣ pPoint fx fy P := by
  apply no_dvd g.u g.v _ _ g.on_curve
  intro h
  simp only [pPoint,map_add,map_mul,aevalAeval_Y,CC,aevalAeval_C,aeval_X,aeval_C,map_neg] at h
  let Y' := aevalAeval g.u g.v fy
  have hw : (g.m * algebraMap k L P.1 + g.b - algebraMap k L P.2)*Y'=0 := by
    change _ * aevalAeval g.u g.v fy = 0
    linear_combination h - (g.u - algebraMap k L P.1)*g.tangent - aevalAeval g.u g.v fy * g.online
  exact g.noPoint P.1 P.2 (sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right g.dy))

lemma pSlope_nd {f fx fy : k[X][Y]} (g : Generic f fx fy L) (t : k) : ¬f ∣ pSlope fx fy t := by
  apply no_dvd g.u g.v _ _ g.on_curve
  intro h
  simp only [pSlope,map_add,map_mul,CC,aevalAeval_C,aeval_C] at h
  have hw : (g.m - algebraMap k L t)*aevalAeval g.u g.v fy=0 := by linear_combination g.tangent-h
  exact g.noSlope t (sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right g.dy))

/-- A smooth affine tangent with finite slope `m`. -/
def Tangent (f fx fy : k[X][Y]) (q : k × k) (m : k) : Prop :=
  f.evalEval q.1 q.2=0 ∧ fy.evalEval q.1 q.2≠0 ∧ fx.evalEval q.1 q.2+m*fy.evalEval q.1 q.2=0

def Through (q : k × k) (m : k) (x : k × k) : Prop := x.2-q.2=m*(x.1-q.1)

lemma point_vanish {f fx fy : k[X][Y]} {q P : k × k} {m : k} (h : Tangent f fx fy q m) (hp : Through q m P) :
    (pPoint fx fy P).evalEval q.1 q.2=0 := by
  change P.2-q.2=m*(P.1-q.1) at hp
  simp only [pPoint,evalEval,eval_add,eval_mul,eval_C,eval_X,CC]
  linear_combination (q.1-P.1)*h.2.2 - fy.evalEval q.1 q.2*hp

lemma slope_vanish {f fx fy : k[X][Y]} {q : k × k} {m : k} (h : Tangent f fx fy q m) :
    (pSlope fx fy m).evalEval q.1 q.2=0 := by
  simpa only [pSlope,evalEval,eval_add,eval_mul,eval_C,CC] using h.2.2

#print axioms pPoint_nd

abbrev Guard (k : Type*) := (k × k) ⊕ k

def Hits (q : k × k) (m : k) : Guard k → Prop := Sum.elim (Through q m) (m = ·)

lemma slope_unique {f fx fy : k[X][Y]} {q : k × k} {m n : k}
    (hm : Tangent f fx fy q m) (hn : Tangent f fx fy q n) : m=n := by
  apply sub_eq_zero.mp
  have hh : (m-n)*fy.evalEval q.1 q.2=0 := by linear_combination hm.2.2-hn.2.2
  exact (mul_eq_zero.mp hh).resolve_right hm.2.1

theorem guard_tangent_points {f fx fy : k[X][Y]} (g : Generic f fx fy L) (hf : Irreducible f)
    (hn : 1 < f.natDegree) (c : Guard k) (S : Finset (k × k))
    (ht : ∀ z ∈ S, ∃ m, Tangent f fx fy z m ∧ Hits z m c) :
    S.card ≤ 2*(constant f fx fy)^3 := by
  classical
  cases c with
  | inl P =>
    obtain ⟨_,hF,hP,_⟩ := all_bounded f fx fy P 0
    apply one_sided f (pPoint fx fy P) _ hF hP hf (by omega) (pPoint_nd g P)
    intro z hz; obtain ⟨m,hm,hmp⟩ := ht z hz; exact ⟨hm.1,point_vanish hm hmp⟩
  | inr t =>
    obtain ⟨_,hF,_,hs⟩ := all_bounded f fx fy 0 t
    apply one_sided f (pSlope fx fy t) _ hF hs hf (by omega) (pSlope_nd g t)
    intro z hz; obtain ⟨m,hm,hmt⟩ := ht z hz; change m=t at hmt; subst m
    exact ⟨hm.1,slope_vanish hm⟩

noncomputable def eqLine (m b : k) : k[X][Y] := Y - C (C m * X + C b)

lemma line_bound (m b : k) : Bounded 1 (eqLine m b) := by
  have h : (C m * X + C b).natDegree ≤ 1 := natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le m X).trans (by simp)) (by simp)
  refine ⟨(natDegree_X_sub_C _).le,fun i ↦ ?_⟩
  rw [eqLine,coeff_sub]; apply (natDegree_sub_le _ _).trans; apply max_le
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · exact h
    · simp

lemma line_nodiv {f : k[X][Y]} (hn : 1 < f.natDegree) (m b : k) : ¬ f ∣ eqLine m b := by
  intro h
  have := natDegree_le_of_dvd h (X_sub_C_ne_zero _)
  rw [eqLine,natDegree_X_sub_C] at this; omega

lemma line_vanish {q A : k × k} {m : k} (h : Through q m A) :
    (eqLine m (q.2-m*q.1)).evalEval A.1 A.2=0 := by
  change A.2-q.2=m*(A.1-q.1) at h
  simp only [eqLine,evalEval,eval_sub,eval_X,eval_C,eval_add,eval_mul]; linear_combination h

/-- Fixing one forbidden point or slope, all centers lying on its problematic
tangents form a uniformly bounded set, even if each center has many different
tangents to choose from. -/
theorem guard_centers {f fx fy : k[X][Y]} (g : Generic f fx fy L) (hf : Irreducible f)
    (hn : 1 < f.natDegree) (c : Guard k) (S : Finset (k × k))
    (hon : ∀ A ∈ S, f.evalEval A.1 A.2=0)
    (ht : ∀ A ∈ S, ∃ z m, Tangent f fx fy z m ∧ Through z m A ∧ Hits z m c) :
    S.card ≤ (2*(constant f fx fy)^3)^2 := by
  classical
  choose! z m htan hth hhit using ht
  let d := constant f fx fy
  let B := 2*d^3
  have him : (S.image z).card ≤ B := guard_tangent_points g hf hn c _ (by
    intro Z hZ; obtain ⟨A,hA,rfl⟩ := mem_image.mp hZ; exact ⟨_,htan A hA,hhit A hA⟩)
  have hh : S.card ≤ B*(S.image z).card := by
    apply card_le_mul_card_image (f := z)
    intro Z hZ; obtain ⟨A,hA,rfl⟩ := mem_image.mp hZ
    obtain ⟨hd,hF,_,_⟩ := all_bounded f fx fy 0 0
    let b := (z A).2 - m A * (z A).1
    apply one_sided f (eqLine (m A) b) d hF (mono (line_bound _ _) (by dsimp [d]; omega)) hf (by omega) (line_nodiv hn (m A) b)
    intro x hx; obtain ⟨hxs,hxz⟩ := mem_filter.mp hx
    have htx := htan x hxs
    rw [hxz] at htx
    have heqm := slope_unique htx (htan A hA)
    have hthx := hth x hxs
    rw [hxz,heqm] at hthx
    exact ⟨hon x hxs,line_vanish hthx⟩
  exact hh.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ him)

/-- One list of exceptional places can give both forbidden affine points and
forbidden slopes. Bound ALL residual centers with *any* forbidden tangent,
not just centers lacking a particular per-label choice. -/
theorem bad_centers {f fx fy : k[X][Y]} (g : Generic f fx fy L) (hf : Irreducible f)
    (hn : 1 < f.natDegree) (guards : Finset (Guard k)) (S : Finset (k × k))
    (hon : ∀ A ∈ S, f.evalEval A.1 A.2=0)
    (ht : ∀ A ∈ S, ∃ c ∈ guards, ∃ z m, Tangent f fx fy z m ∧ Through z m A ∧ Hits z m c) :
    S.card ≤ guards.card * (2*(constant f fx fy)^3)^2 := by
  classical
  let part := fun c ↦ S.filter fun A ↦ ∃ z m, Tangent f fx fy z m ∧ Through z m A ∧ Hits z m c
  calc
    _ ≤ (guards.biUnion part).card := by
      apply card_le_card; intro A hA; obtain ⟨c,hc,h⟩ := ht A hA
      exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hA,h⟩⟩
    _ ≤ _ := card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun c _ ↦ guard_centers g hf hn c _
      (fun A hA ↦ hon A (mem_filter.mp hA).1) (fun _ hA ↦ (mem_filter.mp hA).2)))

#print axioms bad_centers

/- ## Adapters to the slice polynomial of the generic tangent construction -/

section Slice
variable {A : Type*} [Field A] [Algebra k A]

noncomputable def dX : Derivation k k[X][Y] k[X][Y] :=
  PolynomialModule.equivPolynomialSelf.compDer (derivative'.mapCoeffs)
lemma dX_C (p : k[X]) : dX (C p) = C p.derivative := by
  simp [dX]
lemma dX_Y : dX (Y : k[X][Y]) = 0 := by
  simp [dX]
noncomputable def sliceH (m b : A) : k[X][Y] →+* A[X] := eval₂RingHom (mapRingHom (algebraMap k A)) (C m * X + C b)
lemma sliceH_C (p : k[X]) (m b : A) : sliceH m b (C p) = p.map (algebraMap k A) := by simp [sliceH]
lemma sliceH_Y (m b : A) : sliceH (k:=k) m b Y = C m * X + C b := by simp [sliceH]
lemma deriv_sliceH (p : k[X][Y]) (m b : A) :
    (sliceH m b p).derivative = sliceH m b (dX p) + C m * sliceH m b p.derivative := by
  induction p using Polynomial.induction_on with
  | C a => simp [sliceH_C,dX_C,derivative_map]
  | add p q hp hq => simp only [map_add,hp,hq,mul_add]; ring
  | monomial n a hi =>
    let h := C a * (Y : k[X][Y])^n
    rw [show C a * (Y : k[X][Y])^(n+1) = h*Y by dsimp [h]; rw [pow_succ,mul_assoc]]
    have hi' : derivative (sliceH m b h) = sliceH m b (dX h) + C m * sliceH m b (derivative h) := hi
    have hs : dX (h*Y) = Y * dX h := by rw [Derivation.leibniz,dX_Y,smul_zero,zero_add,smul_eq_mul]
    rw [hs,derivative_mul,derivative_X,mul_one]
    simp only [map_add,map_mul,sliceH_Y,derivative_mul,hi',derivative_C,derivative_X]
    ring
lemma eval_sliceH (p : k[X][Y]) (m b x : A) :
    (sliceH m b p).eval x = aevalAeval x (m*x+b) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval_add,hp,hq,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul,map_pow,sliceH_C,sliceH_Y,eval_mul,eval_pow,eval_add,eval_C,eval_X,aevalAeval_Y,aevalAeval_C,eval_map,aeval_def]

lemma eval_deriv_slice (p : k[X][Y]) (m b x : A) :
    (sliceH m b p).derivative.eval x = aevalAeval x (m*x+b) (dX p) + m*aevalAeval x (m*x+b) p.derivative := by
  rw [deriv_sliceH,eval_add,eval_mul,eval_C,eval_sliceH,eval_sliceH]

end Slice
/-- A `sliceH` is definitionally the standard `slice` in the generic tangent API. -/
lemma sliceH_eq (p : k[X][Y]) (m b : L) :
    sliceH m b p = p.eval₂ (mapRingHom (algebraMap k L)) (C m*X+C b) := rfl

noncomputable abbrev rawPoint (p : k[X][Y]) (x y : L) := (p.map (aeval x).toRingHom).eval y
lemma rawPoint_eq (p : k[X][Y]) (x y : L) : rawPoint p x y = aevalAeval x y p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [rawPoint,Polynomial.map_add,eval_add,map_add] at *; rw [hp,hq]
  | monomial n a => rw [← C_mul_X_pow_eq_monomial]; simp [rawPoint]

/-- Packaging the ordinary generic tangent, with no rational point or slope. -/
def genericOfSlice (f : k[X][Y]) (m b q : L)
    (onq : (sliceH m b f).eval q=0) (dy : rawPoint f.derivative q (m*q+b) ≠ 0)
    (tan : (sliceH m b f).derivative.eval q=0)
    (noPoint : ∀ x y : k, m*algebraMap k L x+b ≠ algebraMap k L y)
    (noSlope : ∀ t : k, m ≠ algebraMap k L t) : Generic f (dX f) f.derivative L where
  u := q
  v := m*q+b
  m := m
  b := b
  on_curve := (eval_sliceH ..).symm.trans onq
  dy := by rwa [←rawPoint_eq]
  tangent := (eval_deriv_slice ..).symm.trans tan
  online := rfl
  noPoint := noPoint
  noSlope := noSlope

private lemma finite_of_sample_bound {X : Type*} (U : Set X) (B : ℕ)
    (hb : ∀ T : Finset X, (T : Set X) ⊆ U → T.card ≤ B) : U.Finite := by
  by_contra hn
  obtain ⟨T,hs,he⟩ := Set.Infinite.exists_subset_card_eq hn (B+1)
  have := hb T hs; omega

/-- For a fixed irreducible curve and arbitrary finite per-label guard lists,
there is a uniformly bounded catalog `bad` of centers on the curve, outside
which *every* affine tangent with nonzero vertical partial avoids all guards.
The cardinal coefficient depends only on the fixed curve. -/
theorem catalog {f : k[X][Y]} (hf : Irreducible f) (hn : 1 < f.natDegree)
    (g : Generic f (dX f) f.derivative L) :
    ∃ B : ℕ, ∀ (P : Finset (k × k)) (S : Finset k), ∃ bad : Finset (k × k),
      bad.card ≤ B*(P.card+S.card) ∧ ∀ sx sy m b q : k,
        rawPoint f sx sy = 0 → m*sx+b=sy →
        (sliceH m b f).eval q = 0 → rawPoint f.derivative q (m*q+b) ≠ 0 →
        (sliceH m b f).derivative.eval q = 0 → (sx,sy) ∉ bad →
        m ∉ S ∧ ∀ w ∈ P, w.2 ≠ m*w.1+b := by
  classical
  let fx := dX f
  let fy := f.derivative
  let B := (2*(constant f fx fy)^3)^2
  refine ⟨B,?_⟩; intro P S
  let guards : Finset (Guard k) := P.disjSum S
  let U : Set (k × k) := {A | f.evalEval A.1 A.2=0 ∧
    ∃ c ∈ guards, ∃ z m, Tangent f fx fy z m ∧ Through z m A ∧ Hits z m c}
  have hb (T : Finset (k × k)) (hT : (T : Set (k × k)) ⊆ U) : T.card ≤ guards.card * B :=
    bad_centers g hf hn guards _ (fun _ h ↦ (hT h).1) (fun _ h ↦ (hT h).2)
  let hi := finite_of_sample_bound U _ hb
  refine ⟨hi.toFinset,?_,?_⟩
  · have he := hb hi.toFinset (by simp)
    simpa only [guards,card_disjSum,mul_comm B] using he
  · intro sx sy m b q hF hline hq hdy ht hnot
    have w (x y : k) (p : k[X][Y]) : rawPoint p x y = p.evalEval x y := by
      rw [rawPoint_eq,coe_aevalAeval_eq_evalEval]
    rw [w] at hF hdy
    rw [eval_sliceH,coe_aevalAeval_eq_evalEval] at hq
    rw [eval_deriv_slice,coe_aevalAeval_eq_evalEval] at ht
    have tg : Tangent f fx fy (q,m*q+b) m := ⟨hq,hdy,ht⟩
    have on : Through (q,m*q+b) m (sx,sy) := by
      change sy-(m*q+b)=m*(sx-q); linear_combination -hline
    have avoid (c) (hc : c ∈ guards) (hh : Hits (q,m*q+b) m c) : False :=
      hnot (hi.mem_toFinset.mpr ⟨hF,c,hc,(q,m*q+b),m,tg,on,hh⟩)
    constructor
    · intro hs; exact avoid (.inr m) (by simpa [guards]) rfl
    · intro a ha he; apply avoid (.inl a) (by simpa [guards])
      change a.2-(m*q+b)=m*(a.1-q); linear_combination he

#print axioms deriv_sliceH
#print axioms catalog
end Erdos101.PolarCount
