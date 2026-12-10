import Mathlib

/-!
# Critical representatives of strict real planar polynomial sign conditions

`exists_critical_sameComponent` works with an arbitrary tilt and an arbitrary point
of the open box on which all the input polynomials are nonzero. Its representative
lies in the same connected component of that boxed nonvanishing locus.

The analytic argument is also available with an arbitrary polynomial potential
and arbitrary region having zero boundary values (`exists_critical_of_frontier`).
-/

noncomputable section

open Set MvPolynomial
open scoped Topology

namespace SignMax104

/-- On a coordinate line, the ordinary one-variable derivative of evaluation is
exactly evaluation of the formal partial derivative. No finiteness of `σ` is needed. -/
theorem hasDerivAt_eval_update {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℝ) (z : σ → ℝ) (i : σ) :
    HasDerivAt (fun t : ℝ => eval (Function.update z i t) p)
      (eval z (pderiv i p)) (z i) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C, pderiv_C, map_zero] using (hasDerivAt_const (z i) c)
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    by_cases h : j = i
    · subst j
      simpa only [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, eval_X,
        Function.update_self, Function.update_eq_self] using hp.fun_mul (hasDerivAt_id' (z i))
    · simpa only [pderiv_mul, pderiv_X_of_ne h, mul_zero, add_zero, map_mul, eval_X,
        Function.update_of_ne h] using hp.fun_mul (hasDerivAt_const (z i) (z j))

/-- Fermat's theorem along a coordinate line for the smooth signed objective
`a * p * exp q`. The factor `a` is allowed to be negative. -/
theorem eval_critical_of_localMax {σ : Type*} {p q : MvPolynomial σ ℝ}
    {a : ℝ} (ha : a ≠ 0) {z : σ → ℝ}
    (hmax : IsLocalMax (fun t => a * eval t p * Real.exp (eval t q)) z) (i : σ) :
    eval z (pderiv i p + pderiv i q * p) = 0 := by
  classical
  have hmax' : IsLocalMax (fun t =>
      a * eval (Function.update z i t) p * Real.exp (eval (Function.update z i t) q)) (z i) := by
    have hh : IsLocalMax (fun t => a * eval t p * Real.exp (eval t q))
        (Function.update z i (z i)) := by simpa only [Function.update_eq_self] using hmax
    exact hh.comp_continuous (continuous_const.update i continuous_id).continuousAt
  have hz := hmax'.hasDerivAt_eq_zero <|
    ((hasDerivAt_eval_update p z i).const_mul a).mul (hasDerivAt_eval_update q z i).exp
  simp only [Function.update_eq_self] at hz
  have hfac : (a * Real.exp (eval z q)) *
      (eval z (pderiv i p) + eval z (pderiv i q) * eval z p) = 0 := by
    linear_combination hz
  simpa only [map_add, map_mul] using
    (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ha (Real.exp_ne_zero _))

/-- If `p` vanishes on the frontier of a region with compact closure, each
nonzero witness in its closure gives an interior nonzero critical representative
for the exponential tilt by `q`. The region need not be open or connected. -/
theorem exists_critical_of_frontier {σ : Type*} (p q : MvPolynomial σ ℝ)
    {s : Set (σ → ℝ)} (hk : IsCompact (closure s))
    (hb : ∀ z ∈ frontier s, eval z p = 0) {x : σ → ℝ} (hx : x ∈ closure s) (hp : eval x p ≠ 0) :
    ∃ y ∈ interior s, eval y p ≠ 0 ∧ ∀ i, eval y (pderiv i p + pderiv i q * p) = 0 := by
  let f := fun z => eval x p * eval z p * Real.exp (eval z q)
  have hcont : Continuous f := (continuous_const.mul p.continuous_eval).mul q.continuous_eval.rexp
  have hpos : 0 < f x := mul_pos (mul_self_pos.mpr hp) (Real.exp_pos _)
  obtain ⟨y, hy, hm⟩ := hk.exists_isMaxOn ⟨x, hx⟩ hcont.continuousOn
  have hposy := hpos.trans_le (isMaxOn_iff.mp hm x hx)
  have hpy : eval y p ≠ 0 := by
    intro he
    simp [f, he] at hposy
  have hys : y ∈ interior s := by
    by_contra hn
    exact hpy (hb y ⟨hy, hn⟩)
  have hloc : IsLocalMax f y := hm.isLocalMax <| Filter.mem_of_superset
    (isOpen_interior.mem_nhds hys) (interior_subset.trans subset_closure)
  exact ⟨y, hys, hpy, eval_critical_of_localMax hp hloc⟩

/-- An ambient closure point of a relative component that still belongs to the
carrier belongs to the same relative component. -/
theorem mem_component_of_mem_closure {α : Type*} [TopologicalSpace α]
    {s : Set α} {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hc : y ∈ closure (connectedComponentIn s x)) : y ∈ connectedComponentIn s x := by
  rw [connectedComponentIn_eq_image hx] at hc ⊢
  have hh : (⟨y, hy⟩ : s) ∈ closure (connectedComponent (⟨x, hx⟩ : s)) := closure_subtype.mpr hc
  rw [isClosed_connectedComponent.closure_eq] at hh
  exact ⟨⟨y, hy⟩, hh, rfl⟩

/-- In a locally connected space, going to a relative component creates no
new ambient boundary points. This does not require the carrier itself to be open. -/
theorem frontier_componentIn_subset {α : Type*} [TopologicalSpace α] [LocallyConnectedSpace α]
    {s : Set α} {x : α} (hx : x ∈ s) : frontier (connectedComponentIn s x) ⊆ frontier s := by
  intro z hz
  refine ⟨closure_mono (connectedComponentIn_subset s x) hz.1, fun hi => hz.2 ?_⟩
  have hzcomp := mem_component_of_mem_closure hx (interior_subset hi) hz.1
  rw [connectedComponentIn_eq hzcomp]
  apply interior_mono (connectedComponentIn_mono z interior_subset)
  rw [(isOpen_interior.connectedComponentIn : IsOpen (connectedComponentIn (interior s) z)).interior_eq]
  exact mem_connectedComponentIn hi

/-- A connected-component version. Only the closure of the component containing
`x` needs to be compact; it suffices that `p` vanish on the frontier of the
original set, which is not required to be open or preconnected. -/
theorem exists_critical_in_component_of_frontier {σ : Type*} [LocallyConnectedSpace (σ → ℝ)]
    (p q : MvPolynomial σ ℝ) {s : Set (σ → ℝ)} {x : σ → ℝ} (hx : x ∈ s)
    (hk : IsCompact (closure (connectedComponentIn s x)))
    (hb : ∀ z ∈ frontier s, eval z p = 0) (hp : eval x p ≠ 0) :
    ∃ y ∈ connectedComponentIn s x, eval y p ≠ 0 ∧
      ∀ i, eval y (pderiv i p + pderiv i q * p) = 0 := by
  obtain ⟨y, hy, hpy, hc⟩ := exists_critical_of_frontier p q hk
    (fun z hz => hb z (frontier_componentIn_subset hx hz)) (subset_closure (mem_connectedComponentIn hx)) hp
  exact ⟨y, interior_subset hy, hpy, hc⟩

abbrev Point := Fin 2 → ℝ
abbrev Poly := MvPolynomial (Fin 2) ℝ

/-- Positive on the open box and zero on every face of its closure. -/
def boxPoly (R : ℝ) : Poly :=
  (C (R ^ 2) - X 0 ^ 2) * (C (R ^ 2) - X 1 ^ 2)

/-- The polynomial whose logarithmic critical equations will be used. -/
def objective {ι : Type*} [Fintype ι] (R : ℝ) (H : ι → Poly) : Poly :=
  boxPoly R * ∏ i, H i

/-- The nonvanishing locus of the input family inside the strict box. -/
def strictRegion {ι : Type*} (R : ℝ) (H : ι → Poly) : Set Point :=
  {x | (∀ j, |x j| < R) ∧ ∀ i, eval x (H i) ≠ 0}

@[simp] theorem eval_boxPoly (x : Point) (R : ℝ) :
    eval x (boxPoly R) = (R ^ 2 - x 0 ^ 2) * (R ^ 2 - x 1 ^ 2) := by
  simp [boxPoly]

theorem eval_boxPoly_pos {x : Point} {R : ℝ} (hx : ∀ j, |x j| < R) :
    0 < eval x (boxPoly R) := by
  have hs (i : Fin 2) : x i ^ 2 < R ^ 2 := sq_lt_sq.mpr ((hx i).trans_le (le_abs_self _))
  rw [eval_boxPoly]
  exact mul_pos (sub_pos.mpr (hs 0)) (sub_pos.mpr (hs 1))

@[simp] theorem eval_objective {ι : Type*} [Fintype ι] (x : Point) (R : ℝ) (H : ι → Poly) :
    eval x (objective R H) = eval x (boxPoly R) * ∏ i, eval x (H i) := by
  simp only [objective, map_mul, map_prod]

theorem eval_objective_ne_zero {ι : Type*} [Fintype ι] {R : ℝ} {H : ι → Poly} {x : Point}
    (hx : x ∈ strictRegion R H) : eval x (objective R H) ≠ 0 := by
  rw [eval_objective]
  exact mul_ne_zero (eval_boxPoly_pos hx.1).ne' (Finset.prod_ne_zero_iff.mpr (fun i _ => hx.2 i))

/-- The box contributes at most four to the total degree. -/
theorem totalDegree_boxPoly_le (R : ℝ) : (boxPoly R).totalDegree ≤ 4 := by
  have hdeg (i : Fin 2) : (C (R ^ 2) - X i ^ 2 : Poly).totalDegree ≤ 2 := by
    refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow]; rfl
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hdeg 0) (hdeg 1))

theorem totalDegree_objective_le {ι : Type*} [Fintype ι] (R : ℝ) (H : ι → Poly) :
    (objective R H).totalDegree ≤ 4 + ∑ i, (H i).totalDegree :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_boxPoly_le _) (totalDegree_finsetProd _ _))

/-- Formal differentiation drops total degree (with truncated subtraction). -/
theorem totalDegree_pderiv_le {σ K : Type*} [CommSemiring K] (P : MvPolynomial σ K) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  apply Finset.sup_le
  intro m hm
  have hcoeff := mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hsupport : m + Finsupp.single i 1 ∈ P.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have h := le_totalDegree hsupport
  simp [Finsupp.sum_add_index', Finsupp.sum_single_index] at h
  omega

/-- Neither of the two tilted critical equations increases the degree of `P`. -/
theorem totalDegree_tilted_le {σ K : Type*} [CommSemiring K] (P : MvPolynomial σ K) (i : σ) (a : K) :
    (pderiv i P + C a * P).totalDegree ≤ P.totalDegree := by
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_pderiv_le P i).trans (Nat.sub_le _ _))
    ((totalDegree_mul _ _).trans_eq (by rw [totalDegree_C, zero_add]))

theorem isOpen_strictRegion {ι : Type*} [Finite ι] (R : ℝ) (H : ι → Poly) :
    IsOpen (strictRegion R H) := by
  change IsOpen ({x : Point | ∀ j, |x j| < R} ∩ {x : Point | ∀ i, eval x (H i) ≠ 0})
  rw [ofPred_forall, ofPred_forall]
  exact (isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i).abs continuous_const)).inter
    (isOpen_iInter_of_finite (fun i => isOpen_ne_fun (H i).continuous_eval continuous_const))

private abbrev closedBox (R : ℝ) : Set Point := Icc (fun _ => -R) (fun _ => R)

private theorem closure_strictRegion_subset {ι : Type*} (R : ℝ) (H : ι → Poly) :
    closure (strictRegion R H) ⊆ closedBox R := by
  apply closure_minimal _ isClosed_Icc
  intro z hz
  exact ⟨fun i => ((abs_lt.mp (hz.1 i)).1).le, fun i => ((abs_lt.mp (hz.1 i)).2).le⟩

theorem isCompact_closure_strictRegion {ι : Type*} (R : ℝ) (H : ι → Poly) :
    IsCompact (closure (strictRegion R H)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (closure_strictRegion_subset R H)

/-- The barrier objective vanishes on the entire frontier, including box faces
and boundaries between sign cells. -/
theorem eval_objective_eq_zero_on_frontier {ι : Type*} [Fintype ι] (R : ℝ) (H : ι → Poly)
    {y : Point} (hy : y ∈ frontier (strictRegion R H)) : eval y (objective R H) = 0 := by
  rw [(isOpen_strictRegion R H).frontier_eq] at hy
  have hk := closure_strictRegion_subset R H hy.1
  by_contra hn
  rw [eval_objective, eval_boxPoly] at hn
  obtain ⟨hb, hp⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨h₀, h₁⟩ := mul_ne_zero_iff.mp hb
  apply hy.2
  refine ⟨fun i => (abs_le.mpr ⟨hk.1 i, hk.2 i⟩).lt_of_ne ?_, fun i =>
    Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)⟩
  intro he
  have hsq : R ^ 2 - y i ^ 2 = 0 := by rw [← sq_abs (y i), he, sub_self]
  fin_cases i
  · exact h₀ hsq
  · exact h₁ hsq

/-- The polynomial potential for the fixed linear tilt `(u,v)`. -/
def linearTilt (u v : ℝ) : Poly := C u * X 0 + C v * X 1

@[simp] theorem pderiv_zero_linearTilt (u v : ℝ) : pderiv 0 (linearTilt u v) = C u := by
  simp [linearTilt]

@[simp] theorem pderiv_one_linearTilt (u v : ℝ) : pderiv 1 (linearTilt u v) = C v := by
  simp [linearTilt]

/-- A compact way to give the three polynomial tests satisfied by a representative. -/
def IsTiltedCritical (P : Poly) (u v : ℝ) (y : Point) : Prop :=
  eval y P ≠ 0 ∧ eval y (pderiv 0 P + C u * P) = 0 ∧ eval y (pderiv 1 P + C v * P) = 0

/-- Within a component the individual strict signs agree (expressed without any
choice of sign datatype). -/
theorem same_sign_of_mem_component {ι : Type*} {R : ℝ} {H : ι → Poly} {x y : Point}
    (hx : x ∈ strictRegion R H) (hy : y ∈ connectedComponentIn (strictRegion R H) x) (i : ι) :
    0 < eval x (H i) * eval y (H i) := by
  have hn (z : Point) (hz : z ∈ connectedComponentIn (strictRegion R H) x) : eval z (H i) ≠ 0 :=
    (connectedComponentIn_subset _ _ hz).2 i
  exact isPreconnected_connectedComponentIn.lt_of_ne
    (continuous_const.mul (H i).continuous_eval).continuousOn
    (fun z hz => mul_ne_zero (hx.2 i) (hn z hz))
    ⟨x, mem_connectedComponentIn hx, mul_self_pos.mpr (hx.2 i)⟩ hy

/-- The boxed component is contained in the component of the *unboxed sign cell*,
not just in the unboxed nonvanishing locus. -/
theorem component_subset_sign_component {ι : Type*} {R : ℝ} {H : ι → Poly} {x : Point}
    (hx : x ∈ strictRegion R H) : connectedComponentIn (strictRegion R H) x ⊆
      connectedComponentIn {y : Point | ∀ i, 0 < eval x (H i) * eval y (H i)} x :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
    (fun _ hy => same_sign_of_mem_component hx hy)

/-- The same-component theorem with *any* barrier `P` that vanishes on the
frontier and is nonzero at this witness. This allows replacement of the product
by a polynomial with the same zero set. -/
theorem exists_critical_sameComponent_of_barrier {ι : Type*} (H : ι → Poly) (P : Poly) (R u v : ℝ)
    {x : Point} (hx : x ∈ strictRegion R H) (hp : eval x P ≠ 0)
    (hb : ∀ z ∈ frontier (strictRegion R H), eval z P = 0) :
    ∃ y ∈ connectedComponentIn (strictRegion R H) x,
      (∀ i, 0 < eval x (H i) * eval y (H i)) ∧ IsTiltedCritical P u v y := by
  have hk := (isCompact_closure_strictRegion R H).of_isClosed_subset isClosed_closure
    (closure_mono (connectedComponentIn_subset (strictRegion R H) x))
  obtain ⟨y, hy, hpy, hc⟩ := exists_critical_in_component_of_frontier P (linearTilt u v) hx hk hb hp
  exact ⟨y, hy, same_sign_of_mem_component hx hy, hpy,
    by simpa only [pderiv_zero_linearTilt] using hc 0,
    by simpa only [pderiv_one_linearTilt] using hc 1⟩

/-- Every strict witness in the box has a tilted critical representative **in its
own connected component** of the boxed nonvanishing locus, hence with the same
strict sign of every input. The degree bound is `totalDegree_objective_le`. -/
theorem exists_critical_sameComponent {ι : Type*} [Fintype ι] (H : ι → Poly) (R u v : ℝ)
    {x : Point} (hbox : ∀ j, |x j| < R) (hx : ∀ i, eval x (H i) ≠ 0) :
    ∃ y ∈ connectedComponentIn (strictRegion R H) x,
      (∀ i, 0 < eval x (H i) * eval y (H i)) ∧ IsTiltedCritical (objective R H) u v y :=
  exists_critical_sameComponent_of_barrier H (objective R H) R u v ⟨hbox, hx⟩
    (eval_objective_ne_zero ⟨hbox, hx⟩) (fun _ => eval_objective_eq_zero_on_frontier R H)

/-- A box strictly containing any finite witness set, including the empty set. -/
theorem exists_boxRadius (W : Finset Point) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ W, ∀ j, |x j| < R := by
  obtain ⟨M, hM⟩ := Finite.bddAbove_range (fun a : (↥W) × Fin 2 => |a.1.1 a.2|)
  refine ⟨max 0 M + 1, by linarith [le_max_left 0 M], fun x hx j => ?_⟩
  have hm : |x j| ≤ M := hM (mem_range_self ((⟨x, hx⟩ : ↥W), j))
  linarith [le_max_right 0 M]

/-- Choose *one* radius (before either tilt is given) and simultaneous representatives
for all witnesses. Empty input families and empty witness sets are allowed. -/
theorem exists_finite_representatives {ι : Type*} [Fintype ι] (H : ι → Poly) (W : Finset Point)
    (hw : ∀ x ∈ W, ∀ i, eval x (H i) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ (∀ x ∈ W, ∀ j, |x j| < R) ∧ ∀ u v : ℝ, ∃ Y : ↥W → Point,
      ∀ x, Y x ∈ connectedComponentIn (strictRegion R H) x.val ∧
        (∀ i, 0 < eval x.val (H i) * eval (Y x) (H i)) ∧ IsTiltedCritical (objective R H) u v (Y x) := by
  obtain ⟨R, hR, hbox⟩ := exists_boxRadius W
  refine ⟨R, hR, hbox, fun u v => ?_⟩
  exact Classical.axiomOfChoice (fun x : W =>
    exists_critical_sameComponent H R u v (hbox x x.property) (hw x x.property))

end SignMax104
