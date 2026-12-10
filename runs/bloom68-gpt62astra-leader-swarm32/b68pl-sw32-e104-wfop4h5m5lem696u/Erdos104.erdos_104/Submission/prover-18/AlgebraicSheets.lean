import FormalConjecturesUtil

/-!
# Holomorphic sheets for a polynomial with simple roots on a disk

The universal evaluation map `(c,z) ↦ (P_c(z),c)` for monic polynomials of positive
degree is proper, and is a local analytic isomorphism away from multiple roots.
Its covering over the regular-value locus labels the roots globally on a simply
connected parameter disk.

The monic coefficient construction is adapted from TauCeti's `MonicOfCoeff.lean`.
-/

noncomputable section

namespace Erdos104.AlgebraicSheets
open Polynomial Filter Set
open scoped Polynomial Topology

/-- Monic of degree `n`, with `c i` its coefficient of `X^i` below the leading term. -/
def pol {n : ℕ} (c : Fin n → ℂ) : ℂ[X] := X^n + ∑ i : Fin n, monomial (i:ℕ) (c i)

variable {n : ℕ}
abbrev Param (n : ℕ) := Fin n → ℂ

private lemma low (c : Param n) : (∑ i : Fin n, monomial (i:ℕ) (c i)).degree < n := by
  simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt c

@[simp] theorem monic_pol (c : Param n) : (pol c).Monic := monic_X_pow_add (low c)

@[simp] theorem degree_pol (c : Param n) : (pol c).natDegree = n := by
  rw [pol,natDegree_add_eq_left_of_degree_lt (by simpa using low c),natDegree_X_pow]

@[simp] theorem coeff_pol (c : Param n) (i : Fin n) : (pol c).coeff i = c i := by
  simp [pol,coeff_X_pow,coeff_monomial,i.isLt.ne,Fin.val_eq_val]

theorem eval_pol (c : Param n) (z : ℂ) : (pol c).eval z = z^n + ∑ i, c i * z^(i:ℕ) := by
  simp [pol,eval_finsetSum]

private def universal (x : Param n × ℂ) := (pol x.1).eval x.2

/-- Projection of the universal family of equations `P_c(z)=y`. -/
def cover (x : Param n × ℂ) : ℂ × Param n := (universal x,x.1)

/-- The values `(y,c)` for which `P_c-y` has only simple roots. -/
def regular (n : ℕ) : Set (ℂ × Param n) := {q | ∀ u, (pol q.2).eval u = q.1 →
  (pol q.2).derivative.eval u ≠ 0}

private lemma analytic_universal (x : Param n × ℂ) : AnalyticAt ℂ universal x := by
  change AnalyticAt ℂ (fun q : Param n × ℂ => (pol q.1).eval q.2) x
  simp_rw [eval_pol]
  have hy : AnalyticAt ℂ (fun q : Param n × ℂ => q.2) x := analyticAt_snd
  have hx (i : Fin n) : AnalyticAt ℂ (fun q : Param n × ℂ => q.1 i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp analyticAt_fst
  exact (hy.pow n).add (Finset.univ.analyticAt_fun_sum fun i _ => (hx i).mul (hy.pow _))

private lemma monic_sub (hn : 0 < n) (c : Param n) (y : ℂ) : (pol c - C y).Monic := by
  apply (monic_pol c).sub_of_left
  rw [degree_eq_natDegree (Monic.ne_zero (monic_pol c)),degree_pol]
  exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hn)

private lemma universal_bound (hn : 0 < n) (x : Param n × ℂ) : ‖x‖ ≤ 2*‖cover x‖+1 := by
  let y := universal x
  let p := pol x.1-C y
  have hm : p.Monic := monic_sub hn _ _
  have hb : ‖x.2‖₊ < p.cauchyBound := IsRoot.norm_lt_cauchyBound hm.ne_zero (by simp [p,y,universal,IsRoot])
  have hdeg : p.natDegree = n := by simp [p,natDegree_sub_C]
  have hs (i : Fin n) : ‖p.coeff i‖₊ ≤ ‖x.1‖₊+‖y‖₊ := by
    change ‖(pol x.1-C y).coeff _‖₊ ≤ _
    rw [coeff_sub,coeff_pol]; apply (nnnorm_sub_le ..).trans
    apply add_le_add (nnnorm_le_pi_nnnorm _ _)
    by_cases h : (i:ℕ)=0 <;> simp [coeff_C,h]
  have hs' : (Finset.range n).sup (‖p.coeff ·‖₊) ≤ ‖x.1‖₊+‖y‖₊ := by
    exact Finset.sup_le fun i hi => hs ⟨i,Finset.mem_range.mp hi⟩
  rw [cauchyBound,hm.leadingCoeff,nnnorm_one,div_one,hdeg] at hb
  have hb' : ‖x.2‖ ≤ ‖x.1‖+‖y‖+1 := by exact_mod_cast hb.le.trans (add_le_add_left hs' 1)
  change ‖x‖ ≤ 2*‖(y,x.1)‖+1
  rw [Prod.norm_def,Prod.norm_def]; apply max_le <;> grind [norm_nonneg,le_max_right,le_max_left]

private lemma proper_universal (hn : 0 < n) : IsProperMap (@cover n) := by
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨Continuous.prodMk (continuous_iff_continuousAt.mpr fun x => (analytic_universal x).continuousAt)
    continuous_fst, ?_⟩
  rw [← Metric.cobounded_eq_cocompact,← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2*B+1)] with x hx
  linarith [universal_bound hn x]

private lemma local_iso {x : Param n × ℂ} (h : (pol x.1).derivative.eval x.2 ≠ 0) :
    ∃ e : (Param n × ℂ) ≃L[ℂ] (ℂ × Param n), HasStrictFDerivAt cover (e : _ →L[ℂ] _) x := by
  have d := ((analytic_universal x).contDiffAt (n := 1)).hasStrictFDerivAt (by simp)
  let s : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h)
  have hs : HasFDerivAt (fun z : ℂ => universal (x.1,z)) (s : ℂ →L[ℂ] ℂ) x.2 :=
    ((pol x.1).hasDerivAt x.2).hasFDerivAt_equiv h
  have hi : HasFDerivAt (fun z : ℂ => (x.1,z)) (ContinuousLinearMap.inr ℂ (Param n) ℂ) x.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hj : (fderiv ℂ universal x) ∘L ContinuousLinearMap.inr ℂ (Param n) ℂ = (s : ℂ →L[ℂ] ℂ) := by
    have hd : HasFDerivAt (@universal n) (fderiv ℂ universal x) (x.1,x.2) := d.hasFDerivAt
    exact (hd.comp x.2 hi).unique hs
  let φ := d.implicitFunctionDataOfProdDomain (by rw [hj]; exact ⟨s,rfl⟩)
  exact ⟨_,φ.hasStrictFDerivAt⟩

/-- Globally covering at every regular value; there need not be a preferred ordering. -/
theorem isCoveringMapOn_regular (hn : 0 < n) : IsCoveringMapOn (@cover n) (regular n) := by
  apply (proper_universal hn).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro q _
    apply ((finite_setOfPred_isRoot (monic_sub hn q.2 q.1).ne_zero).image (fun z => (q.2,z))).subset
    intro x hx
    change cover x = q at hx
    refine ⟨x.2,?_,Prod.ext ((congrArg Prod.snd hx).symm) rfl⟩
    have hh := congrArg Prod.fst hx
    have hc := congrArg Prod.snd hx
    change x.1 = q.2 at hc
    change (pol x.1).eval x.2 = q.1 at hh
    simp [IsRoot,← hc,hh]
  · intro x hx
    obtain ⟨e,he⟩ := local_iso (hx x.2 rfl)
    exact ⟨he.toOpenPartialHomeomorph _,he.mem_toOpenPartialHomeomorph_source,rfl⟩

section Continuity
variable {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]

/-- Continuation of one simple root from any chosen base label. -/
theorem unique_branch (hn : 0 < n) (c : A → Param n) (hc : Continuous c)
    (simple : ∀ a z, (pol (c a)).IsRoot z → (pol (c a)).derivative.eval z ≠ 0)
    (a : A) (u : ℂ) (hu : (pol (c a)).IsRoot u) :
    ∃! g : C(A,ℂ), g a = u ∧ ∀ b, (pol (c b)).IsRoot (g b) := by
  let t : C(A, ℂ × Param n) := ⟨fun b => (0,c b),continuous_const.prodMk hc⟩
  have hg (b : A) : t b ∈ regular n := simple b
  have he : cover (c a,u) = t a := Prod.ext hu rfl
  obtain ⟨F,⟨Fa,Ft⟩,huniq⟩ := (isCoveringMapOn_regular hn).existsUnique_continuousMap_lifts t he hg
  have F₁ (b : A) : (F b).1 = c b := congrArg Prod.snd (congrFun Ft b)
  have F₂ (b : A) : (pol (c b)).IsRoot (F b).2 := by
    rw [← F₁ b]; exact congrArg Prod.fst (congrFun Ft b)
  refine ⟨⟨fun b => (F b).2, continuous_snd.comp F.continuous⟩, ⟨congrArg Prod.snd Fa,F₂⟩, ?_⟩
  rintro g ⟨ga,gp⟩
  let G : C(A, Param n × ℂ) := ⟨fun b => (c b,g b),hc.prodMk g.continuous⟩
  have hGF : G = F := huniq _ ⟨Prod.ext rfl ga,funext fun b => Prod.ext (gp b) rfl⟩
  ext b; exact congrArg Prod.snd (DFunLike.congr_fun hGF b)

/-- All the roots in a simply connected parameter family are on a list of at
most `n` continuous branches. -/
theorem continuous_sheets (hn : 0 < n) (c : A → Param n) (hc : Continuous c)
    (simple : ∀ a z, (pol (c a)).IsRoot z → (pol (c a)).derivative.eval z ≠ 0) (a : A) :
    ∃ S : Finset C(A,ℂ), S.card ≤ n ∧ (∀ f ∈ S, ∀ b, (pol (c b)).IsRoot (f b)) ∧
      ∀ b z, (pol (c b)).IsRoot z → ∃ f ∈ S, f b = z := by
  classical
  let R := (pol (c a)).roots.toFinset
  have memR (u : ℂ) : u ∈ R ↔ (pol (c a)).IsRoot u := by
    exact Multiset.mem_toFinset.trans (mem_roots (monic_pol _).ne_zero)
  have ex (r : R) := unique_branch hn c hc simple a r (memR _ |>.mp r.2)
  choose G hG uh using ex
  refine ⟨R.attach.image G,?_,?_,?_⟩
  · calc
      _ ≤ R.attach.card := Finset.card_image_le
      _ = _ := Finset.card_attach
      _ ≤ (pol (c a)).roots.card := Multiset.toFinset_card_le _
      _ ≤ n := (card_roots' _).trans_eq (degree_pol _)
  · intro f hf b; obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hf; exact (hG r).2 b
  · intro b z hz
    obtain ⟨f,⟨ef,hf⟩⟩ := (unique_branch hn c hc simple b z hz).exists
    let r : R := ⟨f a,(memR _).mpr (hf a)⟩
    have eqf : f = G r := uh r f ⟨rfl,hf⟩
    exact ⟨G r,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),eqf ▸ ef⟩

end Continuity

/-- A continuous selection among the simple roots inherits complex
differentiability from the coefficients. -/
theorem differentiable_branch {D : Set ℂ} (hD : IsOpen D)
    {c : ℂ → Param n} {g : ℂ → ℂ} (hc : DifferentiableOn ℂ c D) (hg : ContinuousOn g D)
    (root : ∀ w ∈ D, (pol (c w)).IsRoot (g w))
    (simple : ∀ w ∈ D, (pol (c w)).derivative.eval (g w) ≠ 0) : DifferentiableOn ℂ g D := by
  intro w hw
  let H (x : ℂ) := (c x,g x)
  let T (x : ℂ) : ℂ × Param n := (0,c x)
  have h : cover (H w) = T w := Prod.ext (root w hw) rfl
  have hH : ContinuousAt H w := ((hc w hw).differentiableAt (hD.mem_nhds hw)).continuousAt.prodMk
    ((hg w hw).continuousAt (hD.mem_nhds hw))
  have hT : DifferentiableAt ℂ T w := (differentiableAt_const 0).prodMk
    ((hc w hw).differentiableAt (hD.mem_nhds hw))
  obtain ⟨e,he⟩ := local_iso (x := H w) (simple w hw)
  let J := he.localInverse cover e (H w)
  have hdJ : DifferentiableAt ℂ J (T w) := h ▸ he.to_localInverse.differentiableAt
  have eqJ : H =ᶠ[𝓝 w] J ∘ T := by
    filter_upwards [hD.mem_nhds hw,hH.eventually he.eventually_left_inverse] with x hx hi
    change J (cover (H x)) = H x at hi
    change H x = J (T x)
    rw [← hi]; congr 1
    exact Prod.ext (root x hx) rfl
  have dH : DifferentiableAt ℂ H w := (hdJ.comp w hT).congr_of_eventuallyEq eqJ
  exact dH.snd.differentiableWithinAt

/-- Finite, globally holomorphic labeling of the roots of a monic polynomial
with holomorphic coefficients on a simply connected open set. -/
theorem holomorphic_sheets (hn : 0 < n) {D : Set ℂ} (hD : IsOpen D) [SimplyConnectedSpace D]
    (c : ℂ → Param n) (hc : DifferentiableOn ℂ c D)
    (simple : ∀ w ∈ D, ∀ z, (pol (c w)).IsRoot z → (pol (c w)).derivative.eval z ≠ 0) (a : D) :
    ∃ S : Finset (ℂ → ℂ), S.card ≤ n ∧ (∀ f ∈ S, DifferentiableOn ℂ f D ∧
      ∀ w ∈ D, (pol (c w)).IsRoot (f w)) ∧
      ∀ w ∈ D, ∀ z, (pol (c w)).IsRoot z → ∃ f ∈ S, f w = z := by
  classical
  let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  obtain ⟨R,hR,rootR,fullR⟩ := continuous_sheets hn (fun x : D => c x.1)
    (continuousOn_iff_continuous_domRestrict.mp hc.continuousOn) (fun x => simple x.1 x.2) a
  let ext (f : C(D,ℂ)) (w : ℂ) := if h : w∈D then f ⟨w,h⟩ else 0
  refine ⟨R.image ext,Finset.card_image_le.trans hR,?_,?_⟩
  · intro g hg; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    have hroot (w) (hw : w∈D) : (pol (c w)).IsRoot (ext f w) := by
      simpa only [ext,dif_pos hw] using rootR f hf ⟨w,hw⟩
    refine ⟨differentiable_branch hD hc ?_ hroot (fun w hw => simple w hw _ (hroot w hw)),hroot⟩
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact f.continuous.congr (fun w => by simp [Set.domRestrict,ext,w.2])
  · intro w hw z hz; obtain ⟨f,hf,ef⟩ := fullR ⟨w,hw⟩ z hz
    exact ⟨ext f,Finset.mem_image_of_mem _ hf,by simpa [ext,hw] using ef⟩

private theorem pol_of_coeff {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = n) :
    pol (fun i : Fin n => p.coeff i) = p := by
  ext k
  rcases lt_trichotomy k n with hk | rfl | hk
  · exact coeff_pol _ ⟨k,hk⟩
  · have h := (monic_pol fun i : Fin k => p.coeff i).coeff_natDegree
    rw [degree_pol] at h
    rw [h,← hd,hm.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [degree_pol]),coeff_eq_zero_of_natDegree_lt (by rwa [hd])]

private theorem leading_ne (hn : 0 < n) {p : ℂ[X]} (hd : p.natDegree = n) : p.coeff n ≠ 0 := by
  rw [← hd,coeff_natDegree]; apply leadingCoeff_ne_zero.mpr
  rintro rfl; simp at hd; omega

private theorem normalize_pol (hn : 0 < n) {p : ℂ[X]} (hd : p.natDegree = n) :
    pol (fun i : Fin n => p.coeff i / p.coeff n) = C ((p.coeff n)⁻¹) * p := by
  have h := leading_ne hn hd
  have hm : (C ((p.coeff n)⁻¹) * p).Monic := by
    rw [mul_comm,← hd,coeff_natDegree]; exact monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.mp (by simpa [← hd] using h))
  have deg := (natDegree_C_mul (p := p) (inv_ne_zero h)).trans hd
  convert pol_of_coeff hm deg using 2
  ext i; simp [div_eq_inv_mul]

/-- Constant degree and simplicity suffice; the leading coefficient may vary. -/
theorem polynomial_sheets {D : Set ℂ} (hD : IsOpen D) [SimplyConnectedSpace D]
    (p : ℂ → ℂ[X]) (deg : ∀ w ∈ D, (p w).natDegree = n)
    (hc : ∀ j ≤ n, DifferentiableOn ℂ (fun w => (p w).coeff j) D)
    (simple : ∀ w ∈ D, ∀ z, (p w).IsRoot z → (p w).derivative.eval z ≠ 0) (a : D) :
    ∃ S : Finset (ℂ → ℂ), S.card ≤ n ∧ (∀ f ∈ S, DifferentiableOn ℂ f D ∧
      ∀ w ∈ D, (p w).IsRoot (f w)) ∧
      ∀ w ∈ D, ∀ z, (p w).IsRoot z → ∃ f ∈ S, f w = z := by
  classical
  by_cases hn : n = 0
  · refine ⟨∅,by simp, by simp, ?_⟩
    intro w hw z hz; exfalso
    have ne := simple w hw z hz
    have eq := eq_C_of_natDegree_eq_zero ((deg w hw).trans hn)
    rw [eq] at ne; simp at ne
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  let c (w) (i : Fin n) := (p w).coeff i / (p w).coeff n
  have hcd : DifferentiableOn ℂ c D := differentiableOn_pi.mpr fun i =>
    (hc i i.isLt.le).div (hc n le_rfl) (fun w hw => leading_ne hpos (deg w hw))
  have hEq (w) (hw : w∈D) : pol (c w) = C ((p w).coeff n)⁻¹ * p w := normalize_pol hpos (deg w hw)
  have hRoots (w) (hw : w∈D) (u) : (pol (c w)).IsRoot u ↔ (p w).IsRoot u := by
    rw [hEq w hw]; simp [IsRoot,leading_ne hpos (deg w hw)]
  have s' (w) (hw : w∈D) (z) (hz : (pol (c w)).IsRoot z) : (pol (c w)).derivative.eval z ≠ 0 := by
    rw [hEq w hw,derivative_C_mul,eval_mul,eval_C]
    exact mul_ne_zero (inv_ne_zero (leading_ne hpos (deg w hw))) (simple w hw z ((hRoots w hw z).mp hz))
  obtain ⟨S,hS,good,all⟩ := holomorphic_sheets hpos hD c hcd s' a
  refine ⟨S,hS,fun f hf => ⟨(good f hf).1,fun w hw => (hRoots w hw _).mp ((good f hf).2 _ hw)⟩,
    fun w hw z hz => all w hw z ((hRoots w hw _).mpr hz)⟩

/-- Chain rule on a polynomial branch; the two partials are univariate polynomial
derivatives obtained by holding the other variable fixed. -/
theorem hasDerivAt_comp_evalEval (P : ℂ[X][X]) {g : ℂ → ℂ} {x dg : ℂ} (h : HasDerivAt g dg x) :
    HasDerivAt (fun w => P.evalEval w (g w))
      ((P.eval (C (g x))).derivative.eval x + P.derivative.evalEval x (g x)*dg) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [evalEval_add,eval_add,map_add,evalEval_add,eval_add]
    convert hp.add hq using 1 <;> first | rfl | ring
  | monomial k a =>
    have ht := (a.hasDerivAt x).mul (h.pow k)
    simp only [evalEval,eval_monomial,eval_mul,eval_C,derivative_monomial,
      ← C_pow,derivative_mul,derivative_C,mul_zero,add_zero,eval_C,eval_natCast]
    convert ht using 1 <;> first | rfl | simp only [Pi.pow_apply]; ring

/-- Over an open complex disk avoiding leading-coefficient zeros and all
multiple fibers, a bivariate polynomial has globally holomorphic root sheets.
The exact slope formula is included for each sheet, including its sign. -/
theorem disk_sheets (P : ℂ[X][X]) (o : ℂ) {R : ℝ} (hR : 0 < R)
    (lead : ∀ w ∈ Metric.ball o R, P.leadingCoeff.eval w ≠ 0)
    (simple : ∀ w ∈ Metric.ball o R, ∀ z, P.evalEval w z = 0 → P.derivative.evalEval w z ≠ 0) :
    ∃ S : Finset (ℂ → ℂ), S.card ≤ P.natDegree ∧
      (∀ g ∈ S, DifferentiableOn ℂ g (Metric.ball o R) ∧ ∀ w ∈ Metric.ball o R,
        P.evalEval w (g w) = 0 ∧ deriv g w = -(P.eval (C (g w))).derivative.eval w / P.derivative.evalEval w (g w)) ∧
      ∀ w ∈ Metric.ball o R, ∀ z, P.evalEval w z = 0 → ∃ g ∈ S, g w = z := by
  let : ContractibleSpace (Metric.ball o R) := Metric.contractibleSpace_ball hR
  let p (w : ℂ) := P.map (evalRingHom w)
  have deg (w) (hw : w∈Metric.ball o R) := natDegree_map_of_leadingCoeff_ne_zero (p := P) (evalRingHom w) (lead w hw)
  have hc (j : ℕ) (_ : j ≤ P.natDegree) : DifferentiableOn ℂ (fun w => (p w).coeff j) (Metric.ball o R) := by
    simpa only [p,coeff_map,coe_evalRingHom] using (P.coeff j).differentiableOn
  have hz (w u : ℂ) : (p w).IsRoot u ↔ P.evalEval w u = 0 := by simp only [p, IsRoot,map_evalRingHom_eval]
  have sp (w) (hw : w∈Metric.ball o R) (u) (hu : (p w).IsRoot u) : (p w).derivative.eval u ≠ 0 := by
    simpa only [p,derivative_map,map_evalRingHom_eval] using simple w hw u ((hz ..).mp hu)
  obtain ⟨S,hS,good,full⟩ := polynomial_sheets Metric.isOpen_ball p deg hc sp ⟨o,Metric.mem_ball_self hR⟩
  refine ⟨S,hS,?_,fun w hw u hu => full w hw u ((hz ..).mpr hu)⟩
  intro g hg; obtain ⟨gd,gr⟩ := good g hg
  refine ⟨gd,?_⟩; intro w hw
  have G (u) (hu : u∈Metric.ball o R) := (hz ..).mp (gr u hu)
  refine ⟨G w hw,?_⟩
  have hd := hasDerivAt_comp_evalEval P ((gd w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have hy : HasDerivAt (fun u => P.evalEval u (g u)) 0 w := (hasDerivAt_const w 0).congr_of_eventuallyEq
    (by filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv using G v hv)
  have hzero := hd.unique hy
  apply (eq_div_iff (simple w hw _ (G w hw))).mpr
  linear_combination hzero

end Erdos104.AlgebraicSheets
