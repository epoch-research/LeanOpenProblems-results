import FormalConjecturesUtil

/-! # Dimension-sensitive component bounds for finite polynomial wall traces

Combined source of the seven Work3 trace modules. `Erdos1083.Trace.wall_component_image`
counts visited components under `WallDep`; its ambient hypothesis can be filled by
`Erdos1083.Partition.card_nonzeroComponent_representatives` from `Work.ComponentBound`. -/

-- From Work3/Resultants.lean

section

/- Linear degree cost of projecting a polynomial through one bounded-degree root equation. -/

namespace Erdos1083.Trace
open MvPolynomial Polynomial Finset
open scoped BigOperators

variable {σ R : Type*} [CommRing R]

private lemma totalDegree_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Bi-homogeneous total-degree estimate for the Sylvester determinant. If the two polynomials
have degrees `m` and `n` in their main variable, and coefficient-polynomials of degrees ≤`u`, `v`,
respectively, their resultant has parameter-degree at most `m*v+n*u`. -/
theorem totalDegree_resultant_le (f g : Polynomial (MvPolynomial σ R)) (m n u v : ℕ)
    (hf : ∀ j, (f.coeff j).totalDegree ≤ u) (hg : ∀ j, (g.coeff j).totalDegree ≤ v) :
    (f.resultant g m n).totalDegree ≤ m*v+n*u := by
  classical
  rw [Polynomial.resultant,Matrix.det_apply]
  apply totalDegree_finsetSum_le; intro e _
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans <| (totalDegree_prod_le_sum _ _).trans ?_
  rw [Fin.sum_univ_add]
  apply Nat.add_le_add
  · calc _ ≤ ∑ _ : Fin m, v := by
           refine sum_le_sum fun i _ => ?_
           simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
           split
           · exact hg _
           · simp
         _ = _ := by simp
  · calc _ ≤ ∑ _ : Fin n, u := by
           refine sum_le_sum fun i _ => ?_
           simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
           split
           · exact hf _
           · simp
         _ = _ := by simp

namespace Projection
variable {k : ℕ}

/-- Eliminate the first variable from two multivariate polynomials. -/
noncomputable def project (f g : MvPolynomial (Fin (k+1)) R) : MvPolynomial (Fin k) R :=
  let e := finSuccEquiv R k
  (e f).resultant (e g)

theorem degree_proj (f g : MvPolynomial (Fin (k+1)) R) :
    (project f g).totalDegree ≤ 2 * f.totalDegree * g.totalDegree := by
  have hb (p : MvPolynomial (Fin (k+1)) R) (j : ℕ) :
      (((finSuccEquiv R k) p).coeff j).totalDegree ≤ p.totalDegree := by
    by_cases h : ((finSuccEquiv R k) p).coeff j = 0
    · simp [h]
    · have := totalDegree_coeff_finSuccEquiv_add_le _ _ h; omega
  dsimp only [project]
  refine (totalDegree_resultant_le _ _ _ _ _ _ (hb f) (hb g)).trans ?_
  simp only [natDegree_finSuccEquiv]
  grw [degreeOf_le_totalDegree f 0, degreeOf_le_totalDegree g 0]; ring_nf; rfl

/-- A common real root annihilates the specialized resultant, ignoring coefficient drops. -/
theorem eval_proj_eq_zero {K : Type*} [Field K] (f g : MvPolynomial (Fin (k+1)) K)
    (x : Fin k → K) (r : K) (hf : MvPolynomial.eval (Fin.cons r x) f = 0)
    (hg : MvPolynomial.eval (Fin.cons r x) g = 0)
    (hdeg : 0 < (finSuccEquiv K k f).natDegree) :
    MvPolynomial.eval x (project f g) = 0 := by
  classical
  let F := finSuccEquiv K k f
  let G := finSuccEquiv K k g
  let evalAt := (MvPolynomial.eval x : MvPolynomial (Fin k) K →+* K)
  change evalAt (F.resultant G) = 0
  have heval (q : MvPolynomial (Fin (k+1)) K) :
      ((((finSuccEquiv K k) q).map evalAt).eval r) = MvPolynomial.eval (Fin.cons r x) q := by
    exact (MvPolynomial.eval_eq_eval_mv_eval' x r q).symm
  have hF : (F.map evalAt).eval r = 0 := (heval f).trans hf
  have hG : (G.map evalAt).eval r = 0 := (heval g).trans hg
  rw [←Polynomial.resultant_map_map]
  obtain ⟨A,B,_,_,h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (F.map evalAt) (G.map evalAt) Polynomial.natDegree_map_le Polynomial.natDegree_map_le (Or.inl hdeg.ne')
  have := congrArg (Polynomial.eval r) h
  simpa [hF,hG] using this.symm


/-- Specializing the first monic polynomial preserves its degree; a bound for the second
can exceed its specialized degree without changing the resultant. -/
theorem map_resultant_ne_zero_iff {A K : Type*} [CommRing A] [Field K] [IsAlgClosed K]
    (e : A →+* K) (f g : Polynomial A) (hf : f.Monic) :
    e (f.resultant g) ≠ 0 ↔ ∀ t : K, (f.map e).eval t ≠ 0 ∨ (g.map e).eval t ≠ 0 := by
  let F := f.map e
  let G := g.map e
  have hF : F.Monic := hf.map e
  have hdeg : F.natDegree = f.natDegree := hf.natDegree_map e
  have hle : G.natDegree ≤ g.natDegree := natDegree_map_le
  rw [← Polynomial.resultant_map_map]
  change F.resultant G f.natDegree g.natDegree ≠ 0 ↔ _
  have he : F.resultant G f.natDegree g.natDegree = F.resultant G := by
    conv_lhs => rw [←hdeg, ←Nat.add_sub_of_le hle]
    simpa [Polynomial.coeff_natDegree, hF.leadingCoeff] using
      F.resultant_add_right_deg G F.natDegree G.natDegree (g.natDegree - G.natDegree) le_rfl
  rw [he, ← isUnit_iff_ne_zero, Polynomial.isUnit_resultant_iff_isCoprime hF,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K F G]
  simp [Polynomial.aeval_def,F,G]

/-- Resultant excluding both test-polynomial zeros and critical roots. -/
noncomputable def safeProj (f g : MvPolynomial (Fin (k+1)) R) : MvPolynomial (Fin k) R :=
  let F := finSuccEquiv R k f
  project f g * F.resultant F.derivative

theorem safeProj_degree (f g : MvPolynomial (Fin (k+1)) R) :
    (safeProj f g).totalDegree ≤ 2 * f.totalDegree * g.totalDegree + 2*f.totalDegree^2 := by
  let F := finSuccEquiv R k f
  have hb (i : ℕ) : (F.coeff i).totalDegree ≤ f.totalDegree := by
    by_cases hi : F.coeff i = 0
    · simp [hi]
    · have h := totalDegree_coeff_finSuccEquiv_add_le f _ hi; exact (Nat.le_add_right ..).trans h
  have hb' (i : ℕ) : (F.derivative.coeff i).totalDegree ≤ f.totalDegree := by
    rw [Polynomial.coeff_derivative, show ((i : MvPolynomial (Fin k) R) + 1) = MvPolynomial.C ((i : R)+1) by simp]
    exact (totalDegree_mul ..).trans (by rw [totalDegree_C, add_zero]; exact hb _)
  have h1 := totalDegree_resultant_le F F.derivative F.natDegree F.derivative.natDegree _ _ hb hb'
  have h2 : F.natDegree ≤ f.totalDegree := (natDegree_finSuccEquiv f).le.trans (degreeOf_le_totalDegree ..)
  have h3 : F.derivative.natDegree ≤ f.totalDegree := (natDegree_derivative_le F).trans (by omega)
  apply (totalDegree_mul ..).trans (Nat.add_le_add (degree_proj f g) (h1.trans ?_))
  calc F.natDegree*f.totalDegree+F.derivative.natDegree*f.totalDegree ≤ f.totalDegree*f.totalDegree+f.totalDegree*f.totalDegree := by gcongr
       _ = _ := by ring

end Projection
end Erdos1083.Trace

end

-- From Work3/Roots.lean

section

/- Projection of a simple-root locus is open. For bounded-degree monic equations the projection
is closed, even at nonsimple fibers. This supports sign-profile counts after elimination. -/

open Set Filter Topology Polynomial

namespace Erdos1083.Trace

/-- Relative real root locus for a polynomial whose coefficients depend on a parameter. -/
abbrev RootLoc {X : Type*} (F : X → ℝ[X]) := {z : X × ℝ // (F z.1).IsRoot z.2}

def rootProj {X : Type*} (F : X → ℝ[X]) (z : RootLoc F) : X := z.1.1

lemma exists_sign_cross {p : ℝ[X]} {r : ℝ} (hr : p.IsRoot r)
    (hs : p.derivative.eval r ≠ 0) {U : Set ℝ} (hU : U ∈ 𝓝 r) :
    ∃ a b : ℝ, a ≤ b ∧ Icc a b ⊆ U ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨q,rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,eval_add,
    eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at hs
  have hnh : {z | 0 < q.eval r * q.eval z} ∈ 𝓝 r := by
    exact (isOpen_lt continuous_const (continuous_const.mul q.continuous)).mem_nhds (by simp [hs])
  obtain ⟨δ,hδ,hδu⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hnh)
  let h := δ/2
  have hh : 0 < h := by dsimp [h]; positivity
  have hsub : Icc (r-h) (r+h) ⊆ Metric.ball r δ := by
    intro z hz; rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have ⟨a,b⟩ := hz
    constructor <;> dsimp [h] at * <;> linarith
  have hab : r-h ≤ r+h := by linarith
  have hpos₁ := (hδu (hsub (left_mem_Icc.mpr hab))).2
  have hpos₂ := (hδu (hsub (right_mem_Icc.mpr hab))).2
  change 0 < q.eval r * q.eval (r-h) at hpos₁
  change 0 < q.eval r * q.eval (r+h) at hpos₂
  have hsgn : 0 < q.eval (r-h) * q.eval (r+h) := by
    rcases mul_pos_iff.1 hpos₁ with ⟨hr,h₁⟩ | ⟨hr,h₁⟩ <;>
      rcases mul_pos_iff.1 hpos₂ with ⟨hr',h₂⟩ | ⟨hr',h₂⟩ <;> first | positivity | linarith | exact mul_pos_of_neg_of_neg h₁ h₂
  refine ⟨r-h,r+h,hab, fun z hz => (hδu (hsub hz)).1,?_⟩
  simp only [eval_mul,eval_sub,eval_C,eval_X]
  calc
    _ = -(h*h*(q.eval (r-h)*q.eval (r+h))) := by ring
    _ < 0 := neg_neg_of_pos (mul_pos (mul_pos hh hh) hsgn)

/-- Over the locus where `F` has no multiple real roots, the projection of its real root locus is
open, by the intermediate value property. -/
theorem isOpenMap_rootProj {X : Type*} [TopologicalSpace X] (F : X → ℝ[X])
    (hF : Continuous fun z : X × ℝ => (F z.1).eval z.2)
    (hs : ∀ x r, (F x).IsRoot r → (F x).derivative.eval r ≠ 0) :
    IsOpenMap (rootProj F) := by
  classical
  intro U hopen
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨⟨⟨y,r⟩,hr⟩,hy,rfl⟩
  change _ ∈ 𝓝 y
  rcases isOpen_induced_iff.mp hopen with ⟨O,hO,hOU⟩
  have hor : (y,r) ∈ O := by rw [←hOU] at hy; exact hy
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hO.mem_nhds hor)
  obtain ⟨a,b,hab,hsub,hcross⟩ := exists_sign_cross hr (hs y r hr) hB
  have hc (z : ℝ) : Continuous (fun x : X => (F x).eval z) := hF.comp (continuous_id.prodMk continuous_const)
  have hcross' : ∀ᶠ x in 𝓝 y, (F x).eval a * (F x).eval b < 0 :=
    (isOpen_lt ((hc a).mul (hc b)) continuous_const).mem_nhds hcross
  filter_upwards [hA,hcross'] with x hx hxneg
  have hz : 0 ∈ uIcc ((F x).eval a) ((F x).eval b) := by
    rw [Set.mem_uIcc]; rcases mul_neg_iff.mp hxneg with ⟨h,h'⟩ | ⟨h,h'⟩ <;> grind
  obtain ⟨c,hc,hrc⟩ := intermediate_value_uIcc (F x).continuous.continuousOn hz
  have hcu : c ∈ B := hsub <| (uIcc_of_le hab) ▸ hc
  exact ⟨⟨(x,c),hrc⟩,hOU ▸ hAB ⟨hx,hcu⟩, rfl⟩

/-- Properness of bounded-degree monic finite root projections, in the closed-map form. -/
theorem isClosedMap_rootProj {X : Type*} [PseudoMetricSpace X] (F : X → ℝ[X]) (N : ℕ)
    (hF : Continuous fun z : X × ℝ => (F z.1).eval z.2)
    (hm : ∀ x, (F x).Monic) (hd : ∀ x, (F x).natDegree ≤ N)
    (hc : ∀ j, Continuous (fun x => (F x).coeff j)) :
    IsClosedMap (rootProj F) := by
  classical
  intro U hopen
  apply IsSeqClosed.isClosed
  intro u x hu hx
  choose v hvu hv using hu
  have hb (j : ℕ) : BddAbove (Set.range fun n => ‖(F (u n)).coeff j‖₊) :=
    (((hc j).nnnorm.continuousAt.tendsto).comp hx).bddAbove_range
  choose bound hbound using hb
  let L := (Finset.range N).sup bound + 1
  have hL (n : ℕ) : (F (u n)).cauchyBound ≤ L := by
    rw [Polynomial.cauchyBound, (hm _).leadingCoeff, nnnorm_one, div_one]
    dsimp [L]
    apply add_le_add_left _ _; apply Finset.sup_le
    intro i hi
    have hle := hbound i (show ‖(F (u n)).coeff i‖₊ ∈ _ from Set.mem_range_self n)
    exact hle.trans (Finset.le_sup (f := bound) (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (hd _))))
  have hvb (n : ℕ) : (v n).1.2 ∈ Icc (-(L:ℝ)) L := by
    have hh := (v n).2.norm_lt_cauchyBound (hm _).ne_zero
    change ‖(v n).1.2‖₊ < (F (rootProj F (v n))).cauchyBound at hh
    rw [hv] at hh
    have hr : ‖(v n).1.2‖ ≤ (L:ℝ) := by exact_mod_cast hh.le.trans (hL n)
    rw [Real.norm_eq_abs, abs_le] at hr
    exact hr
  obtain ⟨r,hr,φ,hφ,hφr⟩ := isCompact_Icc.tendsto_subseq hvb
  have hlim : Tendsto (fun n => (v (φ n)).1) atTop (𝓝 (x,r)) := by
    rw [nhds_prod_eq]
    have := (hx.comp hφ.tendsto_atTop).prodMk hφr
    simpa [Function.comp_def, ← hv, rootProj] using this
  have hzero : (F x).IsRoot r := by
    have hh := hF.continuousAt.tendsto.comp hlim
    have heq : ∀ n, (F (v (φ n)).1.1).eval (v (φ n)).1.2 = 0 := fun n => (v (φ n)).2
    have h0 : Tendsto (fun n => (F (v (φ n)).1.1).eval (v (φ n)).1.2) atTop (𝓝 0) := by simp [heq]
    exact tendsto_nhds_unique hh h0
  have hh : Tendsto (fun n => v (φ n)) atTop (𝓝 (⟨(x,r), hzero⟩ : RootLoc F)) :=
    tendsto_subtype_rng.mpr hlim
  exact ⟨_,hopen.mem_of_tendsto hh (Eventually.of_forall (fun n => hvu (φ n))), rfl⟩


/-- Open and closed projection with fibers of size at most `N`; the size bound is phrased only
on finite samples, so that no finiteness instance is needed. -/
structure CoverBound {W X : Type*} [TopologicalSpace W] [TopologicalSpace X]
    (f : W → X) (N : ℕ) : Prop where
  openMap : IsOpenMap f
  closedMap : IsClosedMap f
  card_le (x : X) (S : Finset W) (hS : ∀ y ∈ S, f y = x) : S.card ≤ N

namespace CoverBound
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

protected theorem id : CoverBound (id : X → X) 1 where
  openMap := fun _ h => by simpa using h
  closedMap := fun _ h => by simpa using h
  card_le x S hS := by
    apply Finset.card_le_one.mpr
    exact fun i hi j hj => (hS i hi).trans (hS j hj).symm

protected theorem comp {f : X → Y} {g : Y → Z} {M N : ℕ} (hg : CoverBound g N)
    (hf : CoverBound f M) : CoverBound (g ∘ f) (M*N) where
  openMap := hg.openMap.comp hf.openMap
  closedMap := hg.closedMap.comp hf.closedMap
  card_le z S hS := by
    classical
    refine (Finset.card_le_mul_card_image (f := f) S M (fun y _ => hf.card_le y _ ?_)).trans ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · gcongr; apply hg.card_le z
      rintro y hy; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy; exact hS x hx

open Classical in
/-- Sign profiles which are clopen upstairs project to whole connected components downstairs.
Each sampled component can thus witness at most one fiber's worth of sign profiles. -/
protected theorem profiles {f : X → Y} {N : ℕ} (hf : CoverBound f N) {C : Type*}
    (c : X → C) (hc : ∀ s, IsClopen {x | c x = s}) (S : Finset X) (hS : Set.InjOn c S) :
    S.card ≤ N * (S.image (connectedComponent ∘ f)).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro A hA
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hA
  let T := S.filter fun v => connectedComponent (f v) = connectedComponent (f u)
  have hmap (v : T) : ∃ w, c w = c v ∧ f w = f u := by
    let V := {x | c x = c v}
    have hco : IsClopen (f '' V) := ⟨hf.closedMap V (hc _).1,hf.openMap V (hc _).2⟩
    have ha := (Finset.mem_filter.mp v.2).2
    change connectedComponent (f (v:X)) = connectedComponent (f u) at ha
    apply hco.connectedComponent_subset (Set.mem_image_of_mem f (show (v:X) ∈ V from rfl))
    rw [ha]; exact mem_connectedComponent
  choose w hcw hfw using hmap
  have hw : Function.Injective w := by
    intro i j h
    apply Subtype.ext
    exact hS (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp j.2).1 ((hcw i).symm.trans ((congrArg c h).trans (hcw j)))
  have hh := hf.card_le (f u) (Finset.univ.image w) (by
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact hfw i)
  simpa [Finset.card_image_of_injective _ hw, T, Function.comp_def] using hh

end CoverBound

theorem rootCoverBound {X : Type*} [PseudoMetricSpace X] (F : X → ℝ[X]) (N : ℕ)
    (hF : Continuous fun z : X × ℝ => (F z.1).eval z.2)
    (hm : ∀ x, (F x).Monic) (hd : ∀ x, (F x).natDegree ≤ N)
    (hc : ∀ j, Continuous (fun x => (F x).coeff j))
    (hs : ∀ x r, (F x).IsRoot r → (F x).derivative.eval r ≠ 0) :
    CoverBound (rootProj F) N where
  openMap := isOpenMap_rootProj F hF hs
  closedMap := isClosedMap_rootProj F N hF hm hd hc
  card_le x S hS := by
    classical
    refine (Finset.card_le_card_of_injOn (t := (F x).roots.toFinset) (fun z : RootLoc F => z.1.2) ?_ ?_).trans
      (Multiset.toFinset_card_le _ |>.trans ((F x).card_roots'.trans (hd x)))
    · intro z hz; rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hm x).ne_zero]
      rw [← hS z hz]; exact z.2
    · intro z hz w hw h
      exact Subtype.ext (Prod.ext ((hS z hz).trans (hS w hw).symm) h)

end Erdos1083.Trace

end

-- From Work3/OneStep.lean

/- One monic/simple-root wall projection and finite replacement. -/

noncomputable section

open Finset Function Set Topology Polynomial MvPolynomial
namespace Erdos1083.Trace.Projection
variable {m : ℕ}

abbrev Param := Fin m → ℝ

/-- Specialize all variables except the first coordinate. -/
def atParam (f : MvPolynomial (Fin (m+1)) ℝ) (x : Fin m → ℝ) : Polynomial ℝ :=
  ((finSuccEquiv _ _ f).map (MvPolynomial.eval x))

lemma eval_atParam (f : MvPolynomial (Fin (m+1)) ℝ) (x : Fin m → ℝ) (t : ℝ) :
    (atParam f x).eval t = MvPolynomial.eval (Fin.cons t x) f :=
  (MvPolynomial.eval_eq_eval_mv_eval' x t f).symm

lemma atParam_coeff (f : MvPolynomial (Fin (m+1)) ℝ) (x : Fin m → ℝ) (i : ℕ) :
    (atParam f x).coeff i = MvPolynomial.eval x ((finSuccEquiv ℝ m f).coeff i) := by simp [atParam]

abbrev first (f : MvPolynomial (Fin (m+1)) ℝ) := finSuccEquiv ℝ m f

/-- If a base parameter avoids the resultant/discriminant projection, every real fiber root is
simple and avoids the test polynomial as well. -/
lemma safe_real (f g : MvPolynomial (Fin (m+1)) ℝ) (hpos : 0 < (first f).natDegree)
    (x : Fin m → ℝ) (h : MvPolynomial.eval x (safeProj f g) ≠ 0) :
    ∀ t : ℝ, (atParam f x).IsRoot t → g.eval (Fin.cons t x) ≠ 0 ∧ (atParam f x).derivative.eval t ≠ 0 := by
  intro t ht
  have hroot : MvPolynomial.eval (Fin.cons t x) f = 0 := (eval_atParam ..).symm.trans ht
  change MvPolynomial.eval x (project f g * (first f).resultant (first f).derivative) ≠ 0 at h
  rw [map_mul] at h
  have hd := right_ne_zero_of_mul h
  have hg := left_ne_zero_of_mul h
  refine ⟨fun e => hg (eval_proj_eq_zero f g x t hroot e hpos), ?_⟩
  rw [←Polynomial.resultant_map_map] at hd
  obtain ⟨A,B,_,_,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    ((first f).map (MvPolynomial.eval x)) ((first f).derivative.map (MvPolynomial.eval x))
    Polynomial.natDegree_map_le Polynomial.natDegree_map_le (Or.inl hpos.ne')
  intro hs
  have := congrArg (Polynomial.eval t) he
  have h₀ : Polynomial.eval t (atParam f x) = 0 := ht
  apply hd
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C] at this
  change Polynomial.eval t (atParam f x) * _ + Polynomial.eval t ((first f).derivative.map (MvPolynomial.eval x)) * _ = _ at this
  rw [←Polynomial.derivative_map] at this
  rw [h₀, show ((Polynomial.map (MvPolynomial.eval x) (first f)).derivative).eval t = 0 from hs, zero_mul, zero_mul, add_zero] at this
  rw [← (first f).derivative_map (MvPolynomial.eval x)]
  exact this.symm

end Erdos1083.Trace.Projection

namespace Erdos1083.Trace.Projection
variable {m : ℕ}

theorem map_resultant_safe {f g : MvPolynomial (Fin (m+1)) ℝ}
    (hm : (first f).Monic) (x : Fin m → ℝ)
    (he : ∀ t : ℂ, ((atParam f x).map (algebraMap ℝ ℂ)).eval t = 0 →
      ((atParam g x).map (algebraMap ℝ ℂ)).eval t ≠ 0 ∧
        ((atParam f x).map (algebraMap ℝ ℂ)).derivative.eval t ≠ 0) :
    MvPolynomial.eval x (safeProj f g) ≠ 0 := by
  let ψ : MvPolynomial (Fin m) ℝ →+* ℂ := (algebraMap ℝ ℂ).comp (MvPolynomial.eval x)
  have hmap (q : MvPolynomial (Fin (m+1)) ℝ) :
      Polynomial.map ψ (first q) = Polynomial.map (algebraMap ℝ ℂ) (atParam q x) :=
    (Polynomial.map_map ..).symm
  have hf' : (first f).derivative.map ψ = ((atParam f x).map (algebraMap ℝ ℂ)).derivative := by
    rw [←Polynomial.derivative_map,hmap]
  have heq (v : MvPolynomial (Fin m) ℝ) (hv : ψ v ≠ 0) : MvPolynomial.eval x v ≠ 0 := by
    intro e; apply hv; change (algebraMap ℝ ℂ) (MvPolynomial.eval x v) = 0; rw [e,map_zero]
  apply heq
  rw [safeProj,map_mul]
  apply mul_ne_zero
  · refine (map_resultant_ne_zero_iff ψ (first f) (first g) hm).mpr ?_
    rw [hmap,hmap]
    intro t; exact or_iff_not_imp_left.mpr fun h => (he t (not_ne_iff.mp h)).1
  · refine (map_resultant_ne_zero_iff ψ (first f) (first f).derivative hm).mpr ?_
    rw [hmap,hf']
    intro t; exact or_iff_not_imp_left.mpr fun h => (he t (not_ne_iff.mp h)).2

end Erdos1083.Trace.Projection

namespace Erdos1083.Trace.Projection
variable {m : ℕ}

private lemma compFiber_clopen {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (A : Set X) : IsClopen {x : X | connectedComponent x = A} := by
  by_cases h : ∃ x, connectedComponent x = A
  · obtain ⟨u,rfl⟩ := h
    have he : {x : X | connectedComponent x = connectedComponent u} = connectedComponent u := by
      ext x; constructor
      · intro h; change connectedComponent x = connectedComponent u at h
        rw [←h]; exact mem_connectedComponent
      · exact fun h => (connectedComponent_eq h).symm
    rw [he]; exact isClopen_connectedComponent
  · convert! isClopen_empty (X := X); ext x
    simp only [mem_ofPred_eq, Set.notMem_empty, iff_false]; exact fun e => h ⟨x,e⟩

open Classical in
/-- The number of sampled distinct components upstairs on a monic wall, excluding the critical
and zero projections, is at most the degree in the removed coordinate times that downstairs. -/
theorem card_component_on_regular_eqn (f g : MvPolynomial (Fin (m+1)) ℝ)
    (hm : (first f).Monic) (hd : 0 < (first f).natDegree) (S : Finset (Fin (m+1) → ℝ))
    (hwall : ∀ z ∈ S, MvPolynomial.eval z f = 0)
    (hsafe : ∀ z ∈ S, MvPolynomial.eval (Fin.tail z) (safeProj f g) ≠ 0)
    (hsep : Set.InjOn (connectedComponentIn {z | MvPolynomial.eval z g ≠ 0}) S) :
    S.card ≤ (first f).natDegree *
      (S.image (fun z => connectedComponentIn {x | MvPolynomial.eval x (safeProj f g) ≠ 0} (Fin.tail z))).card := by
  classical
  let U := {z | MvPolynomial.eval z g ≠ 0}
  let V := {x | MvPolynomial.eval x (safeProj f g) ≠ 0}
  have hU : IsOpen U := (isOpen_ne (x := (0:ℝ))).preimage g.continuous_eval
  let : LocallyConnectedSpace U := hU.locallyConnectedSpace
  let F : V → ℝ[X] := fun x => atParam f x.val
  let W := RootLoc F
  let π := rootProj F
  have hsafe' (w : W) : MvPolynomial.eval (Fin.cons w.val.2 w.val.1.val) g ≠ 0 ∧
      (F w.val.1).derivative.eval w.val.2 ≠ 0 := safe_real f g hd _ w.val.1.property _ w.property
  let φ : W → U := fun w => ⟨Fin.cons w.val.2 w.val.1.val,(hsafe' w).1⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk; exact continuous_subtype_val.snd.finCons (A := fun _ : Fin (m+1) => ℝ) continuous_subtype_val.fst.subtype_val
  let lab := fun w : W => connectedComponent (φ w)
  have hcl (A : Set U) : IsClopen {w | lab w = A} := (compFiber_clopen A).preimage hφ
  have hcont : Continuous (fun z : V × ℝ => (F z.1).eval z.2) := by
    change Continuous (fun z : V × ℝ => (atParam f z.1.val).eval z.2)
    simp only [eval_atParam]
    exact f.continuous_eval.comp (continuous_snd.finCons (A := fun _ : Fin (m+1) => ℝ) continuous_fst.subtype_val)
  have hcover : CoverBound π (first f).natDegree := rootCoverBound F _ hcont
    (fun x => hm.map _) (fun x => (hm.natDegree_map _).le)
    (fun i => by simpa only [F, atParam_coeff] using! (((first f).coeff i).continuous_eval.comp continuous_subtype_val))
    (fun x r hr => (hsafe' ⟨(x,r),hr⟩).2)
  let lift (s : S) : W := ⟨(⟨Fin.tail s.val, hsafe _ s.property⟩, s.val 0), by
    change (atParam f (Fin.tail s.val)).eval (s.val 0) = 0
    simpa only [eval_atParam,Fin.cons_self_tail] using hwall s.val s.property⟩
  have lift_val (s : S) : ((φ (lift s)):Fin (m+1) → ℝ) = s.val := Fin.cons_self_tail _
  have hsep' : Function.Injective (lab ∘ lift) := by
    intro a b e
    change connectedComponent (φ (lift a)) = connectedComponent (φ (lift b)) at e
    apply Subtype.ext <| hsep a.property b.property ?_
    simpa only [←lift_val a,←lift_val b, Function.comp_apply] using
      (show connectedComponentIn U (φ (lift a)).val = connectedComponentIn U (φ (lift b)).val from by
        simpa only [connectedComponentIn_eq_image (φ (lift _)).property] using congrArg (Subtype.val '' ·) e)
  let valKey := fun c : Set V => ((↑) : V → Fin m → ℝ) '' c
  have key_eq (s : S) : valKey (connectedComponent (π (lift s))) = connectedComponentIn V (Fin.tail s.val) :=
    (connectedComponentIn_eq_image (hsafe s.val s.property)).symm
  have hkey : Function.Injective valKey := (Set.image_injective.mpr Subtype.coe_injective)
  have hv := hcover.profiles lab hcl (Finset.univ.image lift) (by
    rintro a ha b hb e
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg lift (hsep' e))
  rw [Finset.card_image_of_injective _ (hsep'.of_comp), Finset.card_univ, Fintype.card_coe] at hv
  refine hv.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Finset.card_image_of_injective _ hkey]
  apply Finset.card_le_card
  intro a ha; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hw
  exact Finset.mem_image.mpr ⟨s.val,s.property,(key_eq s).symm⟩

end Erdos1083.Trace.Projection

end

-- From Work3/Perturb.lean

/- Finite perturbation to monic, regular root equations and nonzero projection samples. -/

noncomputable section
open Finset Set Filter Topology Polynomial MvPolynomial
namespace Erdos1083.Trace.Projection
variable {m : ℕ}

/-- A bounded-degree monic equation obtained by tilting and shifting. -/
def tilt (p : MvPolynomial (Fin (m+1)) ℝ) (D : ℕ) (B c : ℝ) :=
  (MvPolynomial.X 0)^(D+1) + (MvPolynomial.C B * p + MvPolynomial.C c)

@[simp] lemma eval_tilt (p : MvPolynomial (Fin (m+1)) ℝ) (D : ℕ) (B c : ℝ) (x : Fin (m+1) → ℝ) :
    MvPolynomial.eval x (tilt p D B c) = x 0^(D+1) + B*MvPolynomial.eval x p + c := by simp [tilt,add_assoc]

lemma totalDegree_tilt (p : MvPolynomial (Fin (m+1)) ℝ) (D : ℕ) (hp : p.totalDegree ≤ D) (B c : ℝ) :
    (tilt p D B c).totalDegree ≤ D+1 := by
  apply (totalDegree_add ..).trans
  apply max_le; exact (totalDegree_X_pow ..).le
  apply (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans ?_) ?_) <;> simp only [totalDegree_C, zero_add] <;> omega

lemma first_tilt_monic_deg (p : MvPolynomial (Fin (m+1)) ℝ) (D : ℕ) (hp : p.totalDegree ≤ D)
    (B c : ℝ) : (first (tilt p D B c)).Monic ∧ (first (tilt p D B c)).natDegree = D+1 := by
  let v := MvPolynomial.C B * p + MvPolynomial.C c
  have hdeg : v.totalDegree ≤ D :=
    (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by simpa using hp)) (by simp))
  have hv : (first v).natDegree < D+1 := ((natDegree_finSuccEquiv v).le.trans ((degreeOf_le_totalDegree ..).trans hdeg)).trans_lt (by omega)
  have heq : first (tilt p D B c) = Polynomial.X^(D+1) + first v := by simp [tilt,first,v,finSuccEquiv_X_zero]
  rw [heq]
  exact ⟨monic_X_pow_add ((degree_le_natDegree).trans_lt (by exact_mod_cast hv)),by simpa using natDegree_add_eq_left_of_natDegree_lt (p := Polynomial.X^(D+1)) (q := first v) (by simpa using hv)⟩

def cAt (p : MvPolynomial (Fin (m+1)) ℝ) (x : Fin m → ℝ) : ℂ[X] :=
  (atParam p x).map (algebraMap ℝ ℂ)

private lemma finSuccEquiv_C (c : ℝ) : (finSuccEquiv ℝ m) (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
  (finSuccEquiv ℝ m).commutes c

lemma cAt_tilt_add (p : MvPolynomial (Fin (m+1)) ℝ) (D : ℕ) (B c : ℝ) (x : Fin m → ℝ) :
    cAt (tilt p D B c) x = cAt (tilt p D B 0) x + Polynomial.C (c:ℂ) := by
  simp [cAt,atParam,tilt,add_assoc,finSuccEquiv_C]

/-- Choose the small constant shift in `(0,1)` to make *all* specialized complex root fibers over
`S` simple. Only finitely many critical values are forbidden. -/
lemma exists_regular_tilt (p : MvPolynomial (Fin (m+1)) ℝ) (D : ℕ) (hp : p.totalDegree ≤ D)
    (B : ℝ) (S : Finset (Fin m → ℝ)) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x ∈ S, ∀ t : ℂ,
    Polynomial.eval t (cAt (tilt p D B c) x) = 0 → (cAt (tilt p D B c) x).derivative.eval t ≠ 0 := by
  classical
  let F := tilt p D B 0
  have hFD := first_tilt_monic_deg p D hp B 0
  have hd (x) : (cAt F x).derivative ≠ 0 := by
    apply Polynomial.derivative_ne_zero.mpr
    change (((first F).map (MvPolynomial.eval x)).map (algebraMap ℝ ℂ)).natDegree ≠ 0
    rw [(hFD.1.map _).natDegree_map _, hFD.1.natDegree_map _,hFD.2]; omega
  let bad := S.biUnion fun x => (cAt F x).derivative.roots.toFinset.image (fun t => -((cAt F x).eval t).re)
  obtain ⟨c,⟨hc₀,hc₁⟩,hc⟩ := (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).exists_notMem_finset bad
  refine ⟨c,hc₀,hc₁,?_⟩; intro x hx t hroot hderiv
  rw [cAt_tilt_add, Polynomial.derivative_add, derivative_C, add_zero] at hderiv
  rw [cAt_tilt_add, Polynomial.eval_add, Polynomial.eval_C] at hroot
  have he : -((cAt F x).eval t).re = c := by
    have := congrArg Complex.re hroot
    simp at this; change -(Polynomial.eval t _).re = _; dsimp [F] at *; linarith
  apply hc; apply Finset.mem_biUnion.mpr
  exact ⟨x,hx,Finset.mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hd x)).mpr hderiv),he⟩⟩

def buffer (g : MvPolynomial (Fin (m+1)) ℝ) (ε : ℝ) := g^2 - MvPolynomial.C ε

lemma buffer_degree (g : MvPolynomial (Fin (m+1)) ℝ) (ε : ℝ) :
    (buffer g ε).totalDegree ≤ g.totalDegree*2 := by
  exact (totalDegree_sub ..).trans (max_le (by simpa [mul_comm] using totalDegree_pow g 2) (by simp))

@[simp] lemma eval_buffer (g : MvPolynomial (Fin (m+1)) ℝ) (ε : ℝ) (x : Fin (m+1) → ℝ) :
    MvPolynomial.eval x (buffer g ε) = (MvPolynomial.eval x g)^2 - ε := by simp [buffer]

/-- At finitely many simple monic wall fibers, one can buffer a nonzero test `g` by `g²−ε` to
avoid zeros of its resultant on all witnesses. -/
lemma exists_safe_buffer (f g : MvPolynomial (Fin (m+1)) ℝ) (hm : (first f).Monic)
    (δ : ℝ) (hδ : 0<δ) (S : Finset (Fin m → ℝ))
    (hs : ∀ x ∈ S, ∀ t : ℂ, (cAt f x).eval t = 0 → (cAt f x).derivative.eval t ≠ 0) :
    ∃ ε : ℝ, 0<ε ∧ ε<δ ∧ ∀ x ∈ S, MvPolynomial.eval x (safeProj f (buffer g ε)) ≠ 0 := by
  classical
  let bad := S.biUnion fun x => (cAt f x).roots.toFinset.image (fun t => ((cAt g x).eval t ^ 2).re)
  obtain ⟨ε,⟨hε₀,hεδ⟩,hε⟩ := (Set.Ioo_infinite hδ).exists_notMem_finset bad
  refine ⟨ε,hε₀,hεδ,?_⟩
  intro x hx; apply map_resultant_safe hm _
  intro t ht; refine ⟨?_,hs _ hx t ht⟩
  intro hc
  apply hε
  have he : cAt (buffer g ε) x = (cAt g x)^2 - Polynomial.C (ε:ℂ) := by
    simp [buffer,cAt,atParam,finSuccEquiv_C]
  change (cAt (buffer g ε) x).eval t = 0 at hc
  rw [he, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, sub_eq_zero] at hc
  have hmem : t ∈ (cAt f x).roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ((hm.map _).map _).ne_zero).mpr ht)
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨t,hmem,by simpa [cAt] using congrArg Complex.re hc⟩⟩

end Erdos1083.Trace.Projection

end

-- From Work3/Lift.lean

/- Finite wall-witness lift by sign crossing and small regular perturbations. -/
noncomputable section
open Set Filter Topology Polynomial MvPolynomial
namespace Erdos1083.Trace.Projection
variable {m : ℕ}

private abbrev Uset (g : MvPolynomial (Fin m) ℝ) : Set (Fin m → ℝ) := {z | MvPolynomial.eval z g ≠ 0}

private lemma component_buffer_subset (g : MvPolynomial (Fin (m+1)) ℝ) (ε : ℝ) (he : 0 ≤ ε)
    {z : Fin (m+1) → ℝ} (hz : 0 < MvPolynomial.eval z (buffer g ε)) :
    connectedComponentIn (Uset (buffer g ε)) z ⊆ connectedComponentIn (Uset g) z := by
  let b := buffer g ε
  let V := connectedComponentIn (Uset b) z
  have hmem : z ∈ V := mem_connectedComponentIn hz.ne'
  have hpos : V ⊆ {w | 0 < MvPolynomial.eval w b} := by
    rcases IsPreconnected.subset_or_subset (isOpen_lt continuous_const b.continuous_eval)
      (isOpen_lt b.continuous_eval continuous_const) (show Disjoint {w | 0 < MvPolynomial.eval w b} {w | MvPolynomial.eval w b < 0} by
        apply Set.disjoint_left.mpr; intro w h h'; exact (lt_asymm (show 0 < MvPolynomial.eval w b from h) h'))
      (show V ⊆ _ by intro w hw; rcases lt_or_gt_of_ne (connectedComponentIn_subset _ _ hw) with h|h; exact Or.inr h; exact Or.inl h)
      isPreconnected_connectedComponentIn with h|h
    · exact h
    · exact False.elim ((lt_asymm hz (h hmem)))
  refine IsPreconnected.subset_connectedComponentIn isPreconnected_connectedComponentIn hmem ?_
  intro w hw
  have hp := hpos hw
  change 0 < MvPolynomial.eval w (buffer g ε) at hp
  rw [eval_buffer] at hp
  intro e; simp [e] at hp; linarith

private lemma large_sign {B c t z : ℝ} {D : ℕ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (h : |t^D| + 1 < B*|z|) :
    (0 < z → 0 < t^D + B*z + c) ∧ (z < 0 → t^D + B*z + c < 0) := by
  constructor
  · intro zpos; rw [abs_of_pos zpos] at h; linarith [neg_abs_le (t^D)]
  · intro zneg; rw [abs_of_neg zneg] at h; linarith [le_abs_self (t^D)]

/-- A regular monic wall and injective lifts with unchanged projected points and unchanged visited
ambient components can be constructed from any finite set of simple-root samples. -/
private theorem exists_regular_lifts (p g : MvPolynomial (Fin (m+1)) ℝ) (D : ℕ)
    (hdeg : p.totalDegree ≤ D) (S : Finset (Fin (m+1) → ℝ))
    (hp : ∀ z ∈ S, MvPolynomial.eval z p = 0)
    (hs : ∀ z ∈ S, (atParam p (Fin.tail z)).derivative.eval (z 0) ≠ 0)
    (hg : ∀ z ∈ S, MvPolynomial.eval z g ≠ 0) :
    ∃ (F : MvPolynomial (Fin (m+1)) ℝ) (t : S → Fin (m+1) → ℝ),
      F.totalDegree ≤ D+1 ∧ (first F).Monic ∧ (first F).natDegree = D+1 ∧
      (∀ z, Fin.tail (t z) = Fin.tail z.val ∧ MvPolynomial.eval (t z) F = 0 ∧
        t z ∈ connectedComponentIn (Uset g) z.val) ∧
      (∀ x ∈ S.image Fin.tail, ∀ r : ℂ, (cAt F x).eval r = 0 → (cAt F x).derivative.eval r ≠ 0) := by
  classical
  let T (z : S) (r : ℝ) := Fin.cons r (Fin.tail z.val)
  have hT (z : S) : Continuous (T z) := continuous_id.finCons (A := fun _ : Fin (m+1) => ℝ) continuous_const
  have hT₀ (z : S) : T z (z.val 0) = z.val := Fin.cons_self_tail _
  have hO : IsOpen (Uset g) := isOpen_ne.preimage g.continuous_eval
  have hcross (z : S) : ∃ a b : ℝ, a ≤ b ∧ (∀ r ∈ Icc a b, T z r ∈ connectedComponentIn (Uset g) z.val) ∧
      MvPolynomial.eval (T z a) p * MvPolynomial.eval (T z b) p < 0 := by
    have hro : (atParam p (Fin.tail z.val)).IsRoot (z.val 0) := by
      rw [Polynomial.IsRoot.def, eval_atParam,Fin.cons_self_tail]; exact hp _ z.property
    have hn : T z ⁻¹' connectedComponentIn (Uset g) z.val ∈ 𝓝 (z.val 0) := by
      refine ((hO.connectedComponentIn.preimage (hT z)).mem_nhds ?_)
      change T z (z.val 0) ∈ connectedComponentIn (Uset g) z.val
      rw [hT₀]; exact mem_connectedComponentIn (hg _ z.property)
    obtain ⟨a,b,hab,hr,ht⟩ := Erdos1083.Trace.exists_sign_cross hro (hs z z.property) hn
    exact ⟨a,b,hab,hr,by simpa [eval_atParam,T] using ht⟩
  choose a b hab hr hcross' using hcross
  have hbound (z : S) (r : ℝ) (hr₀ : MvPolynomial.eval (T z r) p ≠ 0) :
      ∀ᶠ B : ℝ in atTop, |r^(D+1)|+1 < B * |MvPolynomial.eval (T z r) p| := by
    have hpos := abs_pos.mpr hr₀
    filter_upwards [eventually_gt_atTop ((|r^(D+1)|+1)/|MvPolynomial.eval (T z r) p|)] with B hb
    exact (div_lt_iff₀ hpos).mp hb
  have hneA (z : S) := left_ne_zero_of_mul (hcross' z).ne
  have hneB (z : S) := right_ne_zero_of_mul (hcross' z).ne
  have hB : ∀ᶠ B : ℝ in atTop, ∀ z : S, |a z ^ (D+1)|+1 < B*|MvPolynomial.eval (T z (a z)) p| ∧
      |b z ^ (D+1)|+1 < B*|MvPolynomial.eval (T z (b z)) p| :=
    Filter.eventually_all.mpr fun z => (hbound z _ (hneA z)).and (hbound z _ (hneB z))
  obtain ⟨B,hB'⟩ := hB.exists
  obtain ⟨c,hc₀,hc₁,hreg⟩ := exists_regular_tilt p D hdeg B (S.image Fin.tail)
  let F := tilt p D B c
  have heval (z : S) (r : ℝ) : MvPolynomial.eval (T z r) F = r^(D+1)+B*MvPolynomial.eval (T z r) p+c := by
    simp [F, T,eval_tilt]
  have hroots (z : S) : ∃ r ∈ Icc (a z) (b z), MvPolynomial.eval (T z r) F = 0 := by
    have hh₁ := large_sign hc₀.le hc₁.le (hB' z).1
    have hh₂ := large_sign hc₀.le hc₁.le (hB' z).2
    have hw : MvPolynomial.eval (T z (a z)) F * MvPolynomial.eval (T z (b z)) F < 0 := by
      rw [heval,heval]; rcases mul_neg_iff.mp (hcross' z) with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact mul_neg_of_pos_of_neg (hh₁.1 ha) (hh₂.2 hb)
      · exact mul_neg_of_neg_of_pos (hh₁.2 ha) (hh₂.1 hb)
    have hspan : 0 ∈ uIcc (MvPolynomial.eval (T z (a z)) F) (MvPolynomial.eval (T z (b z)) F) := by
      rw [Set.mem_uIcc]; rcases mul_neg_iff.mp hw with ⟨h,h'⟩|⟨h,h'⟩ <;> grind
    obtain ⟨r,hi,hei⟩ := intermediate_value_uIcc (F.continuous_eval.comp (hT z)).continuousOn hspan
    exact ⟨r, (uIcc_of_le (hab z)) ▸ hi, hei⟩
  choose t ht hF using hroots
  have hd := first_tilt_monic_deg p D hdeg B c
  exact ⟨F,fun z => T z (t z), totalDegree_tilt p D hdeg B c,hd.1,hd.2,fun z =>
    ⟨Fin.tail_cons .., hF z, hr z _ (ht z)⟩,hreg⟩

end Erdos1083.Trace.Projection

namespace Erdos1083.Trace.Projection
variable {m : ℕ}

open Classical in
/-- Project a finite component sample off its simple-root wall. The resulting test has degree
linear in the original test degree and the loss of component count is at most the wall degree
plus one. No regularity of unsampled fibers of the original wall equation is assumed. -/
theorem exists_projection_bound (p g : MvPolynomial (Fin (m+1)) ℝ) (D : ℕ)
    (hdeg : p.totalDegree ≤ D) (S : Finset (Fin (m+1) → ℝ))
    (hp : ∀ z ∈ S, MvPolynomial.eval z p = 0)
    (hs : ∀ z ∈ S, (atParam p (Fin.tail z)).derivative.eval (z 0) ≠ 0)
    (hg : ∀ z ∈ S, MvPolynomial.eval z g ≠ 0)
    (hsep : Set.InjOn (connectedComponentIn {z | MvPolynomial.eval z g ≠ 0}) S) :
    ∃ Q : MvPolynomial (Fin m) ℝ, Q.totalDegree ≤
        4*(D+1)*g.totalDegree + 2*(D+1)^2 ∧
      (∀ z ∈ S, MvPolynomial.eval (Fin.tail z) Q ≠ 0) ∧
      S.card ≤ (D+1)*(S.image fun z => connectedComponentIn {x | MvPolynomial.eval x Q ≠ 0} (Fin.tail z)).card := by
  classical
  obtain ⟨F,t,hF,hM,hFD,ht,hreg⟩ := exists_regular_lifts p g D hdeg S hp hs hg
  have htU (z : S) := connectedComponentIn_subset _ _ (ht z).2.2
  change ∀ z : S, MvPolynomial.eval (t z) g ≠ 0 at htU
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ z : S, δ < (MvPolynomial.eval (t z) g)^2 := by
    have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z : S, δ < (MvPolynomial.eval (t z) g)^2 :=
      Filter.eventually_all.mpr fun z => (eventually_lt_nhds (sq_pos_of_ne_zero (htU z))).filter_mono nhdsWithin_le_nhds
    have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
    exact (hp.and hh).exists
  obtain ⟨δ,hδ,hδ'⟩ := hδ
  obtain ⟨ε,hε₀,hεδ,hV⟩ := exists_safe_buffer F g hM δ hδ (S.image Fin.tail) hreg
  let b := buffer g ε
  let Q := safeProj F b
  let T := Finset.univ.image t
  have hpos (z : S) : 0 < MvPolynomial.eval (t z) b := by
    rw [show b=buffer g ε from rfl,eval_buffer]; linarith [hδ' z]
  have hsamp (x y : S) (h : connectedComponentIn (Uset b) (t x) = connectedComponentIn (Uset b) (t y)) : x=y := by
    apply Subtype.ext; apply hsep x.property y.property
    apply Eq.trans (connectedComponentIn_eq (ht x).2.2)
    apply Eq.trans _ (connectedComponentIn_eq (ht y).2.2).symm
    exact connectedComponentIn_eq <| component_buffer_subset g ε hε₀.le (hpos x) <|
      h ▸ mem_connectedComponentIn (hpos y).ne'
  have htinc : Function.Injective t := fun x y e => hsamp x y (by rw [e])
  have hW := card_component_on_regular_eqn F b hM (by omega) T (by
      intro y hy; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy; exact (ht z).2.1)
    (by intro y hy; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy; rw [(ht z).1]; exact hV _ (Finset.mem_image_of_mem _ z.property))
    (by intro z hz w hw h; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hw
        exact congrArg t (hsamp x y h))
  have hcard : T.card=S.card := by simp [T,Finset.card_image_of_injective _ htinc]
  rw [hcard,hFD] at hW
  refine ⟨Q,(safeProj_degree F b).trans ?_,fun z hz => hV _ (Finset.mem_image_of_mem _ hz),hW.trans ?_⟩
  · have hb := buffer_degree g ε
    calc
      _ ≤ 2*(D+1)*(g.totalDegree*2)+2*(D+1)^2 := by gcongr
      _ = _ := by ring
  · apply Nat.mul_le_mul_left _; apply Finset.card_le_card
    intro A hA; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz; rw [(ht x).1]
    exact Finset.mem_image_of_mem _ x.property

end Erdos1083.Trace.Projection

end

-- From Work3/AlgebraCharts.lean

/- Splitting a bounded-degree algebraic wall into simple-root charts. -/
noncomputable section
open Function Set MvPolynomial Polynomial Finsupp
namespace Erdos1083.Trace

lemma pderiv_degree_lt {ι : Type*} (i : ι) (p : MvPolynomial ι ℝ) (h : (pderiv i p) ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hp0 : 0 < p.totalDegree := by
    by_contra! h0; obtain hp := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
    rw [hp, pderiv_C] at h; exact h rfl
  rw [←Nat.le_sub_one_iff_lt hp0]
  change (pderiv i p).support.sup _ ≤ _
  apply Finset.sup_le; intro j hj
  have hh := MvPolynomial.mem_support_iff.mp hj
  rw [coeff_pderiv] at hh
  have hn := le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hh))
  change (j + single i 1).degree ≤ p.totalDegree at hn
  simp only [map_add,degree_single] at hn
  change j.degree ≤ p.totalDegree - 1; omega

lemma exists_regular_charts {ι : Type*} (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    ∃ l : List (MvPolynomial ι ℝ × ι), l.length ≤ p.totalDegree ∧
      (∀ z ∈ l, z.1.totalDegree ≤ p.totalDegree) ∧
      ∀ x, MvPolynomial.eval x p = 0 → ∃ z ∈ l,
        MvPolynomial.eval x z.1 = 0 ∧ MvPolynomial.eval x (pderiv z.2 z.1) ≠ 0 := by
  classical
  induction hn : p.totalDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases h0 : n = 0
    · have hpc := totalDegree_eq_zero_iff_eq_C.mp (hn.trans h0)
      refine ⟨[],by simp,by simp,?_⟩
      intro x hz; exfalso; rw [hpc,MvPolynomial.eval_C] at hz; apply hp; rw [hpc,hz,map_zero]
    · obtain ⟨j,hjp,hj⟩ : ∃ j ∈ p.support, j ≠ 0 := by
        by_contra! he
        apply h0; rw [←hn]
        change p.support.sup _ = 0
        apply le_antisymm _ (Nat.zero_le _); apply Finset.sup_le
        intro j hj; rw [he j hj]; rfl
      obtain ⟨i,hi⟩ : ∃ i, j i ≠ 0 := by simpa using Finsupp.ne_iff.mp hj
      have hi' : single i 1 ≤ j := single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have hD : pderiv i p ≠ 0 := by
        intro hz
        have := congrArg (MvPolynomial.coeff (j-single i 1)) hz
        rw [coeff_pderiv,tsub_add_cancel_of_le hi',MvPolynomial.coeff_zero] at this
        exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hjp) (by positivity)) this
      have hlt := pderiv_degree_lt i p hD
      obtain ⟨l,hl,hdeg,hcover⟩ := ih _ (show (pderiv i p).totalDegree < n from hn ▸ hlt) _ hD rfl
      refine ⟨(p,i)::l,by simp; omega,?_,?_⟩
      · rintro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hn.le
        · exact ((hdeg _ hz).trans hlt.le).trans hn.le
      · intro x hx; by_cases hd : MvPolynomial.eval x (pderiv i p) = 0
        · obtain ⟨z,hz,he,hh⟩ := hcover x hd
          exact ⟨z,List.mem_cons_of_mem _ hz,he,hh⟩
        · exact ⟨(p,i),by simp,hx,hd⟩

set_option maxHeartbeats 800000 in
lemma first_pderiv {m : ℕ} (p : MvPolynomial (Fin (m+1)) ℝ) :
    Projection.first (pderiv 0 p) = (Projection.first p).derivative := by
  classical
  unfold Projection.first
  induction p using MvPolynomial.induction_on with
  | C a => rw [pderiv_C,map_zero,show (finSuccEquiv ℝ m) (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) from (finSuccEquiv ℝ m).commutes a,derivative_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,derivative_add]
  | mul_X p i hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,hp,map_mul,Polynomial.derivative_mul]
    congr 1
    have hi : (finSuccEquiv ℝ m) (pderiv (0 : Fin (m+1)) (MvPolynomial.X i)) = ((finSuccEquiv ℝ m) (MvPolynomial.X i)).derivative := by
      cases i using Fin.cases with
      | zero => simp [finSuccEquiv_X_zero]
      | succ i => simp [finSuccEquiv_X_succ]
    rw [hi]

lemma eval_pderiv_zero {m : ℕ} (p : MvPolynomial (Fin (m+1)) ℝ) (x : Fin (m+1) → ℝ) :
    MvPolynomial.eval x (pderiv 0 p) = (Projection.atParam p (Fin.tail x)).derivative.eval (x 0) := by
  have h := Projection.eval_atParam (pderiv 0 p) (Fin.tail x) (x 0)
  rw [Fin.cons_self_tail] at h; rw [←h]
  change Polynomial.eval _ (Polynomial.map _ (Projection.first (pderiv 0 p))) = Polynomial.eval _ (Polynomial.derivative (Polynomial.map _ (Projection.first p)))
  rw [first_pderiv,Polynomial.derivative_map]

end Erdos1083.Trace

end

-- From Work3/TraceBound.lean

/- Dimension-sensitive component bound for polynomial sections under algebraic dependence of
small coordinate projections. The ambient hypothesis is precisely the full-dimensional Milnor
component bound proved in `Work.ComponentBound`, stated here separately to isolate dependencies. -/

noncomputable section
open Finset Function Topology MvPolynomial Set
namespace Erdos1083.Trace

/-- All `k+1` coordinate projections of `E` satisfy a nonzero polynomial relation of degree ≤`D`. -/
def WallDep {m : ℕ} (E : Finset (Fin m → ℝ)) (k D : ℕ) : Prop :=
  ∀ j : Fin (k+1) ↪ Fin m, ∃ p : MvPolynomial (Fin (k+1)) ℝ,
    p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ x ∈ E, eval (x ∘ j) p = 0

private abbrev region {m} (g : MvPolynomial (Fin m) ℝ) := {z | eval z g ≠ 0}

private def recoord {m : ℕ} (e : Equiv.Perm (Fin m)) : (Fin m → ℝ) ≃ₜ (Fin m → ℝ) where
  toFun x := x ∘ e.symm
  invFun x := x ∘ e
  left_inv := by intro x; ext i; simp
  right_inv := by intro x; ext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

private lemma eval_recoord {m : ℕ} (e : Equiv.Perm (Fin m)) (g : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    eval (recoord e x) (rename e g) = eval x g := by
  rw [eval_rename, show (recoord e x ∘ e) = x by funext i; simp [recoord]]

/-- Choosing a single representative per image value. -/
private lemma exists_representatives {α β : Type*} (f : α → β) (E : Finset α) [DecidableEq β] :
    ∃ T ⊆ E, Set.InjOn f T ∧ T.card = (E.image f).card := by
  classical
  obtain ⟨T,hT,hinj,him⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f) (E : Set α) (E.image f)
    (show Set.SurjOn f E ↑(E.image f) from by simp [Set.SurjOn])
  exact ⟨T,hT,hinj, by rw [← him,Finset.card_image_of_injOn hinj]⟩

private theorem chart_induct {m k D : ℕ} (C : ℕ)
    (IH : ∀ T : Finset (Fin m → ℝ), ∀ Q : MvPolynomial (Fin m) ℝ,
      WallDep T k D → (∀ x ∈ T, eval x Q ≠ 0) → Set.InjOn (connectedComponentIn (region Q)) T →
        T.card ≤ C*(Q.totalDegree+1)^k)
    (i : Fin (m+1)) (p g : MvPolynomial (Fin (m+1)) ℝ) (hp : p.totalDegree ≤ D)
    (T : Finset (Fin (m+1) → ℝ)) (hdep : WallDep T k D)
    (hp₀ : ∀ x ∈ T, eval x p = 0) (hp' : ∀ x ∈ T, eval x (pderiv i p) ≠ 0)
    (hg : ∀ x ∈ T, eval x g ≠ 0) (hsep : Set.InjOn (connectedComponentIn (region g)) T) :
    T.card ≤ ((D+1)*C*(4*(D+1)+2*(D+1)^2+1)^k)*(g.totalDegree+1)^k := by
  classical
  let e := Equiv.swap i 0
  let H := recoord e
  let p' := rename e p
  let g' := rename e g
  let T' := T.image H
  let E := T'.image Fin.tail
  have He (u : MvPolynomial (Fin (m+1)) ℝ) : H '' region u = region (rename e u) := by
    ext z; obtain ⟨x,rfl⟩ := H.surjective z
    rw [H.injective.mem_set_image]
    exact (congrArg (· ≠ 0) (eval_recoord e u x).symm).to_iff
  have hs' : Set.InjOn (connectedComponentIn (region g')) T' := by
    intro z hz w hw h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    apply congrArg H; apply hsep hx hy
    apply (Set.image_injective.mpr H.injective)
    rwa [H.image_connectedComponentIn (hg _ hx),H.image_connectedComponentIn (hg _ hy),He] 
  have hp'₀ : ∀ z ∈ T', eval z p' = 0 := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [eval_recoord]; exact hp₀ _ hx
  have hsimp : ∀ z ∈ T', (Projection.atParam p' (Fin.tail z)).derivative.eval (z 0) ≠ 0 := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [←eval_pderiv_zero]
    have hei : e i = 0 := Equiv.swap_apply_left ..
    rw [←hei, pderiv_rename e.injective,eval_recoord]; exact hp' _ hx
  have hg'₀ : ∀ z ∈ T', eval z g' ≠ 0 := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [eval_recoord]; exact hg _ hx
  obtain ⟨Q,hQD,hQE,hCT⟩ := Projection.exists_projection_bound p' g' D
    ((totalDegree_rename_le e p).trans hp) T' hp'₀ hsimp hg'₀ hs'
  have hdepE : WallDep E k D := by
    intro j
    obtain ⟨u,hu,hud,hv⟩ := hdep ((j.trans (Fin.succEmb m)).trans e.symm.toEmbedding)
    refine ⟨u,hu,hud,?_⟩; intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact hv _ hx
  obtain ⟨A,hAE,hAI,hAQ⟩ := exists_representatives (connectedComponentIn (region Q)) E
  have hdepA : WallDep A k D := by
    intro j; obtain ⟨q,hq,hd,he⟩ := hdepE j; exact ⟨q,hq,hd,fun x hx => he x (hAE hx)⟩
  have hcap := IH A Q hdepA (by
    intro x hx; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (hAE hx); exact hQE _ hz) hAI
  have hcor : (E.image (connectedComponentIn (region Q))).card ≤ C*(Q.totalDegree+1)^k := hAQ ▸ hcap
  have hqbound : Q.totalDegree+1 ≤ (4*(D+1)+2*(D+1)^2+1)*(g.totalDegree+1) := by
    have hg'd : g'.totalDegree ≤ g.totalDegree := totalDegree_rename_le _ _
    calc
      _ ≤ (4*(D+1)*g.totalDegree + 2*(D+1)^2)+1 := by gcongr; exact hQD.trans (by gcongr)
      _ ≤ _ := by nlinarith
  calc
    T.card = T'.card := (Finset.card_image_of_injective _ H.injective).symm
    _ ≤ (D+1)*(E.image (connectedComponentIn (region Q))).card := by simpa [E,Finset.image_image,Function.comp_def,region] using hCT
    _ ≤ (D+1)*(C*(Q.totalDegree+1)^k) := Nat.mul_le_mul_left _ hcor
    _ ≤ (D+1)*(C*((4*(D+1)+2*(D+1)^2+1)*(g.totalDegree+1))^k) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end Erdos1083.Trace

namespace Erdos1083.Trace

/-- The unrestricted finite component bound, available unconditionally as
`Erdos1083.Partition.card_nonzeroComponent_representatives`. -/
def AmbientBound (m : ℕ) : Prop :=
  ∀ (g : MvPolynomial (Fin m) ℝ) (S : Finset (Fin m → ℝ)), (∀ x ∈ S, eval x g ≠ 0) →
    Set.InjOn (connectedComponentIn {x | eval x g ≠ 0}) S → S.card ≤ (4*g.totalDegree+4*m+1)^m

/-- Dimension-sensitive section bound: for a `k`-dimensional bounded-complexity set (expressed
by degree-`D` dependence on each `k+1` coordinate projection), a finite sample of distinct
components of the complement of a degree-`B` polynomial has size `O((B+1)^k)`. -/
theorem wall_component_representatives (m k D : ℕ) (H : ∀ j, j ≤ k → AmbientBound j) :
    ∃ C : ℕ, ∀ (S : Finset (Fin m → ℝ)) (g : MvPolynomial (Fin m) ℝ), WallDep S k D →
      (∀ x ∈ S, eval x g ≠ 0) → Set.InjOn (connectedComponentIn {x | eval x g ≠ 0}) S →
      S.card ≤ C*(g.totalDegree+1)^k := by
  classical
  have hbase {u : ℕ} (hu : u ≤ k) : ∃ C : ℕ, ∀ (S : Finset (Fin u → ℝ)) (g : MvPolynomial (Fin u) ℝ), WallDep S k D →
      (∀ x ∈ S, eval x g ≠ 0) → Set.InjOn (connectedComponentIn {x | eval x g ≠ 0}) S → S.card ≤ C*(g.totalDegree+1)^k := by
    refine ⟨(4*u+5)^u,?_⟩; intro S g _ hg hs
    calc S.card ≤ (4*g.totalDegree+4*u+1)^u := H u hu g S hg hs
         _ ≤ ((4*u+5)*(g.totalDegree+1))^u := by gcongr; nlinarith
         _ = (4*u+5)^u * (g.totalDegree+1)^u := mul_pow ..
         _ ≤ _ := by gcongr; omega
  induction m with
  | zero => exact hbase (Nat.zero_le _)
  | succ m ih =>
    by_cases hm : m+1 ≤ k
    · exact hbase hm
    · obtain ⟨C,hC⟩ := ih
      refine ⟨D*((D+1)*C*(4*(D+1)+2*(D+1)^2+1)^k),?_⟩
      intro S g hdep hg hsep
      let j := Fin.castLEEmb (show k+1 ≤ m+1 by omega)
      obtain ⟨p,hp,hpd,hpe⟩ := hdep j
      let u := rename j p
      have hu : u ≠ 0 := (map_ne_zero_iff (rename j) (rename_injective j j.injective)).mpr hp
      have hud := (totalDegree_rename_le (R := ℝ) j p).trans hpd
      obtain ⟨l,hcard,hdegree,hcover⟩ := exists_regular_charts u hu
      let T (z : MvPolynomial (Fin (m+1)) ℝ × Fin (m+1)) :=
        S.filter (fun x => eval x z.1 = 0 ∧ eval x (pderiv z.2 z.1) ≠ 0)
      have hsub : S ⊆ l.toFinset.biUnion T := by
        intro x hx
        have huv : eval x u = 0 := by rw [show u=rename j p from rfl,eval_rename]; exact hpe x hx
        obtain ⟨z,hz,h₀,h₁⟩ := hcover x huv
        exact mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr hz,mem_filter.mpr ⟨hx,h₀,h₁⟩⟩
      let K := (D+1)*C*(4*(D+1)+2*(D+1)^2+1)^k*(g.totalDegree+1)^k
      have hcount (z) (hz : z ∈ l.toFinset) : (T z).card ≤ K := by
        have hs (x) (hx : x ∈ T z) := Finset.mem_filter.mp hx
        exact chart_induct C hC z.2 z.1 g ((hdegree z (List.mem_toFinset.mp hz)).trans hud) (T z)
          (by intro j'; obtain ⟨q,hq,hqd,heq⟩ := hdep j'; exact ⟨q,hq,hqd,fun x hx => heq x (hs x hx).1⟩)
          (fun x hx => (hs x hx).2.1) (fun x hx => (hs x hx).2.2) (fun x hx => hg x (hs x hx).1)
          (hsep.mono (fun x hx => (hs x hx).1))
      calc S.card ≤ (l.toFinset.biUnion T).card := Finset.card_le_card hsub
           _ ≤ _ := card_biUnion_le
           _ ≤ ∑ _ ∈ l.toFinset, K := Finset.sum_le_sum hcount
           _ = l.toFinset.card * K := by simp
           _ ≤ D*K := by gcongr; exact l.toFinset_card_le.trans (hcard.trans hud)
           _ = _ := by dsimp [K]; ring

open Classical in
/-- Image version counting components visited, without assuming one witness per component. -/
theorem wall_component_image (m k D : ℕ) (H : ∀ j, j ≤ k → AmbientBound j) :
    ∃ C : ℕ, ∀ (E : Finset (Fin m → ℝ)) (g : MvPolynomial (Fin m) ℝ), WallDep E k D →
      (∀ x ∈ E, eval x g ≠ 0) →
      (E.image (connectedComponentIn {x | eval x g ≠ 0})).card ≤ C*(g.totalDegree+1)^k := by
  classical
  obtain ⟨C,hC⟩ := wall_component_representatives m k D H
  refine ⟨C,?_⟩; intro E g hdep hg
  obtain ⟨S,hSE,hS,he⟩ := exists_representatives (connectedComponentIn (region g)) E
  rw [←he]
  apply hC S g _ (fun x hx => hg x (hSE hx)) hS
  intro j; obtain ⟨p,hp,hpd,h⟩ := hdep j
  exact ⟨p,hp,hpd,fun x hx => h x (hSE hx)⟩

end Erdos1083.Trace

end
