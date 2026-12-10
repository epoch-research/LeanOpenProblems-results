import Submission.MetricCuts

/-! # Distance-palette bounds on a projective patch of the unit three-sphere -/

open Finset MvPolynomial Module
open scoped BigOperators Pointwise
namespace Erdos1083.CurvePalette
namespace Patch

variable {A R ι : Type*} {n : ℕ}

/-- The height-one homogeneous representative of an affine patch. -/
noncomputable def lift (y:Euc n) : Euc (n+1) := WithLp.toLp 2 (Fin.cons 1 y.ofLp)
@[simp] lemma lift_zero (y:Euc n) : lift y 0 = 1 := by simp [lift]
@[simp] lemma lift_succ (y:Euc n) (i:Fin n) : lift y i.succ = y i := by simp [lift]
lemma lift_ne_zero (y:Euc n) : lift y ≠ 0 := fun h => (one_ne_zero : (1:ℝ)≠0) (by simpa using congrArg (fun x : Euc (n+1) => x 0) h)
lemma continuous_lift : Continuous (@lift n) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi; intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ j => exact PiLp.continuous_apply _ _ j

noncomputable def normalize (y:Euc n) := ‖lift y‖⁻¹ • lift y
noncomputable def profile (y:Euc n) (p:Euc (n+1)) := inner ℝ (normalize y) p
lemma continuous_profile (p:Euc (n+1)) : Continuous (profile · p) := by
  have hn : Continuous (@normalize n) := (continuous_lift.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (lift_ne_zero y))).smul continuous_lift
  exact hn.inner continuous_const

noncomputable def project (x:Euc (n+1)) : Euc n := WithLp.toLp 2 (fun i => x i.succ / x 0)

@[simp] lemma project_normalize (y:Euc n) : project (normalize y) = y := by
  ext i; simp [project,normalize,PiLp.smul_apply]; field_simp [norm_ne_zero_iff.mpr (lift_ne_zero y)]
lemma project_neg (p:Euc (n+1)) : project (-p) = project p := by ext i; simp [project]

/-- An actual unit site recovers the sampled direction, up to the sign of its first coordinate. -/
theorem normalize_project {p : Euc (n+1)} (hu : ‖p‖=1) (hz : p 0 ≠ 0) :
    normalize (project p) = p ∨ normalize (project p) = -p := by
  have hl : lift (project p) = (p 0)⁻¹ • p := by
    ext i; cases i using Fin.cases with
    | zero => simp [hz]
    | succ j => simp [project, div_eq_inv_mul]
  simp only [normalize,hl, smul_smul, norm_smul, hu,mul_one, Real.norm_eq_abs,abs_inv, inv_inv]
  rcases le_total 0 (p 0) with h|h
  · left; rw [abs_of_nonneg h,mul_inv_cancel₀ hz,one_smul]
  · right; rw [abs_of_nonpos h,neg_mul,mul_inv_cancel₀ hz,neg_smul,one_smul]

/-- Homogenization takes affine-independent affine representatives into linearly
independent homogeneous representatives. -/
lemma lift_linearIndependent (y:ι→Euc n) (hy : AffineIndependent ℝ y) : LinearIndependent ℝ (fun i => lift (y i)) := by
  rw [linearIndependent_iff']; intro S g h
  have hs (k : Fin (n+1)) := congrArg (fun x:Euc (n+1) => x k) h
  refine hy.eq_zero_of_sum_eq_zero ?_ ?_
  · simpa [WithLp.ofLp_sum] using hs 0
  · ext k; simpa [WithLp.ofLp_sum] using hs k.succ

noncomputable def patchForm (p q:Euc (n+1)) : MvPolynomial (Fin n) ℝ :=
  C (p 0-q 0) + ∑ i, C (p i.succ-q i.succ) * X i

lemma patchForm_degree (p q:Euc (n+1)) : (patchForm p q).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans; apply max_le
  · rw [totalDegree_C]; omega
  · apply totalDegree_finsetSum_le; intro i _; apply (totalDegree_mul _ _).trans; rw [totalDegree_C,totalDegree_X]

lemma patchForm_iff (p q:Euc (n+1)) (y:Euc n) : aeval y.ofLp (patchForm p q)=0 ↔ profile y p = profile y q := by
  have hf : aeval y.ofLp (patchForm p q) = inner ℝ (lift y) (p-q) := by
    simp only [patchForm,map_add,map_sum,map_mul,aeval_C,aeval_X,PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ,lift_zero,lift_succ,one_mul]
    congr 1
    apply sum_congr rfl; intro i _; change (p i.succ - q i.succ)*y i = y i*(p i.succ-q i.succ); ring
  rw [hf, inner_sub_right, sub_eq_zero]
  unfold profile normalize; simp [inner_smul_left,norm_ne_zero_iff.mpr (lift_ne_zero y)]

/-- The coincidence condition of two normalized profiles cuts the *affine* physical 
curve by a linear equation, not a quadratic equation with a squaring artefact. -/
theorem patch_bisectors [CommRing R] [Algebra ℝ R] [IsDomain R] (D : Arcs A (Euc n))
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] R) (hon : ∀ y∈D.carrier, RingHom.ker φ ≤ RingHom.ker (aeval y.ofLp))
    {e : ℕ} (hH : ∀ k, finrank ℝ ((restrictTotalDegree (Fin n) ℝ k).map φ.toLinearMap) ≤ e*(k+1)) (p q : Euc (n+1)) :
    (∀ y ∈ D.carrier, profile y p = profile y q) ∨
      (∀ W : Finset (Euc n), (∀ y∈W, y∈D.carrier ∧ profile y p = profile y q) → W.card ≤ e) := by
  exact linear_cut_alternative D (fun x => x.ofLp) (WithLp.ofLp_injective _).injOn φ hon hH (patchForm p q) (patchForm_degree _ _) _ (fun y _ => patchForm_iff p q y)

/-- Fixed dot products against a rank-three anchor triple cut the unit three-sphere
in at most two points. -/
theorem three_unit_anchors (y: Fin 3 → Euc 3) (hy : AffineIndependent ℝ y) (B:Finset (Euc 4))
    (hu : ∀ p∈B, ‖p‖=1) (ht : ∀ p∈B, ∀ q∈B, ∀ i, profile (y i) p = profile (y i) q) : B.card ≤ 2 := by
  let V := Submodule.span ℝ (Set.range (fun i => lift (y i)))
  have hv : finrank ℝ V = 3 := by simpa [V] using finrank_span_eq_card (lift_linearIndependent y hy)
  have hdim := V.finrank_add_finrank_orthogonal
  change finrank ℝ V + finrank ℝ Vᗮ = finrank ℝ (Euc 4) at hdim
  have h4 := finrank_euclideanSpace_fin (𝕜:=ℝ) (n:=4)
  rw [h4,hv] at hdim
  have hsmall : vectorSpan ℝ (B:Set (Euc 4)) ≤ Vᗮ := by
    rw [vectorSpan_def,Submodule.span_le]; rintro _ ⟨p,hp,q,hq,rfl⟩
    change p-q ∈ Vᗮ
    rw [Submodule.mem_orthogonal]; intro z hz
    induction hz using Submodule.span_induction with
    | mem v h => obtain ⟨i,rfl⟩ := h
                 have he := ht p hp q hq i
                 rw [inner_sub_right, sub_eq_zero]
                 simpa [profile,normalize,inner_smul_left,norm_ne_zero_iff.mpr (lift_ne_zero (y i))] using he
    | zero => simp
    | add u v hu hv ih₁ ih₂ => rw [inner_add_left,ih₁,ih₂,add_zero]
    | smul a u hu ih => rw [inner_smul_left,ih,mul_zero]
  have hcol : Collinear ℝ (B:Set (Euc 4)) := collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hsmall).trans (show finrank ℝ Vᗮ ≤ 1 by omega))
  by_contra! h
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := two_lt_card.mp h
  apply not_collinear_sphere (c:=0) hpq hpr hqr (by simp [hu _ hq,hu _ hp]) (by simp [hu _ hr,hu _ hp])
  exact hcol.subset (Set.insert_subset_iff.mpr ⟨hp,Set.insert_subset_iff.mpr ⟨hq,Set.singleton_subset_iff.mpr hr⟩⟩)


noncomputable def signedPalette (P : Finset (Euc (n+1))) : Finset ℝ := by
  classical
  let T := (insert 0 (distanceSet P)).image (fun r:ℝ => 1-r^2/2)
  exact T ∪ T.image (fun x => -x)

lemma card_signedPalette (P : Finset (Euc (n+1))) : (signedPalette P).card ≤ 2*(distinctDistances P + 1) := by
  classical
  let T := (insert 0 (distanceSet P)).image (fun r:ℝ => 1-r^2/2)
  have hT : T.card ≤ distinctDistances P+1 := card_image_le.trans (card_insert_le _ _)
  apply (card_union_le _ _).trans; change T.card+(T.image (fun x=> -x)).card ≤ _; have hb : (T.image (fun x=> -x)).card ≤ T.card := card_image_le; omega

lemma mem_signedPalette (P : Finset (Euc (n+1))) (p : Euc (n+1)) (hp:p∈P) (q:Euc (n+1)) (hq:q∈P)
    (hz : p 0 ≠ 0) (hp₁ : ‖p‖=1) (hq₁ : ‖q‖=1) : profile (project p) q ∈ signedPalette P := by
  classical
  let T := (insert 0 (distanceSet P)).image (fun r:ℝ => 1-r^2/2)
  have hr : dist p q ∈ insert 0 (distanceSet P) := by
    by_cases h : p=q
    · simp [h]
    · exact mem_insert_of_mem (mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,h⟩,rfl⟩)
  have hdot : inner ℝ p q ∈ T := mem_image.mpr ⟨_,hr,by rw [dist_eq_norm,norm_sub_sq_real,hp₁,hq₁];ring⟩
  change inner ℝ (normalize (project p)) q ∈ T ∪ T.image (fun r => -r)
  rcases normalize_project hp₁ hz with h|h
  · rw [h]; exact mem_union_left _ hdot
  · rw [h,inner_neg_left]; exact mem_union_right _ (mem_image_of_mem _ hdot)

lemma patch_queries (D: Arcs A (Euc 3)) (P : Finset (Euc 4)) (hu : ∀ p∈P, ‖p‖=1) (a:A) (S:Finset ℝ)
    (hn : ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set (Euc 3)))
    (U : Finset (ℕ×ℝ)) (hU : U ∈ ((range (D.site a).card) ×ˢ S).powersetCard 3) :
    (P.filter fun p => ∀ y∈U, profile (D.point a (D.time a y.1)) p = y.2).card ≤ 2 := by
  classical
  let B := P.filter fun p => ∀ q∈U, profile (D.point a (D.time a q.1)) p = q.2
  change B.card ≤ 2
  by_cases hem : B.Nonempty
  · obtain ⟨p,hp⟩ := hem
    have ht {x : ℕ×ℝ} (hx:x∈U) : x.1 < (D.site a).card := mem_range.mp (mem_product.mp ((mem_powersetCard.mp hU).1 hx)).1
    have inj {x y : ℕ×ℝ} (hx:x∈U) (hy:y∈U) (hxy:x≠y) : D.time a x.1 ≠ D.time a y.1 := by
      intro h; apply hxy
      have h' := D.time_inj (ht hx) (ht hy) h
      have h₁ := (mem_filter.mp hp).2 x hx; have h₂ := (mem_filter.mp hp).2 y hy
      exact Prod.ext h' (by rw [← h₁, ← h₂, h'])
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp (show 2<U.card by rw [(mem_powersetCard.mp hU).2]; decide)
    let v := fun k : ℕ×ℝ => D.point a (D.time a k.1)
    have hnc := hn _ (D.time_mem (ht hx)) _ (D.time_mem (ht hy)) _ (D.time_mem (ht hz)) (inj hx hy hxy) (inj hx hz hxz) (inj hy hz hyz)
    apply three_unit_anchors ![v x,v y,v z] (affineIndependent_iff_not_collinear_set.mpr hnc) B (fun p hp => hu _ (mem_filter.mp hp).1)
    intro i hi j hj k
    have HB (t : ℕ×ℝ) (hv:t∈U) : profile (v t) i = profile (v t) j :=
      ((mem_filter.mp hi).2 t hv).trans ((mem_filter.mp hj).2 t hv).symm
    fin_cases k
    · exact HB _ hx
    · exact HB _ hy
    · exact HB _ hz
  · simp [not_nonempty_iff_eq_empty.mp hem]

private lemma patch_scale {s n:ℕ} (hlarge : 256^3*12^6 ≤ n) (hs : s^3 ≤ 64*n^2) :
    ∃ h:ℕ, 12≤h ∧ n≤(64*256^3)*h^6 ∧ 48*s*h^2 ≤ n ∧ h^3 ≤ n ∧ h^3 ≤ Nat.sqrt n := by
  let h := Nat.findGreatest (fun t:ℕ => 256^3*t^6 ≤ n) (n+1)
  have ht : 12 ≤ n+1 := by norm_num at hlarge; omega
  have H : 12 ≤ h := Nat.le_findGreatest ht hlarge
  have Hh : 256^3*h^6 ≤ n := Nat.findGreatest_spec (P := fun t:ℕ => 256^3*t^6 ≤ n) ht hlarge
  have hn : h^6 ≤ n := by norm_num at Hh; omega
  have hle : h ≤ n := le_trans (show h≤h^6 by simpa only [pow_one] using pow_le_pow_right' (by omega : 1≤h) (by decide : 1≤6)) hn
  have Hlt : n < 256^3*(h+1)^6 := lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun t:ℕ => 256^3*t^6 ≤ n) (Nat.lt_succ_self h) (Nat.succ_le_succ hle))
  have HK : n≤(64*256^3)*h^6 := calc
    n ≤ 256^3*(h+1)^6 := Hlt.le
    _ ≤ 256^3*(2*h)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring
  have Hb : (48*s*h^2)^3 ≤ n^3 := calc
    _ ≤ s^3*(256^3 * h^6)/64 := by 
      rw [Nat.le_div_iff_mul_le (by decide)]
      calc _ = (48^3*64)*(s^3*h^6) := by ring
           _ ≤ 256^3*(s^3*h^6) := Nat.mul_le_mul_right _ (by decide)
           _ = _ := by ring
    _ ≤ (64*n^2)*n/64 := by gcongr
    _ = _ := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]; ring
  exact ⟨h,H,HK,(Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp Hb, (pow_le_pow_right' (by omega : 1≤h) (by decide : 3≤6)).trans hn,
    Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hn)⟩

/-- The sphere analogue of `Arcs.dist_arcs`, on the affine chart `x/x₀`. Both signs of
`x₀` may occur, and in particular no common-hemisphere assumption is needed. -/
theorem chart_arcs [CommRing R] [Algebra ℝ R] [IsDomain R] (D : Arcs A (Euc 3))
    (φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] R) (hon : ∀ y∈D.carrier, RingHom.ker φ ≤ RingHom.ker (aeval y.ofLp))
    {e : ℕ} (hH : ∀ k, finrank ℝ ((restrictTotalDegree (Fin 3) ℝ k).map φ.toLinearMap) ≤ e*(k+1))
    (P:Finset (Euc 4)) (hu : ∀ p∈P, ‖p‖=1) (hs₀ : (distinctDistances P)^3 ≤ P.card^2)
    (hc : ∀ a ∈ D.strips, ContinuousOn (D.point a) (D.domain a))
    (hs : ∀ a ∈ D.strips, ∀ t∈D.site a, ∃ p∈P, p 0 ≠ 0 ∧ project p = D.point a t)
    (hn : ∀ a ∈ D.strips, ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set (Euc 3))) :
    ∑ a ∈ D.strips, (D.site a).card ≤ 64*D.strips.card+10^14*(1+e*Nat.sqrt P.card) := by
  classical
  let : LinearOrder (Euc 4) := linearOrderOfSTO WellOrderingRel
  let S := signedPalette P
  let W a t := profile (D.point a (D.time a t))
  have Hv a (ha:a∈D.strips) t (ht:t<(D.site a).card) i (hi:i∈P) : W a t i ∈ S := by
    obtain ⟨p,hp,hz,hy⟩ := hs a ha _ (D.time_mem ht)
    dsimp only [W]; rw [←hy]; exact mem_signedPalette _ _ hp _ hi hz (hu _ hp) (hu _ hi)
  have He i (_hi:i∈P) j (_hj:j∈P): ∑ a∈D.strips, Kinetic.flips (W a) (D.site a).card j i ≤ 2*e := by
    rcases patch_bisectors D φ hon hH i j with H|H
    · have H' a (ha : a∈D.strips) t (ht : t < (D.site a).card) : W a t i = W a t j :=
        H _ ⟨a,ha,_,D.inside a ha (D.time_mem ht),rfl⟩
      refine le_trans (show ∑ a ∈ D.strips, Kinetic.flips _ _ j i = 0 from ?_).le (Nat.zero_le _)
      apply sum_eq_zero; intro a ha; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
      intro t ht he
      have h₁ := mem_range.mp ht
      exact he (by simp [Kinetic.before,H' a ha t (by omega),H' a ha (t+1) (by omega)])
    · exact D.sum_flips_le profile i j e (fun a ha k _ => (continuous_profile k).comp_continuousOn (hc a ha)) H
  have Hmass : ∑ a ∈ D.strips, (D.site a).card ≤ P.card := by
    apply (D.mass_le (P.image project) ?_).trans card_image_le
    intro a ha t ht; obtain ⟨p,hp,_,hy⟩ := hs a ha t ht; exact mem_image.mpr ⟨p,hp,hy⟩
  by_cases hl : 256^3*12^6 ≤ P.card
  · have Hs : S.card^3 ≤ 64*P.card^2 := by
      have HH : S.card ≤ 2*(distinctDistances P+1) := card_signedPalette P
      by_cases h0 : distinctDistances P = 0
      · rw [h0] at HH; norm_num at HH hl
        calc S.card^3 ≤ 2^3 := Nat.pow_le_pow_left HH _
             _ ≤ _ := by nlinarith
      · calc
          _ ≤ (4*distinctDistances P)^3 := Nat.pow_le_pow_left (by omega) _
          _ = 64*(distinctDistances P)^3 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hs₀
    obtain ⟨h,hh,HK,Hs',h3,h3'⟩ := patch_scale hl Hs
    apply (Kinetic.palette_arc_count D.strips (fun a => (D.site a).card) P S W hh HK Hs' h3 Hv
      (fun a ha => patch_queries D P hu a S (hn a ha)) He).trans
    grw [h3']; ring_nf; omega
  · norm_num at hl ⊢; omega

end Patch
end Erdos1083.CurvePalette
