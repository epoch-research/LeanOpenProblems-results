import Submission.HNSix.SphericalSplit
import Submission.HNSix.Smoothing

/-! Elimination of the continuous term. On tensor-supported rectangles,
polynomial smoothing annihilates the singular coefficient in each horizontal
slice. Planar smoothing annihilates the original coefficient. Positivity and
mass-one bumps then detect the continuous remainder at `(√s,0)`. There is
no interchange of the two volume functionals. -/
noncomputable section
namespace HNSix.Spherical
open Set Polynomial Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

private theorem box₂_mul_bdd {F G : ℝ → ℝ → ℝ} (hF : BoxFn₂ F) (M : ℝ)
    (H : ∀ x y, |G x y| ≤ M) : BoxFn₂ (fun x y => F x y * G x y) := by
  obtain ⟨R,C,hR,hC,hF,sF⟩ := hF
  have hM := (abs_nonneg _).trans (H 0 0)
  refine ⟨R,C*M,hR,by positivity,fun x y => ?_,fun x y h => by simp [sF x y h]⟩
  simpa only [abs_mul] using mul_le_mul (hF x y) (H x y) (abs_nonneg _) hC

private theorem box₂_smul (m : ℝ) {F : ℝ → ℝ → ℝ} (hF : BoxFn₂ F) :
    BoxFn₂ (fun x y => m * F x y) := by
  simpa only [mul_comm _ m] using box₂_mul_bdd (G := fun _ _ => m) hF |m| fun _ _ => le_rfl

/-- Vanishing on a rectangle whose tested squared radii belong to the chart.
It is enough to stay in the chart where both weights are nonzero. -/
theorem rectangle_test [CompleteSpace E] (Λ : LocalVolume) (π : TrRep ℂ E) {S : E}
    (hS : π.Sing S) (hg : Radial (coeff π S)) {a b : ℝ}
    {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (V : TrRep ℝ D) (B e : D) (he : V.Sing e) {c : ℝ → ℝ}
    (bc : ∃ M, ∀ s, |c s| ≤ M)
    (hloc : ∀ s ∈ Icc a b, profile (coeff π S) s = c s + ⟪B,V.U s e⟫)
    (wx wy : ℝ → ℝ) (hx : Continuous wx) (kx : HasCompactSupport wx)
    (hy : Continuous wy) (ky : HasCompactSupport wy)
    (hrec : ∀ x ∈ tsupport wx, ∀ y ∈ tsupport wy, x^2+y^2 ∈ Icc a b) :
    Λ.L₂ (fun x y => wx x * wy y * c (x^2+y^2)) = 0 := by
  let W x y := wx x * wy y
  let R (x y : ℝ) := x^2+y^2
  let E' (s : ℝ) := ⟪B,V.U s e⟫
  have bw := BoxFn.of_compact hx kx
  have bW : BoxFn₂ W := BoxFn₂.tensor bw (BoxFn.of_compact hy ky)
  obtain ⟨M,hM⟩ := bc
  have bC := box₂_mul_bdd (G := fun x y => c (R x y)) bW M (fun x y => hM _)
  have eBound s : |E' s| ≤ ‖B‖*‖e‖ := by
    simpa only [E',LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm B (V.U s e)
  have bE := box₂_mul_bdd (G := fun x y => E' (R x y)) bW _ (fun x y => eBound _)
  have hz (y : ℝ) : Λ.L (fun x => wx x * E' (R x y)) = 0 := by
    let P : ℝ[X] := X^2 + C (y^2)
    have hd : 0 < P.natDegree := by simp [P,natDegree_add_eq_left_of_natDegree_lt]
    simpa only [P,eval_add,eval_pow,eval_X,eval_C,E',R] using Λ.smooth_poly V he B P hd wx hx kx
  have hz' (y : ℝ) : Λ.L (fun x => W x y * E' (R x y)) = 0 := by
    have H := Λ.smul (wy y) (V.box_coeff (fun x => R x y) B e bw)
    change Λ.L (fun x => wy y * (wx x * E' (R x y))) = wy y * Λ.L (fun x => wx x * E' (R x y)) at H
    simpa only [W,mul_assoc,mul_left_comm (wx _),hz,mul_zero] using H
  have hZE : Λ.L₂ (fun x y => W x y * E' (R x y)) = 0 := by simp only [LocalVolume.L₂,hz',Λ.zero]
  have hZG := Λ.smooth_plane π hS S wx hx kx wy hy ky
  have eq (x y : ℝ) : W x y * c (R x y) + W x y * E' (R x y) =
      wx x * wy y * coeff π S ((x:ℂ)+(y:ℂ)*Complex.I) := by
    by_cases h₁ : wx x=0
    · simp [W,h₁]
    by_cases h₂ : wy y=0
    · simp [W,h₂]
    rw [← mul_add,eq_profile_xy hg,hloc _ (hrec x (subset_tsupport wx h₁) y (subset_tsupport wy h₂))]
  have H := Λ.add₂ bC bE
  simp only [eq,hZE,add_zero] at H
  exact H.symm.trans hZG

private theorem bump_nhds (Λ : LocalVolume) {x : ℝ} {U : Set ℝ} (h : U ∈ 𝓝 x) :
    ∃ w : ℝ → ℝ, Continuous w ∧ HasCompactSupport w ∧ tsupport w ⊆ U ∧
      (∀ t, 0 ≤ w t) ∧ Λ.L w = 1 := by
  obtain ⟨a,b,hx,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨w,hw,hK,hS,hn,_,hm⟩ := Λ.exists_interval_bump a b (hx.1.trans hx.2)
  exact ⟨w,hw,hK,hS.trans hI,hn,hm⟩

/-- Independent positive bumps detect the value of a bounded continuous
profile. Only positivity, tensor masses, and finitely many linear operations
are needed; in particular no regularity of the original `g` is used. -/
theorem continuous_zero_of_rectangles (Λ : LocalVolume) {c : ℝ → ℝ}
    (hc : Continuous c) (bc : ∃ M, ∀ s, |c s| ≤ M) {a b : ℝ} (ha : 0 ≤ a)
    (rect : ∀ wx wy : ℝ → ℝ, Continuous wx → HasCompactSupport wx →
      Continuous wy → HasCompactSupport wy →
      (∀ x ∈ tsupport wx, ∀ y ∈ tsupport wy, x^2+y^2 ∈ Icc a b) →
      Λ.L₂ (fun x y => wx x * wy y * c (x^2+y^2)) = 0) :
    ∀ s ∈ Ioo a b, c s = 0 := by
  intro s hs; by_contra hne
  let R (p : ℝ × ℝ) := p.1^2+p.2^2
  let p : ℝ × ℝ := (Real.sqrt s,0)
  have hR : Continuous R := by dsimp [R]; fun_prop
  have hRs : R p = s := by simp [R,p,Real.sq_sqrt (ha.trans hs.1.le)]
  let d := (c s)^2/2
  have hd : 0 < d := half_pos (sq_pos_of_ne_zero hne)
  have hr : R ⁻¹' Ioo a b ∈ 𝓝 p := hR.continuousAt (hRs ▸ Ioo_mem_nhds hs.1 hs.2)
  have hnear : (fun u => c s * c (R u)) ⁻¹' Ioi d ∈ 𝓝 p := by
    apply (continuous_const.mul (hc.comp hR)).continuousAt
    apply Ioi_mem_nhds; change d < c s * c (R p); rw [hRs]; dsimp [d] at hd ⊢; nlinarith
  obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_nhds_prod_iff.mp (inter_mem hr hnear)
  obtain ⟨wx,hx,kx,sx,nx,mx⟩ := bump_nhds Λ hI
  obtain ⟨wy,hy,ky,sy,ny,my⟩ := bump_nhds Λ hJ
  have H (x) (hx' : x ∈ tsupport wx) (y) (hy' : y ∈ tsupport wy) :
      x^2+y^2 ∈ Ioo a b ∧ d < c s * c (x^2+y^2) := hIJ (show (x,y) ∈ I ×ˢ J from ⟨sx hx',sy hy'⟩)
  have hz := rect wx wy hx kx hy ky (fun x hx' y hy' => Ioo_subset_Icc_self (H x hx' y hy').1)
  let W x y := wx x * wy y
  have bx := BoxFn.of_compact hx kx
  have by' := BoxFn.of_compact hy ky
  have bW : BoxFn₂ W := BoxFn₂.tensor bx by'
  obtain ⟨M,hM⟩ := bc
  have bC := box₂_mul_bdd (G := fun x y => c (x^2+y^2)) bW M (fun x y => hM _)
  have Hle := Λ.mono₂ (box₂_smul d bW) (box₂_smul (c s) bC) (fun x y => by
    by_cases h₁ : wx x = 0
    · simp [W,h₁]
    by_cases h₂ : wy y = 0
    · simp [W,h₂]
    have H' := mul_le_mul_of_nonneg_right (H x (subset_tsupport wx h₁) y (subset_tsupport wy h₂)).2.le
      (mul_nonneg (nx x) (ny y))
    change d * W x y ≤ c s * (W x y * c (x^2+y^2)); dsimp [W]; linarith only [H'])
  have hmass : Λ.L₂ W = 1 := by rw [show Λ.L₂ W = Λ.L wx * Λ.L wy from Λ.tensor bx by',mx,my,mul_one]
  rw [Λ.smul₂ _ bW,Λ.smul₂ _ bC,hmass,show Λ.L₂ (fun x y => W x y * c (x^2+y^2)) = 0 from hz] at Hle
  linarith

end HNSix.Spherical
