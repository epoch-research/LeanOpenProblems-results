import Submission.PairFrame
import Submission.SupportPower

/-! # A uniform cap on supported proper unit-circle frames -/

noncomputable section
open Filter EuclideanGeometry
open scoped EuclideanGeometry
namespace Erdos104.PairFrame
universe u v

/-- In suitable isometric coordinates the supported endpoints satisfy `Support.holds`.
For a line we put its equation in the imaginary coordinate, hence can use the identity pose. -/
private lemma chart {I M : Type*} {p : I → ℂ} {a b : M → I} (hs : Supported p a b) :
    ∃ f : ℂ → ℝ², Isometry f ∧ ∃ U : Support, ∀ e,
      U.holds (f (p (a e))) ∧ U.holds (f (p (b e))) := by
  let F := Complex.orthonormalBasisOneI.repr
  rcases hs with ⟨q, r, _, h⟩ | ⟨x, y, z, hxy, h⟩
  · refine ⟨F, F.isometry, .circle ⟨F q, r⟩, fun e => ?_⟩
    exact ⟨mem_sphere.mpr ((F.dist_map _ _).trans (h e).1),
      mem_sphere.mpr ((F.dist_map _ _).trans (h e).2)⟩
  · let k : ℂ := ⟨y, x⟩
    have hk : k ≠ 0 := fun he => hxy.elim (fun hx => hx (congrArg Complex.im he))
      (fun hy => hy (congrArg Complex.re he))
    let T (w : ℂ) := (k*w + (⟨0,z⟩ : ℂ)) / (‖k‖ : ℂ)
    have ht : Isometry T := Isometry.of_dist_eq fun w w' => by
      rw [dist_eq_norm, dist_eq_norm]
      simp only [T, ← sub_div, add_sub_add_right_eq_sub, ← mul_sub, norm_div, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k)]
      field_simp [norm_ne_zero_iff.mpr hk]
    refine ⟨fun w => F (T w), F.isometry.comp ht, .line (IsometryEquiv.refl _), fun e => ?_⟩
    have line (w : ℂ) (hw : x*w.re + y*w.im + z = 0) :
        (Support.line (IsometryEquiv.refl _)).holds (F (T w)) := by
      change (T w).im = 0
      simp only [T, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im]
      change (y*w.im + x*w.re + z) / ‖k‖ = 0
      rw [add_comm (y*w.im), hw, zero_div]
    exact ⟨line _ (h e).1, line _ (h e).2⟩

/-- The supported frame inherits the ordinary double-hit power bound. The third sites
need not be supported, and need not be distinct across different marks. -/
theorem power {I : Type u} {M : Type v} [Fintype I] [Fintype M]
    (p : I → ℂ) (a b : M → I) (R : Realizes p a b) (hn : 1 ≤ Fintype.card I)
    (hs : Supported p a b) : (Fintype.card M : ℝ) ≤
      604000003 * (Fintype.card I : ℝ) ^ (2 - (1 : ℝ) / 522) := by
  classical
  obtain ⟨f, hf, U, hU⟩ := chart hs
  let P : Finset ℝ² := Finset.univ.image (fun i => f (p i))
  let c : M → Sphere ℝ² := fun e => ⟨f (R.center e), 1⟩
  have hinj : Function.Injective c := fun _ _ he =>
    R.center_inj (hf.injective (congrArg Sphere.center he))
  have hi := hf.injective.comp R.point_inj
  have hmem (i : I) : f (p i) ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hit (e : M) (i : I) (h : dist (p i) (R.center e) = 1) : f (p i) ∈ c e :=
    mem_sphere.mpr ((hf.dist_eq _ _).trans h)
  have hc (e : M) : c e ∈ Support.doubleHits P U := by
    have ha := hit e _ (R.hitA e)
    have hb := hit e _ (R.hitB e)
    have hd := hit e _ (R.hitC e)
    refine ⟨rfl, (Set.two_lt_ncard_iff (P.finite_toSet.subset fun w hw => hw.1)).2 ?_,
      (Set.one_lt_ncard_iff (P.finite_toSet.subset fun w hw => hw.1)).2 ?_⟩
    · exact ⟨_, _, _, ⟨hmem _, ha⟩, ⟨hmem _, hb⟩, ⟨hmem _, hd⟩,
        hi.ne (R.ab e), hi.ne (R.ac e), hi.ne (R.bc e)⟩
    · exact ⟨_, _, ⟨hmem _, ha, (hU e).1⟩, ⟨hmem _, hb, (hU e).2⟩, hi.ne (R.ab e)⟩
  have hcard : Fintype.card M ≤ (Support.doubleHits P U).ncard := by
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard_of_injOn (s := Set.univ) c (fun e _ => hc e) hinj.injOn (Support.finite P U)
  apply (show (Fintype.card M : ℝ) ≤ (Support.doubleHits P U).ncard by exact_mod_cast hcard).trans
  exact Support.doubleHits_power P U hn (Finset.card_image_le.trans (by simp))

/-- Every fixed multiple of the supported-frame size is eventually strictly less than the
square of the number of sites, uniformly in both finite label types and the realization. -/
theorem law (m : ℕ) : ∃ N, Law.{u,v} m N := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ)/522)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_atTop ((m : ℝ)*604000003)))
  refine ⟨max 1 N, ?_⟩
  intro I M _ _ p a b R hn hs
  let n := Fintype.card I
  have hn₁ : 1 ≤ n := (le_max_left _ _).trans hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hgt := hN n ((le_max_right _ _).trans hn)
  exact_mod_cast calc
    (m : ℝ) * Fintype.card M ≤ (m : ℝ) * (604000003 * (n : ℝ)^(2 - (1 : ℝ)/522)) :=
      mul_le_mul_of_nonneg_left (power p a b R hn₁ hs) (Nat.cast_nonneg _)
    _ = ((m : ℝ)*604000003) * (n : ℝ)^(2 - (1 : ℝ)/522) := by ring
    _ < (n : ℝ)^((1 : ℝ)/522) * (n : ℝ)^(2 - (1 : ℝ)/522) :=
      mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hn₀ _)
    _ = (n : ℝ)^2 := by rw [← Real.rpow_add hn₀]; norm_num

end Erdos104.PairFrame
