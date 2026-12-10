import Submission.PhysicalCurveCap
import Submission.CommonDegree
import Submission.PhysicalCharts

/-! # Degree-linear occupancy on each of the actual retained physical clouds

The distance palette is tested on the retained Euclidean or spherical points. In
particular it need not be a small palette after applying the gnomonic chart. The line
clipping threshold and the resulting degree credit can use the original ambient size.
-/
namespace Erdos1083.RetainedCurveCap

open PhysicalRank CurvePalette Finset MvPolynomial Module

abbrev budget (n : ℕ) : ℝ := (2*10^15 : ℝ)*((n.sqrt : ℝ)+1)

private theorem slice_one (I : Ideal (MvPolynomial (Fin 3) ℂ)) [I.IsPrime]
    (hd : Affine.dim ℂ I = 1) (D : ℕ) :
    finrank ℂ (RealContraction.slice I D) ≤ Affine.degree I*(D+1) := by
  change BezoutCut.hilb I D ≤ _
  simpa only [hd, Nat.choose_one_right] using (Affine.hasDegree_of_prime I).upper D

private lemma credit {m q n e : ℕ} (he : 0 < e) (hq : q ≤ n)
    (h : m ≤ n.sqrt ∨ m ≤ 10^15*(2*e)*(q.sqrt+1)) :
    (m : ℝ) ≤ budget n * (e : ℝ) := by
  have h' : m ≤ (2*10^15)*(n.sqrt+1)*e := by
    rcases h with h|h
    · calc m ≤ n.sqrt+1 := h.trans (Nat.le_succ _)
           _ = 1*(n.sqrt+1)*1 := by simp
           _ ≤ _ := by gcongr <;> omega
    · calc m ≤ _ := h
           _ ≤ 10^15*(2*e)*(n.sqrt+1) := by gcongr
           _ = _ := by ring
  unfold budget
  exact_mod_cast h'

open Classical in
private lemma card_collinear {Q Y : Finset (E 3)} (hY : Y ⊆ Q) (m : ℕ)
    (h : ∀ a u : E 3, ‖u‖=1 → (Q.filter (fun x ↦ ∃ t : ℝ, x = a + t • u)).card ≤ m)
    (hc : Collinear ℝ (Y : Set (E 3))) : Y.card ≤ m := by
  obtain ⟨a,v,H⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  have hu : ∃ u : E 3, ‖u‖=1 ∧ ∀ t : ℝ, ∃ s : ℝ, t • v = s • u := by
    by_cases hv : v=0
    · obtain ⟨w,hw⟩ := exists_ne (0 : E 3)
      exact ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw, fun t ↦ ⟨0, by simp [hv]⟩⟩
    · refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv, fun t ↦ ⟨t*‖v‖, ?_⟩⟩
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]
  obtain ⟨u,hu,hs⟩ := hu
  refine (card_le_card ?_).trans (h a u hu)
  intro x hx
  obtain ⟨t,ht⟩ := H x hx
  obtain ⟨s,hs⟩ := hs t
  exact mem_filter.mpr ⟨hY hx, s, by rw [ht,vadd_eq_add,hs,add_comm]⟩

open Classical in
/-- The full complex-prime curve cap, for a given already clipped Euclidean cloud. -/
theorem euclidean (Q : Finset (E 3)) {n : ℕ} (hsQ : distinctDistances Q^3 ≤ Q.card^2)
    (hn : Q.card ≤ n) (hline : ∀ a u : E 3, ‖u‖=1 →
      (Q.filter (fun x ↦ ∃ t : ℝ, x=a+t•u)).card ≤ n.sqrt) :
    RealCurveCap ℂ (fun p : E 3 ↦ p.ofLp) Q (budget n) := by
  intro I hI hd
  let Y := sites (fun p : E 3 ↦ algebraMap ℝ ℂ ∘ p.ofLp) Q I
  have hY : Y ⊆ Q := fun _ hp ↦ (mem_sites.mp hp).1
  refine credit (degree_pos (Affine.hasDegree_of_prime I).upper) hn ?_
  exact (PhysicalCurveCap.euclidean_complex Q Y hY hsQ I hd (slice_one I hd)
    (fun _ hp ↦ (mem_sites.mp hp).2)).imp (card_collinear hY _ hline) id

private lemma distCount_image_le {X Y : Type*} [MetricSpace X] [MetricSpace Y] [DecidableEq Y]
    (Q : Finset X) (f : X → Y) (h : Isometry f) :
    distinctDistances (Q.image f) ≤ distinctDistances Q := by
  apply card_le_card
  intro r hr
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp hr
  have hs : p ∈ Q.image f ∧ q ∈ Q.image f ∧ p ≠ q := mem_offDiag.mp hpq
  obtain ⟨x,hx,ex⟩ := mem_image.mp hs.1
  obtain ⟨y,hy,ey⟩ := mem_image.mp hs.2.1
  subst p q
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun he ↦ hs.2.2 (congrArg f he)⟩,(h.dist_eq x y).symm⟩

private lemma chart_coords (R : E 4 ≃ₗᵢ[ℝ] E 4) (p : E 4) :
    (Patch.project (R p) : E 3).ofLp = gnomonic R p := by
  funext i
  exact div_eq_inv_mul ..

open Classical in
/-- The full complex-prime curve cap on the very same spherical cloud and chart
used for selecting motions and their pins. The prime is tested on indexed physical
points, not on a new choice of a subset. -/
theorem spherical (Q : Finset (E 4)) (R : E 4 ≃ₗᵢ[ℝ] E 4) {n : ℕ}
    (hunit : ∀ p∈Q, ‖p‖=1) (hR : ∀ p∈Q, (R p) 0 ≠ 0)
    (hinj : Set.InjOn (gnomonic R) (Q : Set (E 4))) (hsQ : distinctDistances Q^3 ≤ Q.card^2)
    (hn : Q.card ≤ n) (hline : ∀ a b : Fin 3 → ℝ,
      (Q.filter (fun x ↦ ∃ t : ℝ, gnomonic R x=b+t•a)).card ≤ n.sqrt) :
    RealCurveCap ℂ (gnomonic R) Q (budget n) := by
  intro I hI hd
  let z (p : E 4) := Patch.project (R p)
  let A := sites (fun p ↦ algebraMap ℝ ℂ ∘ gnomonic R p) Q I
  let Y := A.image z
  let T := Q.image R
  have hT : T.card = Q.card := card_image_of_injective _ R.injective
  have hA : A ⊆ Q := fun _ hp ↦ (mem_sites.mp hp).1
  have hz (x : E 4) : (z x).ofLp = gnomonic R x := chart_coords R x
  have hY : Y.card = A.card := card_image_of_injOn (fun x hx y hy he ↦
    hinj (hA hx) (hA hy) (by rw [←hz,←hz,he]))
  have hs : distinctDistances T ^ 3 ≤ T.card ^ 2 := by
    rw [hT]; exact (Nat.pow_le_pow_left (distCount_image_le Q R R.isometry) 3).trans hsQ
  have hTon : ∀ p∈T, ‖p‖=1 := by
    intro p hp; obtain ⟨v,hv,rfl⟩ := mem_image.mp hp; rw [R.norm_map]; exact hunit v hv
  have hpq : ∀ y∈Y, ∃ p∈T, p 0 ≠ 0 ∧ Patch.project p = y := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨R x, mem_image_of_mem _ (hA hx), hR _ (hA hx), rfl⟩
  have hYI : ∀ y∈Y, I ≤ RingHom.ker (aeval ((algebraMap ℝ ℂ) ∘ y.ofLp)) := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [hz]; exact (mem_sites.mp hx).2
  refine credit (degree_pos (Affine.hasDegree_of_prime I).upper) hn ?_
  rcases PhysicalCurveCap.gnomonic_complex T hTon Y hpq hs I hd (slice_one I hd) hYI with H|H
  · obtain ⟨b,a,H⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp H
    left; change A.card ≤ _
    refine (card_le_card ?_).trans (hline a.ofLp b.ofLp)
    intro x hx
    obtain ⟨t,ht⟩ := H (z x) (mem_image_of_mem _ hx)
    exact mem_filter.mpr ⟨hA hx,t,by rw [←hz,ht,vadd_eq_add,add_comm]; rfl⟩
  · right; rwa [hY,hT] at H

end Erdos1083.RetainedCurveCap
