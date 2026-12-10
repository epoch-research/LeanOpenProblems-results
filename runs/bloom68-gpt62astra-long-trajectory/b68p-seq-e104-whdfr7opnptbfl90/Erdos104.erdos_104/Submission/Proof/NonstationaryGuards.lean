import Submission.Proof.NonstationaryCoordinates
import Submission.Proof.GermReadout

/-! # Finite positivity guards, not an order embedding

A strictly positive germ has a nonzero real square root in the ambient germs.
Adjoin just the finitely many required roots before specializing, then restrict.
In particular an ordinary normalized placement can be requested at any real
radius: guard a smaller *rational* bound on each squared site norm.
-/
namespace Audit104.Nonstationary
noncomputable section
open Filter IntermediateField
open scoped Topology EuclideanGeometry

theorem exists_guarded_embedding {s : Set RealGerm} (hs : s.Finite) {ι : Type*} [Finite ι]
    (g : ι → adjoin ℚ s) (hg : ∀ i, 0 < (g i : RealGerm)) :
    ∃ f : adjoin ℚ s →ₐ[ℚ] ℝ, ∀ i, 0 < f (g i) := by
  choose r hr using fun i ↦ GermReadout.exists_sq_eq_of_nonneg (g i) (hg i).le
  let F := adjoin ℚ (s ∪ Set.range r)
  let inc : adjoin ℚ s →ₐ[ℚ] F := inclusion (adjoin.mono ℚ _ _ Set.subset_union_left)
  let w (i : ι) : F := ⟨r i, subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)⟩
  have he (i) : (w i)^2 = inc (g i) := Subtype.ext (hr i)
  obtain ⟨f⟩ := exists_real_hom_adjoin (hs.union (Set.finite_range r))
  refine ⟨f.comp inc,fun i ↦ ?_⟩
  change 0 < f (inc (g i))
  rw [← he, map_pow]
  apply sq_pos_of_ne_zero
  apply (map_ne_zero f).mpr
  intro hz
  have h := hr i
  rw [show r i = 0 from congrArg Subtype.val hz, zero_pow two_ne_zero] at h
  exact (hg i).ne h

private def normPolynomial {ι : Type*} (i : ι) : MvPolynomial (ι × Fin 2) ℚ :=
  MvPolynomial.X (i,0)^2 + MvPolynomial.X (i,1)^2

private theorem norm_sq_coord (p : ℝ²) : ‖p‖^2 = p 0^2 + p 1^2 := by
  simpa only [dist_zero_right, PiLp.zero_apply, sub_zero] using cartesian_dist_sq p 0

/-- One embedding keeping finitely many marked labels within a *given* radius,
when those labels approach the origin. No requirement on the other labels. -/
theorem exists_located_embedding {ι κ : Type*} [Finite ι] [Finite κ] (a : ℕ → ι → ℝ²)
    (v : κ → ι) (hv : ∀ k, Tendsto (fun n ↦ ‖a n (v k)‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : coordinateField a →ₐ[ℚ] ℝ, ∀ k, ‖placed f (v k)‖ < ε := by
  obtain ⟨r,hr,hrε⟩ := exists_rat_btwn (sq_pos_of_pos hε)
  let Q (k : κ) := MvPolynomial.C r - normPolynomial (v k)
  let g (k : κ) := MvPolynomial.aeval (coordinate a) (Q k)
  have ev (k : κ) : (g k : RealGerm) = seqHom (fun n ↦ (r : ℝ) - ‖a n (v k)‖^2) := by
    let t (w : ι × Fin 2) n := a n w.1 w.2
    have he : (fun n ↦ (r : ℝ) - ‖a n (v k)‖^2) = MvPolynomial.aeval t (Q k) := by
      funext n
      simp [Q, normPolynomial, norm_sq_coord, t]
    rw [he, ← RingHom.toRatAlgHom_apply, MvPolynomial.comp_aeval_apply]
    exact MvPolynomial.comp_aeval_apply (coordinate a) (coordinateField a).val (Q k)
  have hg (k : κ) : 0 < (g k : RealGerm) := by
    rw [ev]; apply Germ.coe_lt.mpr
    have ht : Tendsto (fun n ↦ ‖a n (v k)‖^2) (hyperfilter ℕ).toFilter (𝓝 0) :=
      (by simpa using (hv k).pow 2 : Tendsto _ atTop _).mono_left Nat.hyperfilter_le_atTop
    exact (ht.eventually_lt_const hr).mono fun n hn ↦ sub_pos.mpr hn
  obtain ⟨f,hf⟩ := exists_guarded_embedding (Set.finite_range (coordinateGerm a)) g hg
  refine ⟨f,fun k ↦ ?_⟩
  have he : f (g k) = (r : ℝ) - ‖placed f (v k)‖^2 := by
    change f (MvPolynomial.aeval (coordinate a) (Q k)) = _
    exact (MvPolynomial.comp_aeval_apply (coordinate a) f (Q k)).trans (by
      simp [Q, normPolynomial, norm_sq_coord, placed]; rfl)
  have h := hf k
  rw [he, sub_pos] at h
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (h.trans hrε)

end
end Audit104.Nonstationary
