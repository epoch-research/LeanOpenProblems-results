import Submission.SphericalThreeMeasurements
import Submission.PhysicalCloudInputs
import Submission.PhysicalClipInputs

/-! # The four physical tests on the true three-dimensional spherical high-motion rows

The accepted labels carry two congruent retained physical segments and are not
jointly matched at the pin by any motion above the original real threshold.
The input ordinary row and its normalized tangent fibers are not changed:
restriction on the two projections preserves all the marginal interpolation tests.
-/

noncomputable section
namespace Erdos1083.SphericalThreeTests

open SphericalCoordinates AngularFieldRank HouseholderRows HouseholderScale ExceptionalCover
open CongruenceClipping CloudCharge SphericalThreeMeasurements

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Repeated endpoint labels in a row induce the very same marginal tests. -/
private theorem restrict_marginal {ι ν : Type*} {f : ι → Fin 4 → ℝ} {D : ℕ}
    (h : Marginal f D) (g : ν → ι) : Marginal (fun i => f (g i)) D := by
  intro i
  obtain ⟨p,hp,hv,hz⟩ := h (g i)
  exact ⟨p,hp,hv,fun j => hz (g j)⟩

/-- Actual chord equality supplies the unreflected quadratic relation of the split-image labels. -/
theorem eqd (ρ : ℝ →+* k) {Q : Finset (E 4)} (hu : UnitCloud Q) {R : Frame 3} (hg : Good R Q) :
    ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, dist p.1 t.1 = dist p.2 t.2 →
      EqDist (ρ ∘ (affine R p).1) (ρ ∘ (affine R p).2) (ρ ∘ (affine R t).1) (ρ ∘ (affine R t).2) := by
  intro p hp t ht he
  have h := sub_eq_zero.mp ((chord_iff_null hu hg hp ht).mp he)
  simp only [Prod.fst_sub,Prod.snd_sub,B_apply,Pi.sub_apply] at h
  simpa only [map_sum,map_mul,map_sub,Function.comp_apply,sq,CloudCharge.EqDist] using congrArg ρ h

open Classical in
/-- At the original scale `D=ceil(n^(2/3+ξ))`, the four inputs for Householder row ranking
need only the retained physical row marginals and their source fiber cap. The high cutoff
is exactly the one used in the global three-dimensional motion moment. -/
theorem at_degree (ρ : ℝ →+* k) {Q : Finset (E 4)} (hu : UnitCloud Q) (ha : NoAntipodes Q)
    {R : Frame 3} (hg : Good R Q) {S : Finset (Label (E 4))} (hS : S ⊆ Q.offDiag)
    {Drow : ℕ} (htests : ∀p, Marginal (fun x : row Q S p => (radial p x.val).ofLp) Drow)
    {mult : ℕ} (hfibers : ∀p u, fiber Q S p (radial p) u ≤ mult)
    {n : ℕ} {ξ : ℝ} (hN : 1 ≤ n) (hξ : 0 ≤ ξ) (hcard : Q.card ≤ n)
    (hsQ : distinctDistances Q ≤ degree 2 n ξ) (hrow : Drow ≤ degree 2 n ξ) (hm : 1 ≤ mult) :
    Tests K (Q×ˢQ) (accepted Q S SphericalExceptional.act (highAt Q SphericalExceptional.act ((n:ℝ)^(2/3+ξ))))
      (fun p => ρ ∘ (affine R p).1) (fun p => ρ ∘ (affine R p).2) (degree 2 n ξ) 8 mult := by
  classical
  let D := degree 2 n ξ
  let L := 2*D+1
  let H := highAt Q SphericalExceptional.act ((n:ℝ)^(2/3+ξ))
  let A := accepted Q S SphericalExceptional.act H
  let C := spherical hu hg
  constructor
  · exact ⟨8*distinctDistances Q, Nat.mul_le_mul_left _ hsQ,
      PhysicalCloudInputs.spherical_root_reg (K:=K) hu hg ρ le_rfl⟩
  · apply PhysicalClipInputs.root ρ C (Finset.Subset.refl Q) (Finset.Subset.refl Q) id Function.injective_id.injOn
      (fun _ h => h)
    simpa only [min_self,one_mul] using hcard.trans (size_le_degree (m:=2) (by decide) hN hξ).2
  · intro p hp
    have hsub : A p ⊆ Q×ˢQ := fun q hq => ((mem_candidates ..).mp (accepted_subset _ _ _ _ _ hq)).1
    have hsource (q) (hq : q∈A p) : q.1 ∈ row Q S p.1 :=
      (mem_row ..).mpr ⟨(Finset.mem_product.mp (hsub hq)).1,((mem_accepted ..).mp hq).2.1⟩
    have htarget (q) (hq : q∈A p) : q.2 ∈ row Q S p.2 :=
      (mem_row ..).mpr ⟨(Finset.mem_product.mp (hsub hq)).2,((mem_accepted ..).mp hq).2.2.1⟩
    let srcProj (q : A p) : row Q S p.1 := ⟨q.1.1,hsource q.1 q.2⟩
    let dstProj (q : A p) : row Q S p.2 := ⟨q.1.2,htarget q.1 q.2⟩
    refine ⟨Drow+Drow+2*L,?_,?_⟩
    · change Drow+Drow+2*(2*D+1) ≤ 8*(2*D+1)
      change Drow ≤ D at hrow
      omega
    · exact PhysicalCloudInputs.spherical_ray_reg (K:=K) hu ha hg hp hsub
        (fun q hq => ((mem_accepted ..).mp hq).2.2.2)
        (fun q hq => (Finset.mem_offDiag.mp (hS ((mem_accepted ..).mp hq).2.1)).2.2)
        (row Q S p.1) hsource (fun u => by
          convert hfibers p.1 u using 1
          unfold fiber
          apply congrArg Finset.card
          ext x; simp only [Finset.mem_filter]) (restrict_marginal (htests p.1) srcProj)
        (restrict_marginal (htests p.2) dstProj) ρ L
  · intro p hp
    apply PhysicalClipInputs.low_three ρ C p hp hN (le_refl ξ) ?_ hm id Function.injective_id.injOn
      (fun _ h => accepted_unhit Q S SphericalExceptional.act H p h) _ ?_
    · have he : alpha 2 = 2 / 3 := by norm_num [alpha]
      change ⌈(n:ℝ)^(2/3+ξ)⌉₊ ≤ 2*degree 2 n ξ+1
      rw [degree,he]
      omega
    · exact fun q _ => ⟨1,one_ne_zero,(one_smul _ _).symm,(one_smul _ _).symm⟩

/-- Applying the fixed-row projected rank law to genuine physical measurements yields the
ranked certificate, at the same original population size and inclusive motion cutoff. -/
theorem law (ρ : ℝ →+* k) {fee : ℕ} {M : Matrix (Fin 3) (Fin 3) K}
    (hlaw : Projector (Label (E 4)) k 2 8 fee M) : ControlLaw K fee := by
  intro Q R S Drow n ξ hu ha hg hS dense htests hfibers hn hξ hi lo hp hd hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpal : distinctDistances Q ≤ degree 2 n ξ := by
    rw [degree_two]; apply Nat.cast_le (α:=ℝ) |>.mp
    exact hp.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right hξ)).trans (Nat.le_ceil _))
  rw [← degree_two] at hd
  have h := at_degree (K:=K) ρ hu ha hg hS htests hfibers hn hξ hi hpal hd (by decide)
  exact exists_control (m:=2) (by decide) hn hξ hlaw SphericalExceptional.act _ _ _
    h hS dense lo hi (eqd ρ hu hg) (by
      rw [show 4-alpha 2 = (10/3 : ℝ) by norm_num [alpha]]
      exact Cover.of_moment _ _ _ _ hm)

end Erdos1083.SphericalThreeTests
