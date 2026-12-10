import Submission.E101.Bridge.RunLabGeometry
import Submission.E101.Bridge.RunBanks

/-! # A calibrated named terminal table from the physical rows

This is a name-preserving map on the assigned pairs, not a sumset estimate.
Distinct supporting pencils follow from incidence in the actual lab and
separation of different physical sites. -/
namespace E101.Bridge.Run.Banks
open Process Terminal.Packet Finset
open scoped Classical
noncomputable section
variable {x : Code} {U : Finset Cell} {gap : ℝ}

private theorem rep (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) (i : N x U) : isRep x i := by
  obtain ⟨p,j,rfl⟩ := used i; exact valid.nameLaw.isRep_repOf (live _ p.property)

theorem label_inj (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ U, x.live p = true)
    (w : Word ℝˣ) (s : Flag → ℝˣ) (r : Terminal.Pivot.Role) : Function.Injective (label (x := x) (U := U) w s r) := by
  intro i j e
  have eqn : (1:ℝ) • Lab.vec (factor w s r i) (x.vel i) (x.off i) = Lab.vec (factor w s r j) (x.vel j) (x.off j) := (one_smul ℝ _).trans e
  have hi := rep valid live i; have hj := rep valid live j
  exact Subtype.ext (valid.nameLaw.eq_of_isRep_same hi hj ((valid.same_iff_vel_off hg hi.1 hj.1).mpr (Lab.data_of_scaled eqn)))

private theorem speed_ne (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ U, x.live p = true)
    (p : U) {i j : Role} (h : i < j) : x.vel (slot x p i) ≠ x.vel (slot x p j) := by
  have hn := valid.cross_vel (i := (p,i)) (j := (p,j)) (live _ p.property) (live _ p.property) h
  have row (r : Role) : x.vel (p,r) = x.vel (slot x p r) := (valid.same_data (valid.nameLaw.same_repOf (i := (p,r)) (live _ p.property))).2.2.1
  linarith only [hg,hn,row i,row j]

private theorem at_site (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) (p : U) (j : Role) :
    x.vel (slot x p j)*(x.pos p).1+x.off (slot x p j) = (x.pos p).2 := by
  obtain ⟨v,h⟩ := (valid.same_data (valid.nameLaw.same_repOf (i := (p,j)) (live _ p.property))).2.2
  change x.vel (repOf x (p,j))*_+x.off (repOf x (p,j)) = _
  rw [← v,← h]; unfold Code.off; ring

/-- Distinct physical outputs force the terminal mixing parameter to be
nontrivial. It is the same rational expression in the common word on all
crop sizes. -/
theorem ratio_ne_one (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ U, x.live p = true)
    (p : U) (w : Word ℝˣ) (s : Flag → ℝˣ) (laws : ∀ j, physical x s p (Weld.Arithmetic.outRole j) =
      (w j 0:ℝ) • physical x s p 0 + (w j 1:ℝ) • physical x s p 1) : (ratio w : ℝ) ≠ 1 := by
  intro bad; obtain ⟨c,d⟩ := normalized w s p laws; rw [bad,one_smul] at d
  have e : (1:ℝ) • label w s .C (slot x p 2) = label w s .D (slot x p 3) := (one_smul ℝ _).trans (c.trans d.symm)
  exact speed_ne valid hg live p (by decide : (2:Role)<3) (Lab.data_of_scaled e).1

private theorem different_pencils (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ U, x.live p = true)
    (w : Word ℝˣ) (s : Flag → ℝˣ) {p q : U}
    (same : Terminal.Sampler.pencil (label w s .A (slot x p 0),label w s .B (slot x p 1)) =
      Terminal.Sampler.pencil (label w s .A (slot x q 0),label w s .B (slot x q 1))) : p = q := by
  let A (p : U) := label w s .A (slot x p 0); let B (p : U) := label w s .B (slot x p 1)
  have ker : plane (A q) (B q) ≤ (Lab.test (x.pos q)).ker := Lab.plane_le (Lab.mem_ker.mpr (at_site valid live q 0)) (Lab.mem_ker.mpr (at_site valid live q 1))
  change plane (A p) (B p) = plane (A q) (B q) at same
  rw [← same] at ker
  have ha := @Lab.mem_ker _ (factor w s .A (slot x p 0)) _ _ |>.mp (ker (Submodule.subset_span ⟨0,rfl⟩ : A p ∈ plane (A p) (B p)))
  have hb := @Lab.mem_ker _ (factor w s .B (slot x p 1)) _ _ |>.mp (ker (Submodule.subset_span ⟨1,rfl⟩ : B p ∈ plane (A p) (B p)))
  have pa := at_site valid live p 0; have pb := at_site valid live p 1
  have e : (x.vel (slot x p 0)-x.vel (slot x p 1))*((x.pos p).1-(x.pos q).1)=0 := by linear_combination pa-pb-ha+hb
  have fst := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (speed_ne valid hg live p (by decide : (0:Role)<1))))
  have pos : x.pos p = x.pos q := Prod.ext fst (by rwa [← pa,fst])
  apply Subtype.ext; by_contra ne; have sep := valid.separated (live _ p.property) (live _ q.property) ne
  rw [pos,dist_self] at sep; norm_num at sep

/-- `source` of the named table is (bank rescaling) × (actual wire scaling)
× (1,velocity,intercept); the assigned triples can be looked up by their
original row for use on a simultaneous finite redraw. -/
theorem named (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ U, x.live p = true) (lift : PatchLiftable x)
    (p₀ : U) (w : Word ℝˣ) (s : Flag → ℝˣ) (laws : ∀ p : U, ∀ j, physical x s p (Weld.Arithmetic.outRole j) =
      (w j 0:ℝ) • physical x s p 0 + (w j 1:ℝ) • physical x s p 1)
    {k n : ℕ} (size : (names x U).card ≤ n) (mass : n*n ≤ k*U.card) :
    ∃ T : Named (fun _ => N x U) (ratio w : ℝ) k n, (∀ r, source T r = label w s r) ∧
      ∀ ab ∈ T.pairs, ∃ p : U, ab = pair x p ∧ T.sumKey ab = slot x p 2 ∧ T.mixKey ab = slot x p 3 := by
  have inj := pair_inj valid live lift
  let pairs := univ.image (pair x (U := U))
  have many : pairs.card = U.card := (card_image_of_injective _ inj).trans (by simp)
  have fit : Fintype.card (N x U) ≤ n := by simpa [N] using size
  let table : Named (fun _ => N x U) (ratio w : ℝ) k n := {
    a := label w s .A, b := label w s .B, c := label w s .C, d := label w s .D
    sumKey := fun ab => slot x (atPair p₀ ab) 2
    mixKey := fun ab => slot x (atPair p₀ ab) 3
    pairs := pairs, size := ⟨fit,fit,fit,fit⟩, mass := many ▸ mass
    laws := by rintro ab hab; obtain ⟨p,_,rfl⟩ := mem_image.mp hab; rw [at_pair p₀ p inj]; exact normalized w s p (laws p)
    two := by rintro ab hab; obtain ⟨p,_,rfl⟩ := mem_image.mp hab; exact Lab.independent (speed_ne valid hg live p (by decide : (0:Role)<1))
    distinct := by
      rintro ab hab cd hcd eqn; obtain ⟨p,_,rfl⟩ := mem_image.mp hab; obtain ⟨q,_,rfl⟩ := mem_image.mp hcd
      exact congrArg _ (different_pencils valid hg live w s eqn) }
  refine ⟨table,(fun r => by cases r <;> rfl),?_⟩
  rintro ab hab; obtain ⟨p,_,rfl⟩ := mem_image.mp hab
  exact ⟨p,rfl,congrArg (fun q => slot x q 2) (at_pair p₀ p inj),congrArg (fun q => slot x q 3) (at_pair p₀ p inj)⟩

end
end E101.Bridge.Run.Banks
