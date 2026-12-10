import Submission.EuclideanThreeControlLaw
import Submission.PhysicalClipInputs
import Submission.PhysicalCloudInputs

/-! # Genuine split-chart tests for the high-motion Euclidean three-dimensional step -/
noncomputable section
namespace Erdos1083.EuclideanThreeRowTests
open EuclideanThreeMeasurements HouseholderRows HouseholderScale CloudCharge
open scoped Finset BigOperators Matrix

variable {k K : Type} [Field k] [Field K] [Algebra k K]
abbrev act := ExceptionalEuclidean.act (ι:=Fin 3)
abbrev src (ρ : ℝ →+* k) (p : Point) : Fin 3 → k := ρ ∘ p.1.ofLp
abbrev dst (ρ : ℝ →+* k) (p : Point) : Fin 3 → k := ρ ∘ p.2.ofLp
abbrev High (Q : Finset X) (n : ℕ) (ξ : ℝ) := ExceptionalCover.highAt Q act ((n:ℝ)^(2/3+ξ))

theorem eqDist_of_dist (ρ : ℝ →+* k) (p t : Point) (h : dist p.1 t.1 = dist p.2 t.2) :
    EqDist (src ρ p) (dst ρ p) (src ρ t) (dst ρ t) := by
  change CongruenceClipping.sqDiff (ρ∘p.1.ofLp) (ρ∘t.1.ofLp) = CongruenceClipping.sqDiff (ρ∘p.2.ofLp) (ρ∘t.2.ofLp)
  rw [CongruenceClipping.sqDiff_co,CongruenceClipping.sqDiff_co,h]

/-- On *all* paired labels of the clipped cloud and every actual unhit row:
point tests reflect only the target, and the ray tests retain the true
source multiplicity with no loss from the second endpoint. -/
theorem tests (ρ : ℝ →+* k) {Q : Finset X} {S : Finset Point} {n J : ℕ} {ξ θ : ℝ}
    (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hθ : θ ≤ ξ) (hle : Q.card ≤ n) (hpal : distinctDistances Q ≤ degree 2 n ξ)
    (hJ : J ≤ degree 2 n ξ) (hS : S ⊆ Q.offDiag) (h : Data S J) :
    Tests K (Q ×ˢ Q) (accepted Q S act (High Q n θ)) (src ρ) (dst ρ) (degree 2 n ξ) 8 100000000 := by
  classical
  let D := degree 2 n ξ
  let L := 2*D+1
  let C := CongruenceClipping.euclidean Q
  have hsD : Q.card ≤ 1*D^2 := by simpa only [one_mul] using hle.trans (size_le_degree (m:=2) (by decide) hn hξ).2
  have htD : ⌈(n:ℝ)^(2/3+ξ)⌉₊ ≤ L := by
    have he : (2 / 3 : ℝ) = alpha 2 := by norm_num [alpha]
    rw [he]
    change D ≤ 2*D+1
    omega
  constructor
  · exact ⟨4*distinctDistances Q, by omega, PhysicalCloudInputs.euclidean_root_reg Q ρ le_rfl⟩
  · apply PhysicalClipInputs.root ρ C (Finset.Subset.refl Q) (Finset.Subset.refl Q) id
      (Set.injOn_id _) (fun _ hz => hz)
    simpa only [min_self] using hsD
  · intro p _hp
    let Z := accepted Q S act (High Q n θ) p
    have src_keep (z) (hz : z ∈ Z) := ((mem_accepted ..).mp hz).2.1
    have dst_keep (z) (hz : z ∈ Z) := ((mem_accepted ..).mp hz).2.2.1
    have congr (z) (hz : z ∈ Z) := ((mem_accepted ..).mp hz).2.2.2
    let B := Z.image Prod.fst
    have hB (x) (hx : x ∈ B) : (p.1,x) ∈ S := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx; exact src_keep _ hz
    have hne (z) (hz : z∈Z) : p.1 ≠ z.1 := (Finset.mem_offDiag.mp (hS (src_keep z hz))).2.2
    obtain ⟨hsrc,hdst⟩ := h.pair p Z src_keep dst_keep
    refine ⟨J+J+2*L,?_,?_⟩
    · dsimp [L,D]; omega
    · exact PhysicalCloudInputs.euclidean_ray_reg p (Z:=Z) congr hne B
        (fun _ hz => Finset.mem_image_of_mem _ hz) (h.fiber _ _ hB) hsrc hdst ρ L
  · intro p hp
    apply PhysicalClipInputs.low_three (m:=100000000) ρ C p hp hn hθ htD (by decide) id (Set.injOn_id _)
      (accepted_unhit Q S act (High Q n θ) p) (raw (src ρ) (dst ρ) p)
    intro t _
    exact ⟨1,one_ne_zero,(one_smul _ _).symm,(one_smul _ _).symm⟩

/-- The actual `RankProfile` payload at the physical preparation's retained
size ratio two. The input `ev` is supplied by `FilteredTail.cover`. -/
theorem controlled (ρ : ℝ →+* k) {n J fee : ℕ} {ξ : ℝ} {Q : Finset X} {S : Finset Point}
    (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hle : Q.card ≤ n) (hden : n ≤ 2*Q.card)
    (hpal : distinctDistances Q ≤ degree 2 n ξ) (hJ : J ≤ degree 2 n ξ) (hS : S ⊆ Q.offDiag)
    (hdense : Q.card^2 ≤ 4*S.card) (h : Data S J)
    (ev : Cover Q act (High Q n ξ) ((n:ℝ)^(10/3+ξ))) {M : Matrix (Fin 3) (Fin 3) K}
    (law : Projector Point k 2 8 fee M) :
    ∃ w : Ranked Q (SphericalCoordinates.AffMotion 3) K 2 (degree 2 n ξ), Control w n ξ (allowance 2 fee 100000000) := by
  apply exists_control (by decide) hn hξ law act (High Q n ξ) (src ρ) (dst ρ)
    (tests ρ hn hξ le_rfl hle hpal hJ hS h) hS hdense hden hle
    (fun p _ t _ he => eqDist_of_dist ρ p t he)
  norm_num [alpha] at *
  exact ev

/-- The model-facing signature: combine a genuine projector with the same
retained-cloud tail in the finite-family form. -/
theorem law (ρ : ℝ →+* k) {M : Matrix (Fin 3) (Fin 3) K} {fee : ℕ}
    (proj : Projector Point k 2 8 fee M) : ControlLaw K fee := by
  intro n J ξ Q S hn hξ hle hden hpal hJ hS hdense h hm
  exact controlled ρ hn hξ hle hden hpal hJ hS hdense h
    (Cover.of_moment Q act _ _ hm) proj

end Erdos1083.EuclideanThreeRowTests
