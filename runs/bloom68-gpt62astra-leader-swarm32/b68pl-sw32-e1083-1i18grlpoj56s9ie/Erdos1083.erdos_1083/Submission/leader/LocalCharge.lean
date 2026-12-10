import Submission.FamilyCharge
import Submission.KummerCylinder

/-! # The weighted projected-rank argument on the marked subfamily only

Terminal regularity and motion caps need only hold on the marks actually being
charged; an unmarked object in the larger index set may satisfy neither bound.
The stationary ideal depends on the sample type, so we transfer the algebraic
certificates and occupancy to the restricted sample at the same time.
-/

namespace Erdos1083.WeightedDescent
variable {A τ υ : Type*} [CommRing A]

/-- Relabel a family of prime samples. -/
def Samples.pull (s : Samples A τ) (ι : υ → τ) : Samples A υ where
  ideal := s.ideal ∘ ι
  prime := fun z => s.prime (ι z)
  horizontal := s.horizontal
  fixed := fun z => s.fixed (ι z)

variable {K σ : Type*} [Field K] [Algebra K A] [IsNoetherianRing A] (κ : A →ₐ[K] MvPolynomial σ K)

/-- Every algebraic certificate for a family applies without new degree loss to
any subfamily, including one restricted by the particular apex or polynomial wall. -/
theorem Certificates.pull {γ : Geometry κ} {s : Samples A τ} {G D : ℕ}
    (h : Certificates κ γ s G D) (ι : υ → τ) : Certificates κ γ (s.pull ι) G D := by
  refine ⟨fun {_ _} hP {_} hD hI hz => ?_,fun {_ _} hP {_} hD hI hnh hz => ?_⟩
  · exact h.redirects hP hD hI ⟨ι hz.choose,hz.choose_spec⟩
  · obtain ⟨f,hf,hfr,hfx⟩ := h.transverse hP hD hI hnh ⟨ι hz.choose,hz.choose_spec⟩
    exact ⟨f,hf,hfr,fun z hz => hfx (ι z) hz⟩

end Erdos1083.WeightedDescent

namespace Erdos1083.ProjectedCharge
open MvPolynomial Finset Hilbert BaseSupport WeightedDescent
variable {K A σ υ τ B : Type*} [Field K] [CommRing A] [Algebra K A] [IsNoetherianRing A]
variable (κ : A →ₐ[K] MvPolynomial σ K) (γ : Geometry κ) {j : MvPolynomial υ K →ₐ[K] A}
variable (cy : Cylinder κ γ j) (s : Samples A τ)

/-- Horizontal-terminal caps restricted to bags `U` inside the current subfamily. -/
def ChargedOn (E : Finset τ) (D M b : ℕ) : Prop :=
  ∀ P : Ideal A, P.IsPrime → (∃ f : MvPolynomial υ K, f ≠ 0 ∧ j f ∈ P) → s.horizontal P →
    ∀ U ⊆ E, (∀ z ∈ U, P ≤ s.ideal z) → (D^cy.hidden * M) * U.card ≤ b * D ^ γ.dim P * γ.deg P

lemma Charged.on {E : Finset τ} {D M b : ℕ} (h : Charged κ γ cy s D M b) : ChargedOn κ γ cy s E D M b :=
  fun P hp hw hh U _ => h P hp hw hh U

lemma ChargedOn.mono {E F : Finset τ} {D M b : ℕ} (h : ChargedOn κ γ cy s E D M b) (hw : F ⊆ E) :
    ChargedOn κ γ cy s F D M b := fun P hp hw' hh U hU => h P hp hw' hh U (hU.trans hw)

lemma ChargedOn.restrict {E : Finset τ} {D M b : ℕ} (h : ChargedOn κ γ cy s E D M b) :
    Charged κ γ cy (s.pull (Subtype.val : E → τ)) D M b := by
  classical
  intro P hp he hh U hu
  let W := U.map (Function.Embedding.subtype _)
  have hw : W ⊆ E := by intro z hz; obtain ⟨w,hwU,rfl⟩ := Finset.mem_map.1 hz; exact w.property
  have hz : ∀ z ∈ W, P ≤ s.ideal z := by
    intro z hz
    obtain ⟨w,hwU,rfl⟩ := Finset.mem_map.1 hz
    exact hu _ hwU
  simpa only [W, Finset.card_map] using h P hp he hh W hw hz

variable [Fintype υ] [Infinite K] [CommRing B] [Algebra K B]

/-- Rank on a selected cloud, assuming only horizontal occupancy inside this cloud. -/
theorem rank_on (E : Finset τ) {G D M b C b₀ : ℕ} (hg : 1 ≤ G) (hd : 0 < D)
    (cc : Certificates κ γ s G D) (ht : ChargedOn κ γ cy s E D M b) (φ : MvPolynomial υ K →ₐ[K] B)
    (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D) (hsize : E.card * M ≤ b₀ * D^Fintype.card υ) :
    E.card * M ≤ max (rankFee γ.ambient G (Fintype.card υ) C b) (b₀ * (Fintype.card υ).factorial) *
      imageHilbert φ D := by
  classical
  let ι := (Subtype.val : E → τ)
  have h := rank κ γ cy (s.pull ι) hg hd (cc.pull κ ι) (ht.restrict κ γ cy s) φ univ
    (fun z _ => hker z z.property) hfib (by simpa using hsize)
  simpa using h

/-- Angular wall occupancy on a subcloud of labels from which globally exceptional
motion edges have already been removed. Thus the maximal-null edge count may be
assumed on this `E`, not on all candidates in the ambient type `τ`. -/
theorem angular_on (E : Finset τ) {G D b C : ℕ} (hg : 1 ≤ G) (hd : 0 < D)
    (hv : 0 < Fintype.card υ) (cc : Certificates κ γ s G D) (ht : ChargedOn κ γ cy s E D D b)
    (φ : MvPolynomial υ K →ₐ[K] B) (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D)
    {F : MvPolynomial υ K} (hn : F ≠ 0) (hF : F.totalDegree ≤ D) (hw : φ F = 0) :
    E.card ≤ rankFee γ.ambient G (Fintype.card υ) C b * (Fintype.card υ + 1)^Fintype.card υ *
      D^(Fintype.card υ - 1) := by
  classical
  let ι := (Subtype.val : E → τ)
  have h := angular κ γ cy (s.pull ι) hg hd hv (cc.pull κ ι) (ht.restrict κ γ cy s)
    φ univ (fun z _ => hker z z.property) hfib hn hF hw
  simpa using h

end Erdos1083.ProjectedCharge
