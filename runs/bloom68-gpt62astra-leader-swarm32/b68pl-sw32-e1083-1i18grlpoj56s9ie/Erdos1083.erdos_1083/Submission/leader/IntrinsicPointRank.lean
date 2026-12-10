import Submission.SphericalPhysical
import Submission.MetricSelectors

/-! # Ordinary rank of a class of physical point pairs

A label `q` is the ordered match `(source, target)`, but the intrinsic polynomial
variables are ordered **target first**, source second. We rename the variables of
source-first selectors, leaving the label, the class `Q`, and the presentation `φ`
unchanged. Kernel containment is needed only at the points of `Q`.
-/

namespace Erdos1083.IntrinsicPointRank

open MvPolynomial SphericalCoordinates

/-- Read a two-block coordinate tuple in the opposite order. -/
def rev {σ τ F : Type*} (v : σ ⊕ τ → F) : τ ⊕ σ → F :=
  Sum.elim (fun j => v (.inr j)) (fun i => v (.inl i))

private theorem rev_comp_swap {σ τ F : Type*} (v : σ ⊕ τ → F) : rev v ∘ Sum.swap = v := by
  funext i
  cases i <;> rfl

/-- Renaming by `Sum.swap` gives the same selector degree in target-first variables. -/
theorem selects_rev {α σ τ F : Type*} [Field F] {x : α → σ ⊕ τ → F} {Q : Finset α} {D : ℕ}
    (h : Selects x Q D) : Selects (fun q => rev (x q)) Q D := by
  intro a ha
  obtain ⟨f, hd, h1, h0⟩ := h a ha
  refine ⟨rename Sum.swap f, (totalDegree_rename_le _ _).trans hd, ?_, ?_⟩
  · simpa only [eval_rename, rev_comp_swap] using h1
  · intro b hb hba
    simpa only [eval_rename, rev_comp_swap] using h0 b hb hba

/-- The finite-set and subtype-indexed selector interfaces agree over the coefficient field.
This also lets a packet supplied as `MetricSelectors.Deltas` serve as a marginal. -/
theorem selects_iff_deltas {α σ F : Type*} [Field F] {x : α → σ → F} {Q : Finset α}
    {D : ℕ} : Selects x Q D ↔ MetricSelectors.Deltas F (fun q : Q => x q.val) D := by
  constructor
  · intro h i
    obtain ⟨f, hd, h1, h0⟩ := h i.val i.property
    exact ⟨f, hd, h1, fun j hij => h0 j.val j.property (fun e => hij (Subtype.ext e.symm))⟩
  · intro h a ha
    obtain ⟨f, hd, h1, h0⟩ := h ⟨a, ha⟩
    exact ⟨f, hd, h1, fun b hb hba => h0 ⟨b, hb⟩ (fun e => hba (congrArg Subtype.val e).symm)⟩

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Kernel-ownership form of the ordinary rank bound. The coefficient embedding need
not be installed as an `Algebra` instance. -/
theorem card_le_finrank_of_selects {α σ F : Type*} [Finite σ] [Field F] {x : α → σ → F}
    {Q : Finset α} {D : ℕ} (h : Selects x Q D) (ρ : F →+* K) (φ : MvPolynomial σ K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ x q) : MvPolynomial σ K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K ((restrictTotalDegree σ K D).map φ.toLinearMap) := by
  apply (h.extend ρ).card_le_image φ
  intro f hf q hq
  exact RingHom.mem_ker.mp (hk q hq (RingHom.mem_ker.mpr hf))

variable {d : ℕ}

/-- Target `.inl`, source `.inr` for an ordered Euclidean match. -/
abbrev euclideanCoord (q : E d × E d) : Coord d → ℝ :=
  Sum.elim (q.2 : Fin d → ℝ) (q.1 : Fin d → ℝ)

/-- Target `.inl`, source `.inr` after simultaneous Witt normalization. -/
noncomputable abbrev wittCoord (R : Frame d) (q : E (d+1) × E (d+1)) : Coord d → ℝ :=
  Sum.elim (affine R q).2 (affine R q).1

/-- Arbitrary Euclidean endpoint packets: source degree `DX` and target degree `DY`
add, even if `Q` is not the whole product. -/
theorem euclidean_of_marginals {X Y : Finset (E d)} {DX DY : ℕ}
    (hx : Selects (fun p : E d => p.ofLp) X DX) (hy : Selects (fun p : E d => p.ofLp) Y DY)
    (Q : Finset (E d × E d)) (hQ : Q ⊆ X ×ˢ Y)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ euclideanCoord q) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K ((restrictTotalDegree (Coord d) K (DX + DY)).map φ.toLinearMap) := by
  let e (q : Q) : X × Y := (⟨_, (Finset.mem_product.mp (hQ q.property)).1⟩,
                             ⟨_, (Finset.mem_product.mp (hQ q.property)).2⟩)
  have he : Function.Injective e := fun _ _ h => Subtype.ext <| Prod.ext
    (congrArg (fun z : X × Y => z.1.val) h) (congrArg (fun z : X × Y => z.2.val) h)
  have h : Selects (fun q : E d × E d => Sum.elim q.1.ofLp q.2.ofLp) Q (DX + DY) :=
    selects_iff_deltas.mpr (((selects_iff_deltas.mp hx).prod (selects_iff_deltas.mp hy)).comp e he)
  exact card_le_finrank_of_selects (selects_rev h) ρ φ hk

/-- Ordinary Euclidean point rank at four times the number of distances in `P`. -/
theorem euclidean (P : Finset (E d)) (Q : Finset (E d × E d)) (hQ : Q ⊆ P ×ˢ P)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ euclideanCoord q) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K
      ((restrictTotalDegree (Coord d) K (4 * distinctDistances P)).map φ.toLinearMap) := by
  have h : Selects (fun q : E d × E d => Sum.elim q.1.ofLp q.2.ofLp) Q (4 * distinctDistances P) :=
    selects_iff_deltas.mpr (MetricSelectors.euclidean_pairs ℝ P Q hQ)
  exact card_le_finrank_of_selects (selects_rev h) ρ φ hk

/-- A selector already obtained in `pairPoint` coordinates is charged to the actual
presentation in *reversed* coordinates, with no change of degree. -/
theorem witt_of_pair_selects {R : Frame d} {Q : Finset (E (d+1) × E (d+1))} {D : ℕ}
    (h : Selects (pairPoint R) Q D) (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ wittCoord R q) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K ((restrictTotalDegree (Coord d) K D).map φ.toLinearMap) :=
  card_le_finrank_of_selects (selects_rev h) ρ φ hk

/-- Projective-patch selectors on arbitrary source and target packets. The two
physical patch frames may be different from each other and from the Witt frame. -/
theorem witt_of_marginals {P X Y : Finset (E (d+1))} (hp : UnitCloud P) (hX : X ⊆ P)
    (hY : Y ⊆ P) {R : Frame d} (hg : Good R P) (S T : Frame d)
    (hS : ∀ x ∈ X, S x 0 ≠ 0) (hT : ∀ y ∈ Y, T y 0 ≠ 0) {DX DY : ℕ}
    (hx : Selects (site S) X DX) (hy : Selects (site T) Y DY)
    (Q : Finset (E (d+1) × E (d+1))) (hQ : Q ⊆ X ×ˢ Y)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ wittCoord R q) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K
      ((restrictTotalDegree (Coord d) K (2 * (DX + DY))).map φ.toLinearMap) :=
  witt_of_pair_selects (selects_pair hp hX hY hg S T hS hT hx hy Q hQ) ρ φ hk

/-- Ordinary Witt point rank at eight times the number of chord distances in `P`,
in any given good frame (such a frame exists for an antipode-free unit cloud). -/
theorem witt {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (Q : Finset (E (d+1) × E (d+1))) (hQ : Q ⊆ P ×ˢ P)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ wittCoord R q) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K
      ((restrictTotalDegree (Coord d) K (8 * distinctDistances P)).map φ.toLinearMap) := by
  have hn : NoAntipodes P := by
    intro x hx hneg
    apply hg.pair x hx (-x) hneg
    change (R x) 0 + (R (-x)) 0 = 0
    simp
  have hs := selects_site_metric hp hn R hg.site
  apply witt_of_pair_selects ?_ ρ φ hk
  simpa only [show 2 * (2 * distinctDistances P + 2 * distinctDistances P) =
    8 * distinctDistances P by omega] using
    selects_pair hp (fun _ h => h) (fun _ h => h) hg R R hg.site hg.site hs hs Q hQ

/-- Distance-budget form: `s` can be an upper bound, not the exact distance count. -/
theorem witt_of_le {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    {s : ℕ} (hs : distinctDistances P ≤ s) (Q : Finset (E (d+1) × E (d+1))) (hQ : Q ⊆ P ×ˢ P)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ wittCoord R q) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K ((restrictTotalDegree (Coord d) K (8 * s)).map φ.toLinearMap) := by
  apply (witt hp hg Q hQ ρ φ hk).trans
  apply Submodule.finrank_mono (Submodule.map_mono ?_)
  intro f hf
  exact (mem_restrictTotalDegree _ _ _).mpr
    (((mem_restrictTotalDegree _ _ _).mp hf).trans (Nat.mul_le_mul_left 8 hs))

end Erdos1083.IntrinsicPointRank
