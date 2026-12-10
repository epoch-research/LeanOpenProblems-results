import Submission.LightCayley
import Submission.FrameSpecialize
import Submission.QuaternionMotions
import Submission.StudyMoment

/-! # Real Signed Rank and its supporting estimates -/

section File_CayleyReal
/-  # Orthogonal Cayley matrices at all regular parameter values -/
noncomputable section
open Matrix
open scoped Matrix
namespace Erdos1083.CayleyCenter
variable {d : ℕ} {F : Type} [Field F]
private theorem transpose_skew (u : Edge d → F) : (skew u)ᵀ = -skew u := Matrix.ext fun i j => by
    change skew u j i = -skew u i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [skew,h,h.asymm]
    · simp [skew]
    · simp [skew,h,h.asymm]
theorem cayley_facts_of_det (u : Edge d → F) (hdet0 : (1+skew u).det ≠ 0) :
    (1 + skew u) * cayley u = 1 - skew u ∧ (cayley u)ᵀ * cayley u = 1 ∧ (cayley u).det = 1 := by
  let X := 1 + skew u; let Y := 1 - skew u
  have hsk := transpose_skew u
  have hX : Xᵀ = Y := by simp [X,Y, hsk, sub_eq_add_neg]
  have hY : Yᵀ = X := by rw [← hX, Matrix.transpose_transpose]
  have hXY : X * Y = Y * X := by dsimp [X,Y]; noncomm_ring
  have hxDet : IsUnit X.det := isUnit_iff_ne_zero.mpr hdet0
  have hdet : Y.det = X.det := by rw [← hX, Matrix.det_transpose]
  have hyDet : IsUnit Y.det := hdet ▸ hxDet
  change X * (Y * X⁻¹) = Y ∧ (Y * X⁻¹)ᵀ * (Y * X⁻¹) = 1 ∧ (Y * X⁻¹).det = 1
  have hl : X * (Y * X⁻¹) = Y := by rw [←mul_assoc, hXY, mul_assoc, Matrix.mul_nonsing_inv _ hxDet, mul_one]
  refine ⟨hl, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hX, hY, mul_assoc, hl, Matrix.nonsing_inv_mul _ hyDet]
  · rw [Matrix.det_mul, hdet, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ hxDet, Matrix.det_one]
theorem real_regular (u : Edge d → ℝ) : (1+skew u).det ≠ 0 := by
  intro h; obtain ⟨v,hv,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hz := Matrix.dotProduct_transpose_mulVec (skew u) v v
  rw [transpose_skew, Matrix.neg_mulVec,dotProduct_neg] at hz
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at hm
  have he := congrArg (dotProduct v) hm
  rw [dotProduct_add,dotProduct_zero] at he
  exact hv (dotProduct_self_eq_zero.mp (by linarith))
theorem real_cayley_facts (u : Edge d → ℝ) :
    (1 + skew u) * cayley u = 1 - skew u ∧ (cayley u)ᵀ * cayley u = 1 ∧ (cayley u).det = 1 :=
  cayley_facts_of_det u (real_regular u)
end Erdos1083.CayleyCenter
end
end File_CayleyReal

section File_RealFrame
/-  # Real realization of bounded-degree interpolation for translated Cayley frames -/
noncomputable section
open Matrix MvPolynomial
open scoped Matrix
namespace Erdos1083.RealFrame
open CayleyCenter FrameSpecialize
variable {d : ℕ} {F : Type} [Field F]
private abbrev P (d : ℕ) := MvPolynomial (Edge d) ℝ
private def den {R : Type*} [CommRing R] (u : Edge d → R) := (1 + skew u).det
private def num {R : Type*} [CommRing R] (u : Edge d → R) :=
  (1 - skew u) * (1 + skew u).adjugate
private theorem num_eq (u : Edge d → F) (hu : den u ≠ 0) :
    num u = den u • cayley u := by
  let h : IsUnit (1+skew u).det := hu.isUnit
  rw [cayley, Matrix.nonsing_inv_apply _ h, Matrix.mul_smul, smul_smul]
  simp [num, Units.val_inv_eq_inv_val, IsUnit.unit_spec, den, show (1+skew u).det ≠ 0 from hu]
private theorem map_den {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Edge d → R) : f (den u) = den (f ∘ u) := by
  simp only [den, RingHom.map_det, map_add, map_one, map_skew]
private theorem map_num {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Edge d → R) : f.mapMatrix (num u) = num (f ∘ u) := by
  simp only [num, map_mul, map_sub, map_one, map_skew, RingHom.map_adjugate, map_add]
private theorem map_num_apply {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Edge d → R) (i j : Fin d) :
    f (num u i j) = num (f ∘ u) i j := congrFun (congrFun (map_num f u) i) j
private def visibleNumerator (x y : Fin d → ℝ) (j : Fin d) : P d :=
  den X * C (y j) - ∑ k, num X j k * C (x k)
def visible {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (U : Matrix (Fin d) (Fin d) S) (x y : Fin d → R) :=
  f ∘ y - U *ᵥ (f ∘ x)
private theorem visibleNumerator_eq [Algebra ℝ F] (u : Edge d → F) (hu : den u ≠ 0)
    (x y : Fin d → ℝ) (j : Fin d) :
    aeval u (visibleNumerator x y j) = den u * visible (algebraMap ℝ F) (cayley u) x y j := by
  let ev := (aeval u (R := ℝ)).toRingHom
  have he : ev ∘ X = u := funext fun i => aeval_X (R := ℝ) u i
  have hd : ev (den (d := d) X) = den u := by rw [map_den, he]
  have hn (i k : Fin d) : ev (num X i k) = den u * cayley u i k := by
    rw [map_num_apply, he, num_eq u hu]; rfl
  change ev (den X * C (y j) - ∑ k, num X j k * C (x k)) = _
  simp only [map_sub, map_mul, map_sum, hd, hn, show ∀ c : ℝ, ev (C c) = algebraMap ℝ F c from
    fun c => aeval_C u c, visible, Pi.sub_apply, Function.comp_apply, mulVec, dotProduct,
    mul_sub, Finset.mul_sum, mul_assoc]
theorem specialize [Algebra ℝ F] {γ : Type*} {G : Finset γ} {I : γ → Type*}
    [∀ g, Fintype (I g)] (x y : ∀ g, I g → Fin d → ℝ) (D : γ → ℕ)
    (u : Edge d → F) (hu : (1+skew u).det ≠ 0)
    (H : ∀ g ∈ G, Interpolates (fun i => visible (algebraMap ℝ F) (cayley u) (x g i) (y g i))
      (D g)) : ∃ U : Matrix (Fin d) (Fin d) ℝ, Uᵀ * U = 1 ∧ U.det = 1 ∧
      ∀ g ∈ G, Interpolates (fun i => y g i - U *ᵥ x g i) (D g) := by
  let Y (g : γ) (i : I g) := visibleNumerator (x g i) (y g i)
  have h' g (hg : g ∈ G) : Interpolates (fun i j => aeval u (Y g i j)) (D g) := by
    simp only [Y, visibleNumerator_eq u hu]
    exact (H g hg).smul (show den u ≠ 0 from hu)
  obtain ⟨v, _, hv⟩ := specialize_blocks Y D u 1 (by simp) h'
  refine ⟨cayley v, (real_cayley_facts v).2.1, (real_cayley_facts v).2.2, fun g hg => ?_⟩
  have hD : den v ≠ 0 := real_regular v
  have hs := (hv g hg).smul (inv_ne_zero hD)
  have he i j : eval v (Y g i j) = den v * ((y g i - cayley v *ᵥ x g i) j) :=
    visibleNumerator_eq v hD _ _ _
  simpa only [he, inv_mul_cancel_left₀ hD] using hs
end Erdos1083.RealFrame
end
end File_RealFrame

section File_RealFrameRank
/-  # From generic filtered ranks to real translated-frame selectors -/
noncomputable section
open MvPolynomial Matrix Module Finset
open scoped Matrix
namespace Erdos1083.RealFrame
open FrameSpecialize CayleyCenter BaseSupport Hilbert
variable {K σ α : Type*} [Field K]
abbrev rankOn (z : α → σ → K) (V : Finset α) (D : ℕ) :=
  imageHilbert (cloud fun i : V => z i.val) D
private theorem rankOn_eq (z : α → σ → K) (V : Finset α) (D : ℕ) :
    rankOn z V D = finrank K (Submodule.span K ((fun i => row D (z i)) '' (V : Set α))) := by
  rw [rankOn, cloud_hilbert_eq_row_rank, Set.image_eq_range]
  rfl
theorem exists_basis_block (z : α → σ → K) (V : Finset α) (D : ℕ) :
    ∃ W ⊆ V, W.card = rankOn z V D ∧ Interpolates (fun i : W => z i.val) D := by
  classical
  let r (i : α) := row D (z i)
  obtain ⟨S, hS, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K r) (Set.empty_subset (↑V : Set α))
  let W := (V.finite_toSet.subset hS).toFinset
  have hW : (↑W : Set α) = S := (V.finite_toSet.subset hS).coe_toFinset
  have hWV : W ⊆ V := by apply Finset.coe_subset.mp; rwa [hW]
  have hspan : Submodule.span K (r '' (↑V : Set α)) = Submodule.span K (r '' (W : Set α)) := by
    rw [hW]
    exact Submodule.span_eq_of_le _ hs (Submodule.span_mono (Set.image_mono hS))
  have hli : LinearIndepOn K r (↑W : Set α) := hW.symm ▸ hi
  have hr : finrank K (Submodule.span K (r '' (W : Set α))) = W.card := by
    rw [Set.image_eq_range, finrank_span_eq_card hli]
    change Fintype.card W = W.card
    simp
  refine ⟨W, hWV, ?_, ?_⟩
  · rw [rankOn_eq]
    change W.card = finrank K (Submodule.span K (r '' (V : Set α)))
    rw [hspan, hr]
  · let ev := cloud (fun i : W => z i.val)
    have hdim : imageHilbert ev D = W.card := (rankOn_eq z W D).trans hr
    have htop : filteredImage ev D = ⊤ := Submodule.eq_top_of_finrank_eq
      (hdim.trans (by simp))
    intro f
    have hf : f ∈ filteredImage ev D := htop.symm ▸ Submodule.mem_top
    obtain ⟨p, hp, he⟩ := hf
    exact ⟨p, (mem_restrictTotalDegree ..).mp hp, congrFun he⟩
variable {d : ℕ} {F : Type} [Field F] [Algebra ℝ F]
theorem exists_large_blocks [DecidableEq α] (x y : α → Fin d → ℝ) (S : Finset α) (k D : ℕ)
    (u : Edge d → F) (hu : (1+skew u).det ≠ 0)
    (h : ∀ V ⊆ S, V.card ≤ k * rankOn
      (fun i => visible (algebraMap ℝ F) (cayley u) (x i) (y i)) V D) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ, Uᵀ * U = 1 ∧ U.det = 1 ∧
    ∀ V ⊆ S, ∃ W ⊆ V, V.card ≤ k * W.card ∧
      ∃ p : W → MvPolynomial (Fin d) ℝ, (∀ i, (p i).totalDegree ≤ D) ∧
        ∀ i j : W, eval (y i - U *ᵥ x i) (p j) = if i.val = j.val then 1 else 0 := by
  classical
  let z i := visible (algebraMap ℝ F) (cayley u) (x i) (y i)
  choose B hB hcard hB' using (fun V : Finset α => exists_basis_block z V D)
  obtain ⟨U, hU, hd, hs⟩ := specialize (G := S.powerset) (I := fun V => ↥(B V))
    (fun _ i => x i) (fun _ i => y i) (fun _ => D) u hu (fun V _ => hB' V)
  refine ⟨U, hU, hd, fun V hV => ⟨B V, hB V, hcard V ▸ h V hV, ?_⟩⟩
  choose p hp he using (interpolates_iff_deltas _ _).mp (hs V (mem_powerset.mpr hV))
  exact ⟨p, hp, fun i j => by simpa only [Subtype.ext_iff] using he j i⟩
end Erdos1083.RealFrame
end
end File_RealFrameRank

section File_RealSignedRank
/-  # Real interpolation from a fixed signed Cayley projection -/
noncomputable section
open Matrix MvPolynomial
open scoped Matrix
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.StudyPackets
open CayleyCenter Hilbert BaseSupport
variable {Z : Type*} {d : ℕ} {E : Type} [Field E] [Algebra ℝ E]
abbrev signedProjection (t : Fin d) (s : Bool) (u : Edge d → E) (x y : Fin d → ℝ) : Fin d → E :=
  (algebraMap ℝ E ∘ y) - (cayley u * diagonal (fun j => if j = t then
    (if s then (-1 : E) else 1) else 1)) *ᵥ (algebraMap ℝ E ∘ x)
theorem exists_signed_blocks (a b : Z → Fin d → ℝ) (U : Finset Z) (s : Bool) (k D : ℕ)
    (t : Fin d) (u : Edge d → E) (hu : (1 + skew u).det ≠ 0)
    (h : ∀ C ⊆ U, C.card ≤ k * imageHilbert
      (cloud (fun i : C => signedProjection t s u (a i) (b i))) D) :
    ∃ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ * M = 1 ∧ M.det = (if s then -1 else 1) ∧
      ∀ C ⊆ U, ∃ A ⊆ C, C.card ≤ k * A.card ∧ ∃ p : A → MvPolynomial (Fin d) ℝ,
        (∀ i, (p i).totalDegree ≤ D) ∧ ∀ i j : A,
          eval (b i - M *ᵥ a i) (p j) = if i.val = j.val then 1 else 0 := by
  classical
  let J := diagonal (fun j : Fin d => if j = t then (if s then (-1 : ℝ) else 1) else 1)
  have hJ : Jᵀ * J = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; by_cases hit : i = t <;> cases s <;> simp [J, hit]
    · simp [J, hij]
  have hJdet : J.det = (if s then -1 else 1) := by simp [J, det_diagonal]
  have hmap (x : Fin d → ℝ) : algebraMap ℝ E ∘ (J *ᵥ x) =
      diagonal (fun j => if j = t then (if s then (-1 : E) else 1) else 1) *ᵥ
        (algebraMap ℝ E ∘ x) := by
    funext j
    by_cases hj : j = t <;> cases s <;> simp [J, mulVec_diagonal, hj]
  have hvis (z : Z) : RealFrame.visible (algebraMap ℝ E) (cayley u) (J *ᵥ a z) (b z) =
      signedProjection t s u (a z) (b z) := by
    rw [RealFrame.visible, hmap, mulVec_mulVec]
  obtain ⟨M, hM, hdet, hblocks⟩ := RealFrame.exists_large_blocks (fun z => J *ᵥ a z) b U k D u hu
    (fun C hC => by simpa only [RealFrame.rankOn, hvis] using h C hC)
  refine ⟨M * J, ?_, ?_, ?_⟩
  · rw [transpose_mul, mul_assoc, ← mul_assoc Mᵀ, hM, one_mul, hJ]
  · rw [det_mul, hdet, one_mul, hJdet]
  · intro C hC
    obtain ⟨A, hA, hcard, p, hp, hδ⟩ := hblocks C hC
    exact ⟨A, hA, hcard, p, hp, fun i j => by simpa only [mulVec_mulVec] using hδ i j⟩
theorem signedSplit_of_regularRank (a b : Z → Fin 3 → ℝ) (U : Finset Z) (s : Bool) (k D : ℕ)
    (t : Fin 3) (u : Edge 3 → E) (hu : (1 + skew u).det ≠ 0)
    (h : ∀ C ⊆ U, C.card ≤ k * imageHilbert
      (cloud (fun i : C => signedProjection t s u (a i) (b i))) D) : SignedSplit a b U s k D := by
  obtain ⟨M, hM, hd, hblocks⟩ := exists_signed_blocks a b U s k D t u hu h
  intro C hC
  obtain ⟨A, hA, hcard, hP⟩ := hblocks C hC
  exact ⟨A, hA, hcard, M, hM, hd, hP⟩
theorem signedSplit_of_genericRank {K : Type} [Field K] [Algebra K E]
    (a b : Z → Fin 3 → ℝ) (U : Finset Z) (s : Bool) (k D : ℕ)
    (t : Fin 3) (u : Edge 3 → E) (hu : AlgebraicIndependent K u)
    (h : ∀ C ⊆ U, C.card ≤ k * imageHilbert
      (cloud (fun i : C => signedProjection t s u (a i) (b i))) D) : SignedSplit a b U s k D :=
  signedSplit_of_regularRank a b U s k D t u (det_skew_add_ne_zero u hu) h
theorem signedSplit_of_towerRank {K F : Type} [Field K] [Field F] [Algebra ℝ K] [Algebra K F]
    (a b : Z → Fin 3 → ℝ) (U : Finset Z) (s : Bool) (k D : ℕ)
    (t : Fin 3) (u : Edge 3 → F) (hu : AlgebraicIndependent K u)
    (h : ∀ C ⊆ U, C.card ≤ k * imageHilbert (cloud (fun i : C =>
      RealFrame.visible ((algebraMap K F).comp (algebraMap ℝ K))
        (cayley u * diagonal (fun j => if j = t then (if s then (-1 : F) else 1) else 1))
        (a i) (b i))) D) : SignedSplit a b U s k D := by
  let : Algebra ℝ F := ((algebraMap K F).comp (algebraMap ℝ K)).toAlgebra
  exact signedSplit_of_genericRank a b U s k D t u hu h
end Erdos1083.StudyPackets
end
end File_RealSignedRank

