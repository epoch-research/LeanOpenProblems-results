import Submission.FamilyConormal
import Submission.VerticalFrameCut
import Submission.FiberAmbient31
import Submission.FamilyTransfer
import Submission.FrameTransfer
import Submission.ReducedUnion

/-!
# A bounded frame-transverse equation for a family of isolated components

`exists_low_degree_nonstable` works over any characteristic-zero field tower `k → K`.
Each selected prime may have its own coefficient derivation and polynomial velocities.
Only nonstability of the ideal is required: after the common projection has been chosen,
we subtract an extension of the coefficient derivation to produce a nonzero vertical jet.

`exists_low_degree_nonstable_on_union` takes the quotient by the intersection of the
selected primes. Its sharp Hilbert upper bound follows from their canonical degrees.
In particular the variables can be the full upstairs visible/hidden coordinates of a
Kummer presentation: the equations, ideals, degrees and frame tests are all upstairs.
There is no assumption about the images of frame velocities under projection.
-/

namespace Erdos1083.FamilyInterpolation

open MvPolynomial Module NormField GenericFiber

variable {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]

/-- Given any normalization parameters on a prime, a frame that does not preserve the
prime gives a nonzero ordinary vertical velocity computing the frame on *all relations*.
The direction is constructed for the given parameters, not specified in advance. -/
theorem exists_vertical_frame_jet {σ ι : Type*} [Fintype σ] (P : Ideal (MvPolynomial σ K))
    [P.IsPrime] (δ : Derivation k K K) (v : σ → MvPolynomial σ K) (T : ι → MvPolynomial σ K)
    (hb : IsTranscendenceBasis K (fun a ↦ aeval (fracCoord K P) (T a)))
    (hnon : ∃ f ∈ P, FrameDerivation.lift δ v f ∉ P) :
    ∃ u : σ → funcField K P, u ≠ 0 ∧ (∀ a, FiberRank.dotGrad (fracCoord K P) u (T a) = 0) ∧
      ∀ f ∈ P, FiberRank.dotGrad (fracCoord K P) u f =
        aeval (fracCoord K P) (FrameDerivation.lift δ v f) := by
  obtain ⟨f, hf, hδ⟩ := hnon
  obtain ⟨u, hu, hT, hrel⟩ := VerticalFrameCut.exists_vertical δ v (fracCoord K P) T hb
    ⟨f, (fracCoord_eval_eq_zero K P f).2 hf, fun h ↦ hδ ((fracCoord_eval_eq_zero K P _).1 h)⟩
  exact ⟨u, hu, hT, fun g hg ↦ hrel g ((fracCoord_eval_eq_zero K P g).2 hg)⟩

variable {J γ V : Type*} [Fintype J] [Nonempty J] [Fintype γ] [AddCommGroup V] [Module K V]
variable {r : ℕ}

section Fin

variable {d : ℕ}
local notation "Pol" => MvPolynomial (Fin d) K

/-- Frame-transverse relation in `Fin d` coordinates. The one Hilbert test uses the sum
of the intrinsic degrees of just the selected equidimensional minimal primes. -/
theorem exists_low_degree_nonstable_fin (P : J → Ideal Pol) (hinj : Function.Injective P)
    (hdim : ∀ j, Affine.dim K (P j) = r) (G : γ → Pol) (D : ℕ)
    (hD : ∀ a, (G a).totalDegree ≤ D) (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (φ : Pol →ₗ[K] V) (hker : ∀ f, φ f = 0 → ∀ j, f ∈ P j)
    (t : ℕ) (ht : 5 * r * (2 * d * D + 1 + r) ≤ t)
    (hupper : finrank K ((restrictTotalDegree (Fin d) K (2 * d * D + 1 + t)).map φ) ≤
      (∑ j, Affine.degree (P j)) * (2 * d * D + 1 + t + r).choose r)
    (δ : J → Derivation k K K) (v : J → Fin d → Pol)
    (hnon : ∀ j, ∃ f ∈ P j, FrameDerivation.lift (δ j) (v j) f ∉ P j) :
    ∃ f : Pol, f.totalDegree ≤ 2 * d * D + 1 + t ∧ φ f = 0 ∧
      ∃ j, FrameDerivation.lift (δ j) (v j) f ∉ P j := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  have (j : J) : (P j).IsPrime := (hmin j).isPrime
  apply exists_conormal_witness_of_realize_vertical P hinj hdim G D hD hmin φ hker t ht hupper
    (fun j f ↦ FrameDerivation.lift (δ j) (v j) f ∉ P j)
  intro c hp j
  let x := fracCoord K (P j)
  have hb : IsTranscendenceBasis K (fun a ↦ aeval x (rowForm (c a))) := by
    change IsTranscendenceBasis K (fun a ↦ rowValue x (c a))
    simpa only [rowValue_eq_sum] using (hp j).basis
  obtain ⟨u, hu, hrow, hrel⟩ := exists_vertical_frame_jet (P j) (δ j) (v j)
    (fun a ↦ rowForm (c a)) hb (hnon j)
  refine ⟨u, hu, fun a ↦ (jet_rowForm x u (c a)).symm.trans (hrow a), ?_⟩
  intro f hf hj hδf
  exact hj ((hrel f hf).trans ((fracCoord_eval_eq_zero K (P j) _).2 hδf))

end Fin

section Arbitrary

variable {σ : Type*} [Fintype σ]
local notation "Pol" => MvPolynomial σ K
local notation "d" => Fintype.card σ

/-- Projection-free frame witness on an arbitrary finite set of variables, including a
visible/hidden sum. The linear test `φ` can be any map whose kernel consists of relations
on all the selected branches and whose rank has the indicated upper bound at the cutoff. -/
theorem exists_low_degree_nonstable (P : J → Ideal Pol) (hinj : Function.Injective P)
    (hdim : ∀ j, Affine.dim K (P j) = r) (G : γ → Pol) (D : ℕ)
    (hD : ∀ a, (G a).totalDegree ≤ D) (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (φ : Pol →ₗ[K] V) (hker : ∀ f, φ f = 0 → ∀ j, f ∈ P j)
    (t : ℕ) (ht : 5 * r * (2 * d * D + 1 + r) ≤ t)
    (hupper : finrank K ((restrictTotalDegree σ K (2 * d * D + 1 + t)).map φ) ≤
      (∑ j, Affine.degree (P j)) * (2 * d * D + 1 + t + r).choose r)
    (δ : J → Derivation k K K) (v : J → σ → Pol)
    (hnon : ∀ j, ∃ f ∈ P j, FrameDerivation.lift (δ j) (v j) f ∉ P j) :
    ∃ f : Pol, f.totalDegree ≤ 2 * d * D + 1 + t ∧ φ f = 0 ∧
      ∃ j, FrameDerivation.lift (δ j) (v j) f ∉ P j := by
  classical
  let : CharZero K := Algebra.charZero_of_charZero k K
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let Q (j : J) := (P j).map e.toRingEquiv
  let ψ := φ.comp e.symm.toLinearMap
  let w (j : J) (i : Fin d) := e (v j (E.symm i))
  have he (p) : (e p).totalDegree = p.totalDegree := totalDegree_renameEquiv E p
  have hψ (p) : ψ (e p) = φ p := by simp [ψ]
  have hmem (j p) : e p ∈ Q j ↔ p ∈ P j := Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)
  have hlift (j p) : e (FrameDerivation.lift (δ j) (v j) p) =
      FrameDerivation.lift (δ j) (w j) (e p) := FrameDerivation.rename_lift E (δ j) (v j) p
  have hinj' : Function.Injective Q := by
    intro i j hij
    apply hinj
    ext p
    rw [← hmem i, hij, hmem j]
  have hmin' (j) : Q j ∈ (Ideal.span (Set.range (e ∘ G))).minimalPrimes := by
    have h := map_mem_minimalPrimes e.toRingEquiv (hmin j)
    rw [Ideal.map_span] at h
    rwa [Set.range_comp]
  have hker' (p) (hp : ψ p = 0) (j) : p ∈ Q j := by
    obtain ⟨g, rfl⟩ := e.surjective p
    exact (hmem j g).2 (hker g ((hψ g).symm.trans hp) j)
  have hmap (B : ℕ) : (restrictTotalDegree (Fin d) K B).map ψ = (restrictTotalDegree σ K B).map φ := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨p, rfl⟩ := e.surjective g
      exact ⟨p, (mem_restrictTotalDegree ..).2 ((he p).symm.trans_le ((mem_restrictTotalDegree ..).1 hg)),
        (hψ p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e p, (mem_restrictTotalDegree ..).2 ((he p).trans_le ((mem_restrictTotalDegree ..).1 hp)), hψ p⟩
  have hdeg (j) : Affine.degree (Q j) = Affine.degree (P j) := by
    have := (hmin j).isPrime
    exact degree_map_eq e he (P j)
  obtain ⟨g, hgB, hg, j, hj⟩ := exists_low_degree_nonstable_fin Q hinj'
    (fun j ↦ (Affine.dim_eq_of_equiv e (P j)).symm.trans (hdim j)) (e ∘ G) D
    (fun a ↦ (he _).trans_le (hD a)) hmin' ψ hker' t ht
    (by
      rw [hmap (2 * d * D + 1 + t)]
      simpa only [hdeg] using hupper) δ w (fun j ↦ by
      obtain ⟨p, hp, hδ⟩ := hnon j
      exact ⟨e p, (hmem j p).2 hp, fun h ↦ hδ ((hmem j _).1 ((hlift j p).symm ▸ h))⟩)
  obtain ⟨f, rfl⟩ := e.surjective g
  exact ⟨f, (he f).symm.trans_le hgB, (hψ f).symm.trans hg, j,
    fun h ↦ hj ((hlift j f) ▸ (hmem j _).2 h)⟩

/-- Taking `φ` to be the quotient by the intersection needs no Hilbert hypothesis.
The one bounded equation vanishes on the entire selected family and its frame derivative
escapes at least one branch. In an upstairs presentation all tests take place there; this
asserts neither invariance of the witness nor its descent to the downstairs ring. -/
theorem exists_low_degree_nonstable_on_union (P : J → Ideal Pol) (hinj : Function.Injective P)
    (hdim : ∀ j, Affine.dim K (P j) = r) (G : γ → Pol) (D : ℕ)
    (hD : ∀ a, (G a).totalDegree ≤ D) (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (t : ℕ) (ht : 5 * r * (2 * d * D + 1 + r) ≤ t)
    (δ : J → Derivation k K K) (v : J → σ → Pol)
    (hnon : ∀ j, ∃ f ∈ P j, FrameDerivation.lift (δ j) (v j) f ∉ P j) :
    ∃ f : Pol, f.totalDegree ≤ 2 * d * D + 1 + t ∧ (∀ j, f ∈ P j) ∧
      ∃ j, FrameDerivation.lift (δ j) (v j) f ∉ P j := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  let I := ⨅ j, P j
  let φ := (Ideal.Quotient.mkₐ K I).toLinearMap
  have hker (f : Pol) (hf : φ f = 0) : ∀ j, f ∈ P j :=
    Ideal.mem_iInf.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf : f ∈ I)
  let B := 2 * d * D + 1 + t
  have hupper : BezoutCut.hilb I B ≤ (∑ j, Affine.degree (P j)) * (B + r).choose r := by
    rw [Finset.sum_mul]
    apply (Affine.hilb_iInf_le_sum P B).trans (Finset.sum_le_sum ?_)
    intro j _
    have := (hmin j).isPrime
    simpa only [hdim j] using (Affine.hasDegree_of_prime (P j)).upper B
  obtain ⟨f, hB, hf, hj⟩ := exists_low_degree_nonstable P hinj hdim G D hD hmin φ hker t ht
    hupper δ v hnon
  exact ⟨f, hB, hker f hf, hj⟩

end Arbitrary
end Erdos1083.FamilyInterpolation
