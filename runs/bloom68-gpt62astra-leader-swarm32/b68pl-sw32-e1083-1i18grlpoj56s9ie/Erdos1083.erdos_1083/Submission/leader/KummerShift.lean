import Submission.KummerMixed

/-! # Uniform unramified coordinates for a finite incidence sample

One constant translation of the hidden coordinates moves **every** specified proper sample
ideal off the coordinate branch divisors. Entire positive-dimensional samples are allowed:
their ideals need merely avoid containing the branch equation. Degree costs are unchanged,
and the choice can be made in the original field of constants even over a frame-field extension.
-/
namespace Erdos1083.KummerShift
noncomputable section
open MvPolynomial KummerPieces
open scoped Classical

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- A nontrivial affine coordinate ring can put a given coordinate equal to at most one
specified base-field scalar. -/
theorem bad_subsingleton (I : Ideal (MvPolynomial σ K)) (hI : I ≠ ⊤) (i : σ) :
    {a : k | X i - C (algebraMap k K a) ∈ I}.Subsingleton := by
  have : Nontrivial (MvPolynomial σ K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let φ := Ideal.Quotient.mkₐ K I
  intro a ha b hb
  have h (t : k) (ht : X i - C (algebraMap k K t) ∈ I) : φ (X i) = (algebraMap K _) (algebraMap k K t) := by
    have hz : φ (X i - C (algebraMap k K t)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  exact (algebraMap k K).injective ((algebraMap K _).injective ((h a ha).symm.trans (h b hb)))

/-- Avoid all sample branch hyperplanes with one scalar in the infinite constant field.
No rational-point, prime, or zero-dimensionality assumption on the sample ideals. -/
theorem exists_shift [Infinite k] [Finite σ] {ι : Type*} [Finite ι]
    (m : ι → Ideal (MvPolynomial σ K)) (hm : ∀ z, m z ≠ ⊤) :
    ∃ c : k, ∀ (z : ι) (i : σ), X i - C (algebraMap k K c) ∉ m z := by
  let bad (z : ι) (i : σ) := {c : k | X i - C (algebraMap k K c) ∈ m z}
  have h : (⋃ z, ⋃ i, bad z i).Finite :=
    Set.finite_iUnion fun z => Set.finite_iUnion fun i => (bad_subsingleton (m z) (hm z) i).finite
  obtain ⟨c, hc⟩ := h.exists_notMem
  exact ⟨c, fun z i hi => hc (Set.mem_iUnion_of_mem z (Set.mem_iUnion_of_mem i hi))⟩

/-- Coordinate-ring map of `x ↦ x + c`. -/
def translate (c : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => X i + C (c i)

@[simp] theorem translate_X (c : σ → K) (i : σ) : translate c (X i) = X i + C (c i) := by simp [translate]

theorem translate_neg_comp (c : σ → K) : (translate c).comp (translate (-c)) = AlgHom.id K _ := by
  ext i
  simp

/-- Translation with the inverse translation supplied as its inverse. -/
def coordEquiv (c : σ → K) : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (translate c) (translate (-c)) (translate_neg_comp c)
    (by simpa only [neg_neg] using translate_neg_comp (-c))

/-- Translate sample and component ideals together; the new value of the coordinate over
the original sample is `X_i - c_i`. -/
theorem X_mem_translateIdeal_iff (I : Ideal (MvPolynomial σ K)) (c : σ → K) (i : σ) :
    X i ∈ I.map (translate c).toRingHom ↔ X i - C (c i) ∈ I := by
  have hs : Function.Surjective (translate c) := fun p => ⟨translate (-c) p,
    DFunLike.congr_fun (translate_neg_comp c) p⟩
  rw [Ideal.mem_map_iff_of_surjective (translate c).toRingHom hs]
  constructor
  · rintro ⟨p, hp, he⟩
    have he' : translate c p = X i := he
    have h : translate (-c) (translate c p) = p := by
      have H := DFunLike.congr_fun (translate_neg_comp (-c)) p
      simpa only [neg_neg, AlgHom.comp_apply, AlgHom.id_apply] using H
    rw [he'] at h
    simpa only [← h, translate_X, Pi.neg_apply, map_neg, sub_eq_add_neg] using hp
  · intro hp
    refine ⟨X i - C (c i), hp, ?_⟩
    change translate c (X i - C (c i)) = X i
    simp

/-- Keep weight-one coordinates fixed and choose a single common hidden-coordinate shift
in the original field of constants. Every thinner component carried by any sample satisfies
the same unramified condition. -/
theorem exists_hidden_translation [Infinite k] [Finite σ] {ι : Type*} [Finite ι]
    (m : ι → Ideal (MvPolynomial σ K)) (hm : ∀ z, m z ≠ ⊤) (w : σ → ℕ) :
    ∃ c : k, ∀ (z : ι) (P : Ideal (MvPolynomial σ K)), P ≤ m z →
      ∀ i, w i ≠ 1 → X i ∉ P.map (translate (fun j => if w j = 1 then 0 else algebraMap k K c)).toRingHom := by
  obtain ⟨c, hc⟩ := exists_shift (k:=k) m hm
  refine ⟨c, fun z P hp i hi => ?_⟩
  simpa only [X_mem_translateIdeal_iff, if_neg hi] using fun h => hc z i (hp h)

/-- The shifted Kummer map `Xᵢ ↦ Xᵢ^(wᵢ) + cᵢ`. -/
def shiftedLift [Fintype σ] (w : σ → ℕ) (c : σ → K) := (KummerPieces.lift w).comp (translate c)

@[simp] theorem shiftedLift_X [Fintype σ] (w : σ → ℕ) (c : σ → K) (i : σ) :
    shiftedLift w c (X i) = X i ^ w i + C (c i) := by simp [shiftedLift]

theorem shiftedLift_degree [Fintype σ] (w : σ → ℕ) (hw : ∀ i, 0 < w i) (c : σ → K)
    (p : MvPolynomial σ K) : (shiftedLift w c p).totalDegree = (KummerPieces.lift w p).totalDegree := by
  have le (c : σ → K) (p : MvPolynomial σ K) : (shiftedLift w c p).totalDegree ≤ (KummerPieces.lift w p).totalDegree := by
    change ((KummerPieces.lift w).comp (aeval (fun i => X i + C (c i))) p).totalDegree ≤ _
    rw [comp_aeval]
    apply subst_totalDegree_weighted w
    · intro j
      simp only [map_add, KummerPieces.lift_X, algHom_C]
      exact (totalDegree_add _ _).trans (by simp)
    · exact (mem_weightedSpace_iff hw _ _).mpr le_rfl
  apply (le c p).antisymm
  have h := le (-c) (translate c p)
  have e : translate (-c) (translate c p) = p := by
    simpa only [neg_neg, AlgHom.comp_apply, AlgHom.id_apply] using DFunLike.congr_fun (translate_neg_comp (-c)) p
  change (KummerPieces.lift w (translate (-c) (translate c p))).totalDegree ≤ _ at h
  rw [e] at h
  exact h

/-- Fix the entire light polynomial subring pointwise. -/
theorem translate_fixes_rename {τ : Type*} (j : τ → σ) (c : σ → K) (hc : ∀ i, c (j i) = 0)
    (p : MvPolynomial τ K) : translate c (rename j p) = rename j p := by
  have e : (translate c).comp (rename j) = rename j := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hc]
  exact DFunLike.congr_fun e p

/-- Intrinsic evaluation at a point and evaluation after translating coordinates agree.
This applies over an arbitrary extension, including the function field of a whole ray. -/
theorem eval_translate {L : Type*} [CommRing L] [Algebra K L] (c : σ → K) (z : σ → L)
    (p : MvPolynomial σ K) :
    aeval z (translate c p) = aeval (fun i => z i + algebraMap K L (c i)) p := by
  have e : (aeval z).comp (translate c) = aeval (fun i => z i + algebraMap K L (c i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact DFunLike.congr_fun e p

/-- Constant translation intertwines any two frame derivations agreeing on coefficients
if their coordinate velocities are related by the very same translation. -/
theorem commute_of_constant (c : σ → k) (D D' : Derivation k (MvPolynomial σ K) (MvPolynomial σ K))
    (hc : ∀ a : K, D' (C a) = translate (algebraMap k K ∘ c) (D (C a)))
    (hx : ∀ i, D' (X i) = translate (algebraMap k K ∘ c) (D (X i)))
    (p : MvPolynomial σ K) :
    D' (translate (algebraMap k K ∘ c) p) = translate (algebraMap k K ∘ c) (D p) := by
  have hzero (a : k) : D' (C (algebraMap k K a)) = 0 := by
    have h := D'.map_algebraMap a
    rw [IsScalarTower.algebraMap_apply k K (MvPolynomial σ K) a] at h
    exact h
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hc a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [Derivation.leibniz, smul_eq_mul, hzero, hp, hx]

end
end Erdos1083.KummerShift
