import Submission.AlgebraicLower.ColorOrientation

/-! Counting bad root tuples by the fixed integer bad-parameter locus. -/
noncomputable section
open Finset MvPolynomial
namespace Erdos571Lower
namespace EmbeddingFamily
variable {V E : Type} [Fintype V] [Fintype E] (F : RootedGraph.Frame V E)
variable {K : Type*}

abbrev Samples := Coeff F.a F.b (degree F) → K
abbrev RootTuple := F.Root × Fin F.b → K

def pack (f : Samples F (K := K)) (r : RootTuple F (K := K)) :
    ParamFin F F.a F.b (degree F) → K :=
  fun i ↦ Sum.elim f r ((paramEquiv F F.a F.b (degree F)).symm i)

@[simp] theorem pack_coefficient (f : Samples F (K := K)) (r : RootTuple F (K := K)) (c) :
    pack F f r (paramEquiv F F.a F.b (degree F) (.inl c)) = f c := by simp [pack]
@[simp] theorem pack_root (f : Samples F (K := K)) (r : RootTuple F (K := K)) (p) :
    pack F f r (paramEquiv F F.a F.b (degree F) (.inr p)) = r p := by simp [pack]

def packEquiv : (Samples F (K := K) × RootTuple F (K := K)) ≃
    (ParamFin F F.a F.b (degree F) → K) where
  toFun p := pack F p.1 p.2
  invFun x := (coefficients F F.a F.b (degree F) x,
    fun p ↦ x (paramEquiv F F.a F.b (degree F) (.inr p)))
  left_inv p := by ext <;> simp [pack, coefficients]
  right_inv x := by
    funext i
    obtain ⟨j, rfl⟩ := (paramEquiv F F.a F.b (degree F)).surjective i
    cases j <;> simp [pack, coefficients]

variable [Field K] [Fintype K]

def badRoots (f : Samples F (K := K)) : Finset (RootTuple F (K := K)) := by
  classical
  exact Finset.univ.filter (fun r ↦ pack F f r ∈
    GeometricPoints (infiniteFiberData (family F)) (Int.castRingHom K))

@[simp] theorem mem_badRoots (f : Samples F (K := K)) (r : RootTuple F (K := K)) :
    r ∈ badRoots F f ↔ pack F f r ∈
      GeometricPoints (infiniteFiberData (family F)) (Int.castRingHom K) := by
  classical
  simp [badRoots]

/-- Summing the bad root count is exactly counting bad coefficient/root points. -/
theorem sum_badRoots :
    (∑ f : Samples F (K := K), (badRoots F f).card) =
      (GeometricPoints (infiniteFiberData (family F)) (Int.castRingHom K)).ncard := by
  classical
  let A := GeometricPoints (infiniteFiberData (family F)) (Int.castRingHom K)
  let e : (Σ f : Samples F (K := K), {r // r ∈ badRoots F f}) ≃ A :=
    (Equiv.subtypeProdEquivSigmaSubtype (fun f r ↦ r ∈ badRoots F f)).symm.trans
      ((packEquiv F).subtypeEquiv (fun p ↦ mem_badRoots F p.1 p.2))
  have he := Fintype.card_congr e
  simpa only [Fintype.card_sigma, Fintype.card_coe, Set.fintypeCard_eq_ncard] using he

/-- The mean bad-root bound before division by the coefficient sample count. -/
theorem sum_badRoots_le (hF : F.Balanced) :
    (∑ f : Samples F (K := K), (badRoots F f).card) ≤
      badConstant F * Fintype.card K ^ (coefficientCount F - 1) := by
  rw [sum_badRoots]
  simpa only [Nat.card_eq_fintype_card] using bad_count F hF K

end EmbeddingFamily
end Erdos571Lower
