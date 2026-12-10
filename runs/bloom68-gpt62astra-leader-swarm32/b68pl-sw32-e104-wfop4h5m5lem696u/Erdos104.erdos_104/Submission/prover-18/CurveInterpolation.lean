import Submission.FunctionHeight

/-! Riemann--Roch interpolation with a single joint pole budget for all coefficients. -/
namespace Erdos104.FunctionHeight
open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators
noncomputable section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)

/-- An algebraically closed constant field is the exact field of constants. -/
theorem exactConstants [IsAlgClosed k] : IsIntegrallyClosedIn k F :=
  TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp ((algebraicClosure k F).eq_bot_of_isAlgClosed_of_isAlgebraic)

include hF in
theorem rr_upper [IsAlgClosed k] {D : Divisor k F} (hD : 0 ≤ D) :
    (Divisor.dim D : ℤ) ≤ Divisor.degree D + 1 := by
  simpa only [posPart_eq_self.mpr hD] using
    Divisor.dim_le_degree_posPart_add_one hF exactConstants D

include hF in
theorem rr_lower (D : Divisor k F) :
    Divisor.degree D + 1 - (genus k F : ℤ) ≤ Divisor.dim D :=
  Divisor.degree_add_one_sub_genus_le_dim hF D

abbrev Box (a b : ℕ) := Fin (a+1) × Fin (b+1)

/-- Evaluate a rectangular coefficient array. -/
def boxEval {a b : ℕ} (c : Box a b → F) (x y : F) :=
  ∑ m, c m * x^(m.1 : ℕ) * y^(m.2 : ℕ)

/-- Every box evaluation obeys the same joint coefficient divisor bound. -/
theorem boxEval_bound {a b : ℕ} {D : Divisor k F} (hD : 0 ≤ D) (c : Box a b → F)
    (hc : ∀ m, poleDiv hF (c m) ≤ D) (x y : F) :
    poleDiv hF (boxEval c x y) ≤ D + a • poleDiv hF x + b • poleDiv hF y := by
  let E := D + a • poleDiv hF x + b • poleDiv hF y
  have hE : 0 ≤ E := add_nonneg (add_nonneg hD (nsmul_nonneg (poleDiv_nonneg hF x) _))
    (nsmul_nonneg (poleDiv_nonneg hF y) _)
  apply (mem_RR_iff hF hE).1
  apply (riemannRochSpace E).sum_mem
  intro m _
  apply (mem_RR_iff hF hE).2
  calc poleDiv hF (c m * x ^ (m.1 : ℕ) * y ^ (m.2 : ℕ))
       ≤ poleDiv hF (c m * x ^ (m.1 : ℕ)) + poleDiv hF (y ^ (m.2 : ℕ)) := poleDiv_mul_le hF _ _
     _ ≤ poleDiv hF (c m) + poleDiv hF (x ^ (m.1 : ℕ)) + poleDiv hF (y ^ (m.2 : ℕ)) :=
       add_le_add_left (poleDiv_mul_le hF _ _) _
     _ ≤ E := by
       rw [poleDiv_pow, poleDiv_pow]
       exact add_le_add (add_le_add (hc m)
         (nsmul_le_nsmul_left (poleDiv_nonneg hF _) (Nat.le_of_lt_succ m.1.isLt)))
         (nsmul_le_nsmul_left (poleDiv_nonneg hF _) (Nat.le_of_lt_succ m.2.isLt))

/-- Simultaneous bidegree interpolation, with explicit dimensions and a shared divisor on the
coefficients (no factor depending on the number of coefficients). The two coordinate vectors can
in particular be the functions and their derivatives. -/
theorem interpolate [IsAlgClosed k] {ι : Type*} [Fintype ι] (x y : ι → F)
    (a b : ℕ) (D : Divisor k F) (hD : 0 ≤ D)
    (hroom : (∑ i, (Divisor.degree D + (a : ℤ) * height hF (x i) + (b : ℤ) * height hF (y i) + 1))
      < ((a : ℤ)+1)*((b : ℤ)+1)*(Divisor.degree D + 1 - genus k F)) :
    ∃ c : Box a b → F, c ≠ 0 ∧ (∀ m, poleDiv hF (c m) ≤ D) ∧ ∀ i, boxEval c (x i) (y i) = 0 := by
  classical
  let E (i : ι) := D + a • poleDiv hF (x i) + b • poleDiv hF (y i)
  have hE (i : ι) : 0 ≤ E i := add_nonneg (add_nonneg hD (nsmul_nonneg (poleDiv_nonneg hF _) _))
    (nsmul_nonneg (poleDiv_nonneg hF _) _)
  let L : (Box a b → riemannRochSpace D) →ₗ[k] ((i : ι) → riemannRochSpace (E i)) := {
    toFun := fun c i => ⟨boxEval (fun m => (c m : F)) (x i) (y i), (mem_RR_iff hF (hE i)).mpr
      (boxEval_bound hF hD _ (fun m => (mem_RR_iff hF hD).mp (c m).2) _ _)⟩
    map_add' := fun c d => by ext i; simp [boxEval, add_mul, Finset.sum_add_distrib]
    map_smul' := fun r c => by ext i; simp [boxEval, Finset.smul_sum] }
  have hFinD := finiteDimensional_riemannRochSpace hF D
  have hFinE (i : ι) := finiteDimensional_riemannRochSpace hF (E i)
  have hupper (i : ι) : (Divisor.dim (E i) : ℤ) ≤
      Divisor.degree D + (a : ℤ) * height hF (x i) + (b : ℤ) * height hF (y i) + 1 := by
    simpa [E, height] using rr_upper hF (hE i)
  have hlower := mul_le_mul_of_nonneg_left (rr_lower hF D) (show 0 ≤ ((a : ℤ)+1)*((b : ℤ)+1) by positivity)
  have hlt := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hupper i).trans_lt (hroom.trans_le hlower)
  have hker : L.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [← Divisor.dim_def, Finset.sum_const, Finset.card_univ, Box, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast hlt
  obtain ⟨c, hc0, hne⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨fun m => (c m : F), fun hcon => hne ?_, fun m => (mem_RR_iff hF hD).mp (c m).2,
    fun i => congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hc0) i)⟩
  exact funext fun m => Subtype.ext (congrFun hcon m)

end
end Erdos104.FunctionHeight
