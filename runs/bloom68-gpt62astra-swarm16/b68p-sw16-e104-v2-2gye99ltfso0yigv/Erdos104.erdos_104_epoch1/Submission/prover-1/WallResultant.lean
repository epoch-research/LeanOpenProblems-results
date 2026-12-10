import Submission.RootStrands
import Mathlib
noncomputable section
open Polynomial Finset
open scoped Polynomial BigOperators
namespace WallResultant
def Width (p : Polynomial (Polynomial ℝ)) (w : ℕ) := ∀ i, (p.coeff i).natDegree ≤ w
theorem natDegree_det_le {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R[X]) (b : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ b) :
    M.det.natDegree ≤ Fintype.card ι * b := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro s _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (M (s i) i).natDegree ≤ ∑ _i : ι, b := sum_le_sum fun _ _ => hM _ _
       _ = _ := by simp
theorem natDegree_resultant_le (p q : Polynomial (Polynomial ℝ)) {w : ℕ} (m n : ℕ)
    (hp : Width p w) (hq : Width q w) : (p.resultant q m n).natDegree ≤ (m+n)*w := by
  apply (natDegree_det_le _ w ?_).trans_eq (by simp)
  intro i j
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
  all_goals split <;> first | exact hp _ | exact hq _ | simp
private lemma width_derivative {p : Polynomial (Polynomial ℝ)} {w : ℕ} (hw : Width p w) :
    Width p.derivative w := by
  intro j; rw [coeff_derivative, ← Nat.cast_succ]
  exact natDegree_mul_le.trans (by simpa only [natDegree_natCast, add_zero] using hw (j+1))
def badPoly (p : Polynomial (Polynomial ℝ)) : ℝ[X] := p.leadingCoeff * p.resultant p.derivative
private lemma ne_resultant {p : Polynomial (Polynomial ℝ)} (hp : Irreducible p) (hy : p.natDegree ≠ 0) :
    p.resultant p.derivative ≠ 0 := by
  let F := algebraMap (Polynomial ℝ) (RatFunc ℝ)
  have hf : Function.Injective F := IsFractionRing.injective _ _
  have hir := ((hp.isPrimitive hy).irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℝ)).mp hp
  have hsep := hir.separable
  have hr : (p.map F).resultant (p.map F).derivative ≠ 0 :=
    fun h => (resultant_eq_zero_iff.mp h).2 hsep
  intro h
  apply hr
  change (p.map F).resultant (derivative (p.map F)) (p.map F).natDegree (derivative (p.map F)).natDegree = 0
  rw [Polynomial.derivative_map p F]
  rw [natDegree_map_eq_of_injective hf p, natDegree_map_eq_of_injective hf p.derivative]
  exact (resultant_map_map p p.derivative _ _ F).trans (by rw [h, map_zero])
theorem badPoly_ne {p : Polynomial (Polynomial ℝ)} (hp : Irreducible p) (hy : p.natDegree ≠ 0) : badPoly p ≠ 0 :=
  mul_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero) (ne_resultant hp hy)
theorem degree_badPoly {p : Polynomial (Polynomial ℝ)} {w : ℕ} (hw : Width p w) :
    (badPoly p).natDegree ≤ w + (p.natDegree+p.natDegree)*w := by
  refine (natDegree_mul_le ..).trans (add_le_add (hw _) ?_)
  exact (natDegree_resultant_le _ _ _ _ hw (width_derivative hw)).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) _))
theorem exists_bad_fibers (p : Polynomial (Polynomial ℝ)) {w : ℕ} (hp : Irreducible p)
    (hy : p.natDegree ≠ 0) (hw : Width p w) : ∃ S : Finset ℝ,
    S.card ≤ w+(p.natDegree+p.natDegree)*w ∧
    ∀ t ∉ S, (RootStrands.fiber p t).natDegree = p.natDegree ∧ (RootStrands.fiber p t).Separable := by
  classical
  let s := (badPoly p).roots.toFinset
  have hn := badPoly_ne hp hy
  refine ⟨s, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree_badPoly hw)), ?_⟩
  intro t ht
  have hb : (badPoly p).eval t ≠ 0 := fun hz => ht (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz))
  rw [badPoly, eval_mul, mul_ne_zero_iff] at hb
  let φ := evalRingHom t
  have he : (p.map φ).natDegree = p.natDegree := natDegree_map_eq_iff.mpr (Or.inl hb.1)
  refine ⟨he, RootStrands.separable_of_resultant_derivative_ne_zero ?_ ?_⟩
  · intro h; change p.map φ = 0 at h; rw [h, natDegree_zero] at he; exact hy he.symm
  · change (p.map φ).resultant (derivative (p.map φ)) (p.map φ).natDegree (derivative (p.map φ)).natDegree ≠ 0
    have hder : (derivative (p.map φ)).natDegree = p.derivative.natDegree := by
      rw [natDegree_derivative, he, natDegree_derivative]
    rw [hder, he, Polynomial.derivative_map p φ, resultant_map_map]
    exact hb.2
end WallResultant
