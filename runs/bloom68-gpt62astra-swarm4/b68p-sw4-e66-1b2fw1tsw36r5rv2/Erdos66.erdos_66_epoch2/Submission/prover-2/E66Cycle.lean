import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# Finite-field bounds for quadratic digit equations

On a set of points where every squared coordinate is affine-linear in the coordinates,
all polynomial functions are spanned by squarefree monomials. Over a finite field,
polynomial interpolation then bounds the number of points by `2 ^ Fintype.card I`.

* `ncard_sq_affine` and `ncard_le_of_sq_affine` are the generic bounds.
* `ncard_le_of_linearEquiv` and `ncard_le_of_matrix` allow a change of leading equations.
* `ncard_cycle` counts solutions on one permutation cycle. Multiplying all kernel rows
  forces a zero coordinate when `∏ b ≠ (-1)^length * ∏ a`; that zero propagates around
  the cycle. This works in every characteristic, even for Lean's totalized division.
* `ncard_finRotate`, `ncard_common` and `ncard_common_pairs` specialize to the standard
  cyclic order and the one-slot case.
-/

namespace E66Cycle

open scoped BigOperators

variable {I K : Type*} [Field K]

/-- The squarefree monomial indexed by `t`, evaluated on the points of `S`. -/
def squarefreeMonomial (S : Set (I → K)) (t : Finset I) : S → K :=
  ∏ i ∈ t, fun x : S ↦ x.val i

section AffineSquares

variable [Fintype I] [Fintype K]

/-- Finite-field point indicators interpolate even when only values on a subset are given. -/
private theorem exists_eval_on (S : Set (I → K)) (f : S → K) :
    ∃ p : MvPolynomial I K, ∀ x : S, MvPolynomial.eval x.val p = f x := by
  classical
  let g (x : I → K) : K := if h : x ∈ S then f ⟨x, h⟩ else 0
  have hg : g ∈ (MvPolynomial.restrictDegree I K (Fintype.card K - 1)).map
      (MvPolynomial.evalₗ K I) := by
    rw [MvPolynomial.map_restrict_dom_evalₗ]
    exact Submodule.mem_top
  obtain ⟨p, -, hp⟩ := Submodule.mem_map.mp hg
  exact ⟨p, fun x ↦ by simpa [g] using congrFun hp x.val⟩

/-- If each `x i ^ 2` is affine in `x` on `S`, squarefree monomials span `S → K`. -/
theorem squarefree_span_eq_top (S : Set (I → K)) (A : I → I → K) (c : I → K)
    (h : ∀ x ∈ S, ∀ i, x i ^ 2 = c i + ∑ j, A i j * x j) :
    Submodule.span K (Set.range (squarefreeMonomial S)) = ⊤ := by
  classical
  let z (i : I) (x : S) : K := x.val i
  let m := squarefreeMonomial S
  let V := Submodule.span K (Set.range m)
  have hm (t : Finset I) : m t ∈ V := Submodule.subset_span ⟨t, rfl⟩
  -- Reduce `m s * z i`: a repeated index gives terms with strictly smaller support
  -- before the final multiplication by a coordinate.
  have hgen (s : Finset I) (i : I) : m s * z i ∈ V := by
    induction s using Finset.strongInductionOn generalizing i with
    | _ s ih =>
      by_cases hi : i ∈ s
      · let t := s.erase i
        have he : m s * z i = c i • m t + ∑ j, A i j • (m t * z j) := by
          have hms : m s = m t * z i := (Finset.prod_erase_mul s z hi).symm
          rw [hms, mul_assoc, ← sq]
          funext x
          simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, z]
          rw [h x.val x.property i, mul_add, Finset.mul_sum]
          simp only [mul_comm, mul_left_comm]
        rw [he]
        exact V.add_mem (V.smul_mem _ (hm t)) (V.sum_mem fun j _ ↦
          V.smul_mem _ (ih t (Finset.erase_ssubset hi) j))
      · have he : m s * z i = m (insert i s) := by
          simp [m, squarefreeMonomial, z, hi, mul_comm]
        exact he ▸ hm _
  have hmul {g : S → K} (hg : g ∈ V) (i : I) : g * z i ∈ V := by
    induction hg using Submodule.span_induction with
    | mem f hf => obtain ⟨s, rfl⟩ := hf; exact hgen s i
    | zero => simpa only [zero_mul] using V.zero_mem
    | add f g _ _ hf hg => simpa only [add_mul] using V.add_mem hf hg
    | smul k f _ hf => simpa only [smul_mul_assoc] using V.smul_mem k hf
  have hpoly (p : MvPolynomial I K) : (fun x : S ↦ MvPolynomial.eval x.val p) ∈ V := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simpa [m, squarefreeMonomial, Pi.smul_def, Pi.one_def] using V.smul_mem a (hm ∅)
    | add p q hp hq => simpa [Pi.add_def] using V.add_mem hp hq
    | mul_X p i hp => simpa [Pi.mul_def, z] using hmul hp i
  apply top_unique
  intro f _
  obtain ⟨p, hp⟩ := exists_eval_on S f
  exact funext hp ▸ hpoly p

/-- Per-set form: it suffices that the affine square relations hold for points of `S`. -/
theorem ncard_le_of_sq_affine (S : Set (I → K)) (A : I → I → K) (c : I → K)
    (h : ∀ x ∈ S, ∀ i, x i ^ 2 = c i + ∑ j, A i j * x j) :
    S.ncard ≤ 2 ^ Fintype.card I := by
  classical
  simpa only [Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard,
    Fintype.card_finset] using finrank_le_of_span_eq_top (squarefree_span_eq_top S A c h)

/-- The full solution set of a system `x i ^ 2 = c i + ∑ j, A i j * x j`. -/
theorem ncard_sq_affine (A : I → I → K) (c : I → K) :
    {x : I → K | ∀ i, x i ^ 2 = c i + ∑ j, A i j * x j}.ncard ≤ 2 ^ Fintype.card I :=
  ncard_le_of_sq_affine _ A c fun _ hx ↦ hx

end AffineSquares

section LeadingMap

variable [Fintype I] [Fintype K]

/-- A linear equivalence on the vector of squares does not affect the bound. -/
theorem ncard_le_of_linearEquiv (S : Set (I → K)) (B : (I → K) ≃ₗ[K] (I → K))
    (A : (I → K) →ₗ[K] (I → K)) (c : I → K)
    (h : ∀ x ∈ S, B (fun i ↦ x i ^ 2) = c + A x) : S.ncard ≤ 2 ^ Fintype.card I := by
  classical
  let L := B.symm.toLinearMap.comp A
  apply ncard_le_of_sq_affine S L.toMatrix' (B.symm c)
  intro x hx i
  change x i ^ 2 = B.symm c i + L.toMatrix'.mulVec x i
  rw [LinearMap.toMatrix'_mulVec]
  have he : (fun j ↦ x j ^ 2) = B.symm c + L x := by
    simpa [L] using congrArg B.symm (h x hx)
  exact congrFun he i

/-- Matrix form, for any square leading matrix `B` with nonzero determinant. -/
theorem ncard_le_of_matrix [DecidableEq I] (S : Set (I → K)) (B A : Matrix I I K)
    (c : I → K) (hB : B.det ≠ 0)
    (h : ∀ x ∈ S, B.mulVec (fun i ↦ x i ^ 2) = c + A.mulVec x) :
    S.ncard ≤ 2 ^ Fintype.card I :=
  ncard_le_of_linearEquiv S (LinearEquiv.ofInjectiveEndo B.mulVecLin
    (Matrix.mulVec_injective_of_det_ne_zero hB)) A.mulVecLin c h

end LeadingMap

section Cycle

/-- A diagonal plus a weighted permutation, with the weight `v` indexed at the *next* slot. -/
def cycleLeading (σ : Equiv.Perm I) (u v : I → K) : (I → K) →ₗ[K] (I → K) :=
  LinearMap.pi fun i ↦ u i • LinearMap.proj i + v (σ i) • LinearMap.proj (σ i)

/-- Coordinate formula for the cyclic leading map. -/
@[simp] theorem cycleLeading_apply (σ : Equiv.Perm I) (u v z : I → K) (i : I) :
    cycleLeading σ u v z i = u i * z i + v (σ i) * z (σ i) := rfl

variable [Fintype I]

/-- On a single cycle the two products, with the indicated sign, control invertibility.
No pointwise nonzero assumption on the weights is needed. -/
theorem cycleLeading_injective (σ : Equiv.Perm I) (u v : I → K) (hσ : σ.IsCycleOn Set.univ)
    (hdet : (∏ i, v i) ≠ (-1 : K) ^ Fintype.card I * ∏ i, u i) :
    Function.Injective (cycleLeading σ u v) := by
  classical
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro z hz
  have row (i : I) : u i * z i + v (σ i) * z (σ i) = 0 := congrFun hz i
  have hp : (∏ i, v i) * (∏ i, z i) = ((-1 : K) ^ Fintype.card I * ∏ i, u i) * ∏ i, z i := calc
    _ = ∏ i, v (σ i) * z (σ i) := by
      rw [Equiv.prod_comp σ (fun j ↦ v j * z j), Finset.prod_mul_distrib]
    _ = ∏ i, -(u i * z i) := Finset.prod_congr rfl fun i _ ↦ eq_neg_of_add_eq_zero_right (row i)
    _ = _ := by rw [Finset.prod_neg, Finset.prod_mul_distrib, Finset.card_univ, mul_assoc]
  have hzprod : ∏ i, z i = 0 := by
    by_contra hn
    exact hdet (mul_right_cancel₀ hn hp)
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hzprod
  -- One zero propagates around the cycle, forward or backward according to which
  -- weight product is nonzero.
  have propagate (τ : Equiv.Perm I) (hτ : τ.IsCycleOn Set.univ)
      (step : ∀ i, z i = 0 → z (τ i) = 0) : z = 0 := by
    funext l
    obtain ⟨n, rfl⟩ := hτ.exists_pow_eq' Set.finite_univ (Set.mem_univ j) (Set.mem_univ l)
    exact Set.MapsTo.perm_pow (s := {i | z i = 0}) (fun i hi ↦ step i hi) n hj
  by_cases hv : ∏ i, v i = 0
  · have hu : ∏ i, u i ≠ 0 := fun hu ↦ hdet (by rw [hu, hv, mul_zero])
    apply propagate σ⁻¹ hσ.inv
    intro l hl
    have hr := row (σ.symm l)
    simp only [Equiv.apply_symm_apply, hl, mul_zero, add_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left (Finset.prod_ne_zero_iff.mp hu _ (Finset.mem_univ _))
  · apply propagate σ hσ
    intro l hl
    have hr := row l
    rw [hl, mul_zero, zero_add] at hr
    exact (mul_eq_zero.mp hr).resolve_left (Finset.prod_ne_zero_iff.mp hv _ (Finset.mem_univ _))

variable [Fintype K]

/-- Per-set cycle bound for the permuted parabola equations. The sign in `hdet`
requires different products for even length, and nonopposite products for odd length. -/
theorem ncard_le_of_cycle (S : Set (I → K)) (σ : Equiv.Perm I) (a b X Y : I → K)
    (hσ : σ.IsCycleOn Set.univ)
    (hdet : (∏ i, b i) ≠ (-1 : K) ^ Fintype.card I * ∏ i, a i)
    (h : ∀ x ∈ S, ∀ i, x i ^ 2 / a i + (X (σ i) - x (σ i)) ^ 2 / b (σ i) = Y i) :
    S.ncard ≤ 2 ^ Fintype.card I := by
  let B := cycleLeading σ (fun i ↦ (a i)⁻¹) (fun i ↦ (b i)⁻¹)
  have hB : Function.Injective B := by
    apply cycleLeading_injective _ _ _ hσ
    intro he
    apply hdet
    simpa only [Finset.prod_inv_distrib, mul_inv, inv_inv, ← inv_pow, inv_neg_one] using
      congrArg (fun k : K ↦ k⁻¹) he
  let A : (I → K) →ₗ[K] (I → K) :=
    LinearMap.pi fun i ↦ (2 * X (σ i) / b (σ i)) • LinearMap.proj (σ i)
  apply ncard_le_of_linearEquiv S (LinearEquiv.ofInjectiveEndo B hB) A
    (fun i ↦ Y i - X (σ i) ^ 2 / b (σ i))
  intro x hx
  funext i
  change (a i)⁻¹ * x i ^ 2 + (b (σ i))⁻¹ * x (σ i) ^ 2 =
    Y i - X (σ i) ^ 2 / b (σ i) + (2 * X (σ i) / b (σ i)) * x (σ i)
  rw [← h x hx i]
  simp only [div_eq_mul_inv]
  ring

/-- The full solution set on one cycle of length `k` has cardinality at most `2 ^ k`. -/
theorem ncard_cycle (σ : Equiv.Perm I) (a b X Y : I → K) (hσ : σ.IsCycleOn Set.univ)
    (hdet : (∏ i, b i) ≠ (-1 : K) ^ Fintype.card I * ∏ i, a i) :
    {x : I → K | ∀ i, x i ^ 2 / a i + (X (σ i) - x (σ i)) ^ 2 / b (σ i) = Y i}.ncard ≤
      2 ^ Fintype.card I := ncard_le_of_cycle _ σ a b X Y hσ hdet fun _ hx ↦ hx

/-- Concrete cyclic order on `Fin k`: `finRotate k` is the successor with wraparound. -/
theorem ncard_finRotate (k : ℕ) (a b X Y : Fin k → K)
    (hdet : (∏ i, b i) ≠ (-1 : K) ^ k * ∏ i, a i) :
    {x : Fin k → K | ∀ i, x i ^ 2 / a i + (X (finRotate k i) - x (finRotate k i)) ^ 2 /
      b (finRotate k i) = Y i}.ncard ≤ 2 ^ k := by
  have hc : (finRotate k).IsCycleOn Set.univ := by
    match k with
    | 0 | 1 => exact Equiv.Perm.isCycleOn_of_subsingleton _ _
    | n + 2 => simpa using (isCycle_finRotate (n := n)).isCycleOn
  simpa using ncard_cycle (finRotate k) a b X Y hc (by simpa using hdet)

end Cycle

section OneField

variable [Fintype K]

/-- For one common field slot, the two parabolas have at most two compatible first inputs.
Equivalently this is the length-one cycle, whose nondegeneracy condition is `a + b ≠ 0`. -/
theorem ncard_common (a b X Y : K) (hab : a + b ≠ 0) :
    {x : K | x ^ 2 / a + (X - x) ^ 2 / b = Y}.ncard ≤ 2 := by
  classical
  have hba : b ≠ -a := fun he ↦ hab (by rw [he, add_neg_cancel])
  have hc := ncard_cycle (1 : Equiv.Perm Unit) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ X)
    (fun _ ↦ Y) (Equiv.Perm.isCycleOn_of_subsingleton _ _) (by simpa using hba)
  calc
    _ ≤ {x : Unit → K | ∀ i, x i ^ 2 / a + (X - x i) ^ 2 / b = Y}.ncard :=
      Set.ncard_le_ncard_of_injOn (fun x _ ↦ x) (fun _ hx _ ↦ hx) (fun _ _ _ _ he ↦ congrFun he ())
    _ ≤ 2 := by simpa using hc

/-- The same one-field bound counts *ordered pairs*: the sum fixes the partner uniquely. -/
theorem ncard_common_pairs (a b X Y : K) (hab : a + b ≠ 0) :
    {p : K × K | p.1 + p.2 = X ∧ p.1 ^ 2 / a + p.2 ^ 2 / b = Y}.ncard ≤ 2 := by
  refine (Set.ncard_le_ncard_of_injOn Prod.fst (t := {x : K | x ^ 2 / a + (X - x) ^ 2 / b = Y})
    ?_ ?_).trans (ncard_common a b X Y hab)
  · rintro ⟨x, y⟩ ⟨rfl, hy⟩
    simpa using hy
  · rintro ⟨x, y⟩ ⟨hxy, _⟩ ⟨x', y'⟩ ⟨hxy', _⟩ (rfl : x = x')
    exact Prod.ext rfl (add_left_cancel (hxy.trans hxy'.symm))

/-- Inverting a single nonzero-denominator parabola gives at most two possible inputs. -/
theorem ncard_parabola_fiber (a Y : K) (ha : a ≠ 0) : {x : K | x ^ 2 / a = Y}.ncard ≤ 2 := by
  simpa using ncard_common a 0 0 Y (by simpa using ha)

omit [Fintype K] in
/-- For opposite slopes the common-slot quadratic becomes linear. If `2 * X ≠ 0`
there is exactly one solution, rather than just a cardinality bound. -/
theorem existsUnique_common_opposite (a X Y : K) (ha : a ≠ 0) (hX : 2 * X ≠ 0) :
    ∃! x : K, x ^ 2 / a + (X - x) ^ 2 / (-a) = Y := by
  have hlin (x : K) : x ^ 2 / a + (X - x) ^ 2 / (-a) = Y ↔ x * (2 * X) = a * Y + X ^ 2 := by
    rw [div_neg, ← sub_eq_add_neg, ← sub_div, div_eq_iff ha]
    constructor <;> intro h <;> linear_combination h
  refine ⟨(a * Y + X ^ 2) / (2 * X), (hlin _).mpr (div_mul_cancel₀ _ hX), ?_⟩
  exact fun x hx ↦ (eq_div_iff hX).mpr ((hlin x).mp hx)

end OneField

/-! ## Axiom audit

These commands cover the declarations above, including the interpolation helper.
-/

#print axioms squarefreeMonomial
#print axioms exists_eval_on
#print axioms squarefree_span_eq_top
#print axioms ncard_le_of_sq_affine
#print axioms ncard_sq_affine
#print axioms ncard_le_of_linearEquiv
#print axioms ncard_le_of_matrix
#print axioms cycleLeading
#print axioms cycleLeading_apply
#print axioms cycleLeading_injective
#print axioms ncard_le_of_cycle
#print axioms ncard_cycle
#print axioms ncard_finRotate
#print axioms ncard_common
#print axioms ncard_common_pairs
#print axioms ncard_parabola_fiber
#print axioms existsUnique_common_opposite

end E66Cycle
