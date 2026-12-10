import Mathlib
/-!
# Polynomial forcing on codimension-one subspaces

A nonzero function which has degree at most `D` on every affine line can vanish
identically on at most `D` different linear hyperplanes.  We use a transverse
line which meets all the hyperplanes at distinct parameter values.
-/
noncomputable section
open scoped Polynomial
namespace Erdos1083.PacketForcing

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- The only aspect of polynomial degree needed for the plane factor argument. -/
def LineDegreeLE (D : ℕ) (f : E → K) : Prop :=
  ∀ x v : E, ∃ p : Polynomial K, p.natDegree ≤ D ∧ ∀ t : K, p.eval t = f (x + t • v)

theorem LineDegreeLE.comp {D : ℕ} {f : F → K} (hf : LineDegreeLE D f)
    (L : E →ₗ[K] F) : LineDegreeLE D (f ∘ L) := by
  intro x v
  obtain ⟨p, hp, h⟩ := hf (L x) (L v)
  exact ⟨p, hp, fun t => by simpa using h t⟩

theorem LineDegreeLE.eval {σ : Type*} (p : MvPolynomial σ K) :
    LineDegreeLE p.totalDegree (fun x => MvPolynomial.eval x p) := by
  classical
  intro x v
  let L (i : σ) : Polynomial K := Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X
  refine ⟨MvPolynomial.eval₂ Polynomial.C L p, ?_, ?_⟩
  · have hL (i : σ) : (L i).natDegree ≤ 1 := by
      dsimp [L]
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    rw [MvPolynomial.eval₂_eq]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a ha
    calc
      _ ≤ (Polynomial.C (p.coeff a)).natDegree + (∏ i ∈ a.support, L i ^ a i).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ ∑ i ∈ a.support, a i := by
        simp only [Polynomial.natDegree_C, zero_add]
        refine (Polynomial.natDegree_prod_le ..).trans <| Finset.sum_le_sum fun i hi => ?_
        simpa using (Polynomial.natDegree_pow_le (p := L i) (n := a i)).trans
          (Nat.mul_le_mul_left _ (hL i))
      _ ≤ _ := MvPolynomial.le_totalDegree ha
  · intro t
    change Polynomial.eval t _ = MvPolynomial.eval (x + t • v) p
    rw [MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, L, mul_comm]

/-- Finite many different linear functionals can be simultaneously distinguished by evaluation. -/
theorem exists_injective_eval [Infinite K] {ι : Type*} [Finite ι]
    (s : ι → E →ₗ[K] K) (h : Function.Injective s) :
    ∃ w : E, Function.Injective (fun i => s i w) := by
  classical
  let J := {z : ι × ι // z.1 ≠ z.2}
  let t (j : J) := s j.1.1 - s j.1.2
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun j : J => (t j).ker)
    (fun j htop => j.2 (h (sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop))))
  refine ⟨w, fun i j hij => ?_⟩
  by_contra hne
  apply hw ⟨(i,j), hne⟩
  exact sub_eq_zero.mpr hij

/-- Bound on the number of distinct linear hyperplanes on which a polynomial function vanishes. -/
theorem hyperplane_card_le [Infinite K] {ι : Type*} [Fintype ι] {D : ℕ}
    (f : E → K) (hd : LineDegreeLE D f) (h₀ : ∃ x, f x ≠ 0)
    (ℓ : ι → E →ₗ[K] K) (hker : Function.Injective (fun i => (ℓ i).ker))
    (hvan : ∀ i x, ℓ i x = 0 → f x = 0) : Fintype.card ι ≤ D := by
  classical
  obtain ⟨x, hx⟩ := h₀
  have ha (i : ι) : ℓ i x ≠ 0 := fun h => hx (hvan i x h)
  let s (i : ι) : E →ₗ[K] K := (ℓ i x)⁻¹ • ℓ i
  have hs (i : ι) : s i x = 1 := by simp [s, ha i]
  have hsker (i : ι) : (s i).ker = (ℓ i).ker := LinearMap.ker_smul _ _ (inv_ne_zero (ha i))
  let so (i : Option ι) : E →ₗ[K] K := i.elim 0 s
  have hso : Function.Injective so := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => simpa [so, hs] using congrArg (fun g : E →ₗ[K] K => g x) hij
    | some i =>
      cases j with
      | none => simpa [so, hs] using congrArg (fun g : E →ₗ[K] K => g x) hij
      | some j =>
        exact congrArg some (hker (by simpa [← hsker, so] using congrArg LinearMap.ker hij))
  obtain ⟨v, hv⟩ := exists_injective_eval so hso
  have hvinj : Function.Injective (fun i => s i v) := by
    intro i j h
    exact Option.some.inj (hv (a₁ := some i) (a₂ := some j) h)
  have hvne (i : ι) : s i v ≠ 0 := fun h => Option.some_ne_none i (hv (a₁ := some i) (a₂ := none) h)
  obtain ⟨p, hp, hev⟩ := hd x v
  have hpne : p ≠ 0 := by
    intro h
    have he := hev 0
    simp [h] at he
    exact hx he.symm
  let τ (i : ι) := -(s i v)⁻¹
  have hτ (i : ι) : ℓ i (x + τ i • v) = 0 := by
    have h : s i (x + τ i • v) = 0 := by simp [τ, hs, hvne]
    simpa [s, ha] using h
  have hr (i : ι) : τ i ∈ p.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hpne).mpr
    change p.eval _ = 0
    rw [hev, hvan i _ (hτ i)]
  calc
    Fintype.card ι = Finset.univ.card := rfl
    _ ≤ p.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn τ (fun i hi => hr i)
      intro i hi j hj h
      exact hvinj (by simpa [τ] using h)
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' _
    _ ≤ D := hp

end Erdos1083.PacketForcing
