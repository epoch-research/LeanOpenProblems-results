import Submission.FF.FFAtlas

/-!
# The unweighted height on a function field

`height k f` counts poles with multiplicity. Its local summand `(-P.ord f).toNat`
represents `max 0 (-P.ord f)` as a natural number. In TauCeti `P.ord 0 = 0`, so this
also sets the height of zero to zero.

Over algebraically closed constants every place has degree one, so the product formula
identifies this height with the sum of the positive orders, without residue-degree weights.
In characteristic zero, a nonzero derivation raises height to at most twice the input
height plus the total pole weight of its velocities on a family of uniformizers.
-/

namespace Erdos104.FFHeight

open TauCeti

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- The normalized, unweighted height: the sum of the pole multiplicities. -/
noncomputable def height (f : K) : ℕ :=
  ∑ᶠ P : Place k K, (-P.ord f).toNat

/-- On a function field the family summed by `height` really has finite support. -/
theorem finite_poleOrder (hK : IsFunctionField k K) (f : K) :
    Function.HasFiniteSupport (fun P : Place k K => (-P.ord f).toNat) := by
  have hv : Function.HasFiniteSupport (fun P : Place k K => P.ord f) :=
    Place.finite_setOf_ord_ne_zero hK f
  exact hv.fun_comp (g := fun z : ℤ => (-z).toNat) (by simp)

theorem finite_zeroOrder (hK : IsFunctionField k K) (f : K) :
    Function.HasFiniteSupport (fun P : Place k K => (P.ord f).toNat) := by
  have hv : Function.HasFiniteSupport (fun P : Place k K => P.ord f) :=
    Place.finite_setOf_ord_ne_zero hK f
  exact hv.fun_comp (g := Int.toNat) rfl

/-- A finite set in the height sum need only contain the poles. -/
theorem height_eq_sum_neg (f : K) {S : Finset (Place k K)}
    (hS : ∀ P : Place k K, P.ord f < 0 → P ∈ S) :
    height k f = ∑ P ∈ S, (-P.ord f).toNat := by
  apply finsum_eq_finsetSum_of_support_subset
  apply Function.support_subset_iff.mpr
  intro P hP
  exact hS P (by omega)

/-- Height as a sum of integer negative parts on any finite set containing the poles. -/
theorem int_height_eq_sum_neg (f : K) {S : Finset (Place k K)}
    (hS : ∀ P : Place k K, P.ord f < 0 → P ∈ S) :
    (height k f : ℤ) = ∑ P ∈ S, max 0 (-P.ord f) := by
  rw [height_eq_sum_neg f hS, Nat.cast_sum]
  exact Finset.sum_congr rfl fun P _ => (Int.ofNat_toNat _).trans (max_comm _ _)

/-- The unweighted product formula, including the totalized zero input. -/
theorem finsum_ord_eq_zero [IsAlgClosed k] (hK : IsFunctionField k K) (f : K) :
    ∑ᶠ P : Place k K, P.ord f = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  let z := Units.mk0 f hf
  let A := Divisor.principal hK z
  calc
    ∑ᶠ P : Place k K, P.ord f = ∑ P ∈ A.support, P.ord f := by
      apply finsum_eq_finsetSum_of_support_subset
      exact fun P hP => (Divisor.mem_support_principal_iff hK (z := z)).mpr hP
    _ = Divisor.degree A := by
      rw [Divisor.degree_apply_of_isAlgClosed hK]
      exact Finset.sum_congr rfl fun P _ => (Divisor.coeff_principal hK z P).symm
    _ = 0 := Divisor.degree_principal hK z

/-- Finite-set form of the unweighted product formula. -/
theorem sum_ord_eq_zero [IsAlgClosed k] (hK : IsFunctionField k K) (f : K)
    {S : Finset (Place k K)} (hS : ∀ P : Place k K, P.ord f ≠ 0 → P ∈ S) :
    ∑ P ∈ S, P.ord f = 0 := by
  rw [← finsum_eq_finsetSum_of_support_subset _ (Function.support_subset_iff.mpr hS)]
  exact finsum_ord_eq_zero hK f

private theorem intCast_finsum {ι : Type*} {u : ι → ℕ} (hu : Function.HasFiniteSupport u) :
    ((∑ᶠ i, u i : ℕ) : ℤ) = ∑ᶠ i, (u i : ℤ) :=
  (Nat.castAddMonoidHom ℤ).map_finsum hu

/-- Zeros counted with multiplicity have the same total as poles. -/
theorem height_eq_finsum_pos [IsAlgClosed k] (hK : IsFunctionField k K) (f : K) :
    height k f = ∑ᶠ P : Place k K, (P.ord f).toNat := by
  have hp := finite_zeroOrder hK f
  have hn := finite_poleOrder hK f
  apply Int.ofNat_inj.mp
  unfold height
  rw [intCast_finsum hn, intCast_finsum hp]
  symm
  apply sub_eq_zero.mp
  rw [← finsum_sub_distrib (hp.fun_comp (g := fun n : ℕ => (n : ℤ)) rfl)
    (hn.fun_comp (g := fun n : ℕ => (n : ℤ)) rfl)]
  simpa only [Int.toNat_sub_toNat_neg] using finsum_ord_eq_zero hK f

/-- A finite set in the zero-counting height sum need only contain the zeros. -/
theorem height_eq_sum_pos [IsAlgClosed k] (hK : IsFunctionField k K) (f : K)
    {S : Finset (Place k K)} (hS : ∀ P : Place k K, 0 < P.ord f → P ∈ S) :
    height k f = ∑ P ∈ S, (P.ord f).toNat := by
  rw [height_eq_finsum_pos hK]
  apply finsum_eq_finsetSum_of_support_subset
  apply Function.support_subset_iff.mpr
  intro P hP
  exact hS P (by omega)

/-- Height as a sum of integer positive parts on any finite set containing the zeros. -/
theorem int_height_eq_sum_pos [IsAlgClosed k] (hK : IsFunctionField k K) (f : K)
    {S : Finset (Place k K)} (hS : ∀ P : Place k K, 0 < P.ord f → P ∈ S) :
    (height k f : ℤ) = ∑ P ∈ S, max 0 (P.ord f) := by
  rw [height_eq_sum_pos hK f hS, Nat.cast_sum]
  exact Finset.sum_congr rfl fun P _ => (Int.ofNat_toNat _).trans (max_comm _ _)

@[simp] theorem height_zero : height k (0 : K) = 0 := by simp [height]

@[simp] theorem height_one : height k (1 : K) = 0 := by simp [height]

@[simp] theorem height_const (c : k) : height k (algebraMap k K c) = 0 := by
  simp [height]

@[simp] theorem height_neg (f : K) : height k (-f) = height k f := by simp [height]

@[simp] theorem height_inv [IsAlgClosed k] (hK : IsFunctionField k K) (f : K) :
    height k f⁻¹ = height k f := by
  rw [height_eq_finsum_pos hK f]
  simp only [height, Place.ord_inv, neg_neg]

private theorem height_le_add_of_local (hK : IsFunctionField k K) {x f g : K}
    (H : ∀ P : Place k K, (-P.ord x).toNat ≤ (-P.ord f).toNat + (-P.ord g).toNat) :
    height k x ≤ height k f + height k g := by
  have hf := finite_poleOrder hK f
  have hg := finite_poleOrder hK g
  unfold height
  rw [← finsum_add_distrib hf hg]
  exact finsum_le_finsum' (finite_poleOrder hK x) (hf.fun_add hg) H

theorem height_add_le (hK : IsFunctionField k K) (f g : K) :
    height k (f + g) ≤ height k f + height k g := by
  apply height_le_add_of_local hK
  intro P
  by_cases h : f + g = 0
  · simp [h]
  have := P.min_ord_le_ord_add h
  omega

theorem height_sub_le (hK : IsFunctionField k K) (f g : K) :
    height k (f - g) ≤ height k f + height k g := by
  simpa only [sub_eq_add_neg, height_neg] using height_add_le hK f (-g)

theorem height_mul_le (hK : IsFunctionField k K) (f g : K) :
    height k (f * g) ≤ height k f + height k g := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  apply height_le_add_of_local hK
  intro P
  rw [P.ord_mul hf hg]
  omega

theorem height_div_le [IsAlgClosed k] (hK : IsFunctionField k K) (f g : K) :
    height k (f / g) ≤ height k f + height k g := by
  simpa only [div_eq_mul_inv, height_inv hK] using height_mul_le hK f g⁻¹

@[simp] theorem height_pow (f : K) (n : ℕ) : height k (f ^ n) = n * height k f := by
  unfold height
  rw [mul_finsum]
  apply finsum_congr
  intro P
  rw [P.ord_pow, ← mul_neg]
  rcases le_or_gt 0 (-P.ord f) with h | h
  · rw [Int.toNat_mul (Int.natCast_nonneg n) h, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) h.le),
      Int.toNat_of_nonpos h.le, mul_zero]

section Derivations

variable [IsAlgClosed k] [CharZero k]

/-- At a pole of `f`, differentiating in the uniformizer clock costs one extra order,
which is at most the original pole multiplicity. At an integral input the normalized
derivative is integral. In either case only the pole of `D π` needs an extra allowance. -/
theorem poleOrder_deriv_le (hK : IsFunctionField k K) (P : Place k K) {π : K}
    (hπ : P.ord π = 1) (D : Derivation k K K) (hD : D ≠ 0) (f : K) :
    (-P.ord (D f)).toNat ≤ 2 * (-P.ord f).toNat + (-P.ord (D π)).toNat := by
  by_cases hz : D f = 0
  · simp [hz]
  by_cases hp : P.ord f < 0
  · have := (FFAtlas.ord_deriv hK P hπ D hD hp.ne).2
    omega
  · have hi := P.mem_integers_iff_ord_nonneg.mp (FFAtlas.normalized_regular hK P hπ D hD
        (P.mem_integers_iff_ord_nonneg.mpr (le_of_not_gt hp)))
    have hdπ := FFAtlas.deriv_uniformizer_ne_zero hK P hπ D hD
    rw [P.ord_mul (inv_ne_zero hdπ) hz, P.ord_inv] at hi
    omega

/-- The pole multiplicities of the clock velocities form a finitely supported family;
the uniformizer can be chosen independently at each place. -/
theorem finite_clockPoleOrder (hK : IsFunctionField k K) (D : Derivation k K K) (hD : D ≠ 0)
    {π : Place k K → K} (hπ : ∀ P : Place k K, P.ord (π P) = 1) :
    Function.HasFiniteSupport (fun P : Place k K => (-P.ord (D (π P))).toNat) := by
  refine (FFAtlas.finite_clock_defect hK D hD).subset ?_
  intro P hP
  refine ⟨π P, hπ P, fun h => hP ?_⟩
  simp [h]

/-- Global derivative estimate with an explicit constant for any choice of local clocks. -/
theorem height_deriv_le (hK : IsFunctionField k K) (D : Derivation k K K) (hD : D ≠ 0)
    {π : Place k K → K} (hπ : ∀ P : Place k K, P.ord (π P) = 1) (f : K) :
    height k (D f) ≤ 2 * height k f + ∑ᶠ P : Place k K, (-P.ord (D (π P))).toNat := by
  have hp := finite_poleOrder hK f
  have h₂ := hp.fun_comp (g := fun n : ℕ => 2 * n) (by simp)
  have hc := finite_clockPoleOrder hK D hD hπ
  unfold height
  rw [mul_finsum, ← finsum_add_distrib h₂ hc]
  exact finsum_le_finsum' (finite_poleOrder hK (D f)) (h₂.fun_add hc)
    (fun P => poleOrder_deriv_le hK P (hπ P) D hD f)

/-- A single additive constant works for this derivation on every element of `K`. -/
theorem exists_height_deriv_le (hK : IsFunctionField k K) (D : Derivation k K K) (hD : D ≠ 0) :
    ∃ C : ℕ, ∀ f : K, height k (D f) ≤ 2 * height k f + C := by
  let π (P : Place k K) := (P.exists_ne_zero_ord_eq 1).choose
  have hπ (P : Place k K) : P.ord (π P) = 1 := (P.exists_ne_zero_ord_eq 1).choose_spec.2
  exact ⟨_, height_deriv_le hK D hD hπ⟩

end Derivations

end Erdos104.FFHeight
