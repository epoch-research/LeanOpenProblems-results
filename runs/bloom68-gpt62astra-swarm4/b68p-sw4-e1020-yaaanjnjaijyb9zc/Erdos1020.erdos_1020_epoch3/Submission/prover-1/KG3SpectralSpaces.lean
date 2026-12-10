import Submission.KG3SpectralCounts

/-! # The Johnson filtration and its orthogonal layers

`space n r j` is spanned by the incidence monomials of degree at most `j`.
Inclusion-exclusion gives a scalar action modulo the preceding space.
Symmetry then turns this triangular action into exact eigenvectors on
the orthogonal layers.
-/
namespace K3Flags.Johnson
open Finset
noncomputable section
variable {n r j : ℕ}

abbrev E (n r : ℕ) := EuclideanSpace ℝ (Slice n r)

def gen (r : ℕ) (s : Finset (Fin n)) : E n r := WithLp.toLp 2 (mon r s)

def space (n r j : ℕ) : Submodule ℝ (E n r) :=
  Submodule.span ℝ {x | ∃ s : Finset (Fin n), s.card ≤ j ∧ gen r s = x}

lemma gen_mem (s : Finset (Fin n)) (hs : s.card ≤ j) : gen r s ∈ space n r j :=
  Submodule.subset_span ⟨s, hs, rfl⟩

lemma space_mono {i : ℕ} (h : i ≤ j) : space n r i ≤ space n r j := by
  apply Submodule.span_mono
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s, hs.trans h, rfl⟩

lemma mem_space_rank (x : E n r) : x ∈ space n r r := by
  classical
  have he : ∑ B : Slice n r, x B • gen r B.val = x := by
    apply PiLp.ext
    intro A
    have hi (B : Slice n r) : B.val ⊆ A.val ↔ B = A :=
      ⟨fun h ↦ Subtype.ext (eq_of_subset_of_card_le h (by simp)), fun h ↦ h ▸ Subset.rfl⟩
    simp [WithLp.ofLp_sum, Finset.sum_apply, gen, mon, hi, mul_ite]
  rw [← he]
  exact (space n r r).sum_mem fun B _ ↦ (space n r r).smul_mem _ (gen_mem _ (by simp))

private def kernel (A B : Slice n r) : ℝ :=
  if Disjoint A.val B.val then ((n-r).choose r : ℝ)⁻¹ else 0

private lemma K_eq_sum (f : Slice n r → ℝ) (A : Slice n r) :
    K f A = ∑ B, kernel A B * f B := by
  rw [K, div_eq_inv_mul, mul_sum]
  apply sum_congr rfl
  intro B _
  by_cases h : Disjoint A.val B.val <;> simp [kernel, h]

/-- The disjoint-neighbor averaging map on the Euclidean space of slice functions. -/
def op (n r : ℕ) : E n r →ₗ[ℝ] E n r where
  toFun x := WithLp.toLp 2 (K x.ofLp)
  map_add' x y := by
    apply PiLp.ext
    intro A
    change K (fun B ↦ x B + y B) A = K x.ofLp A + K y.ofLp A
    simp only [K_eq_sum, mul_add, sum_add_distrib]
  map_smul' a x := by
    apply PiLp.ext
    intro A
    change K (fun B ↦ a * x B) A = a * K x.ofLp A
    simp only [K_eq_sum, mul_left_comm (kernel A _) a, mul_sum]

lemma op_symmetric : (op n r).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, Real.inner_apply]
  change (∑ A, K x.ofLp A * y A) = ∑ A, x A * K y.ofLp A
  simp only [K_eq_sum, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  by_cases h : Disjoint A.val B.val <;> simp [kernel, h, disjoint_comm (a := B.val), mul_left_comm, mul_assoc]

/-- The eigenvalue on exact degree `j`. -/
def eigen (n r j : ℕ) : ℝ := ratio (n-r) r j * (-1)^j

lemma op_gen (s : Finset (Fin n)) (hs : s.card ≤ r) : op n r (gen r s) =
    ratio (n-r) r s.card • ∑ u ∈ s.powerset, (-1:ℝ)^u.card • gen r u := by
  apply PiLp.ext
  intro A
  change K (mon r s) A = _
  rw [K_mon _ hs]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, gen,
    inclusion_exclusion]
  split <;> simp

lemma op_mem (hj : j ≤ r) {x : E n r} (hx : x ∈ space n r j) : op n r x ∈ space n r j := by
  suffices space n r j ≤ (space n r j).comap (op n r) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  change op n r (gen r s) ∈ space n r j
  rw [op_gen _ (hs.trans hj)]
  apply (space n r j).smul_mem
  apply (space n r j).sum_mem
  intro u hu
  exact (space n r j).smul_mem _ (gen_mem _ ((card_le_card (mem_powerset.mp hu)).trans hs))

lemma op_mod_lower (hj : j+1 ≤ r) {x : E n r} (hx : x ∈ space n r (j+1)) :
    op n r x - eigen n r (j+1) • x ∈ space n r j := by
  classical
  let d := op n r - eigen n r (j+1) • (LinearMap.id : E n r →ₗ[ℝ] E n r)
  suffices space n r (j+1) ≤ (space n r j).comap d from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  change op n r (gen r s) - eigen n r (j+1) • gen r s ∈ space n r j
  by_cases h : s.card ≤ j
  · exact (space n r j).sub_mem (op_mem (by omega) (gen_mem _ h))
      ((space n r j).smul_mem _ (gen_mem _ h))
  · have he : s.card = j+1 := by omega
    rw [op_gen _ (hs.trans hj), ← sum_erase_add s.powerset _ (mem_powerset.mpr (Subset.rfl : s ⊆ s)),
      smul_add, smul_smul, he, eigen, add_sub_cancel_right]
    apply (space n r j).smul_mem
    apply (space n r j).sum_mem
    intro u hu
    obtain ⟨hne, hsub⟩ := mem_erase.mp hu
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub, hne⟩)
    exact (space n r j).smul_mem _ (gen_mem _ (by omega))

lemma op_on_layer (hj : j+1 ≤ r) {x : E n r} (hx : x ∈ space n r (j+1))
    (ho : x ∈ (space n r j)ᗮ) : op n r x = eigen n r (j+1) • x := by
  have hm := op_mod_lower hj hx
  have hz : op n r x - eigen n r (j+1) • x ∈ (space n r j)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    rw [inner_sub_right, inner_smul_right, ← op_symmetric y x,
      Submodule.inner_right_of_mem_orthogonal (op_mem (by omega) hy) ho,
      Submodule.inner_right_of_mem_orthogonal hy ho, mul_zero, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hm hz))

end
end K3Flags.Johnson
