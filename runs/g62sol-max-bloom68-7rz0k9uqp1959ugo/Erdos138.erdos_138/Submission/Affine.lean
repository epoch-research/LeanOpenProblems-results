import Submission.Radix

/-! A finite bound on the nonnegative sign patterns of affine forms. -/

namespace Erdos138Construction

set_option autoImplicit false

private def trueIndices {h : ℕ} (v : Fin h → Bool) : Finset (Fin h) :=
  Finset.univ.filter (fun j => v j = true)

@[simp] private theorem mem_trueIndices {h : ℕ} {v : Fin h → Bool} {j : Fin h} :
    j ∈ trueIndices v ↔ v j = true := by
  simp [trueIndices]

private theorem trueIndices_injective {h : ℕ} : Function.Injective (@trueIndices h) := by
  intro v w heq
  funext j
  have hj : v j = true ↔ w j = true := by
    rw [← mem_trueIndices, ← mem_trueIndices, heq]
  cases hv : v j <;> cases hw : w j <;> simp_all

/-- A shattered set of tests gives linearly independent augmented coefficient vectors. -/
private theorem shattered_affine_card {α : Type} {h d : ℕ}
    (S : Finset α) (a : Fin h → Fin d → ℝ) (b : Fin h → ℝ) (x : α → Fin d → ℝ)
    (s : Finset (Fin h))
    (hs : (S.image (fun u => trueIndices (affineCode a b (x u)))).Shatters s) :
    s.card ≤ d + 1 := by
  classical
  let v (j : s) : Fin (d + 1) → ℝ := Fin.cons (b j) (a j)
  -- A negative coefficient would force the evaluated relation to have a positive sum.
  have noNeg (c : s → ℝ) (hc : (∑ j, c j • v j) = 0) (j₀ : s) : 0 ≤ c j₀ := by
    by_contra! hj₀
    let t : Finset (Fin h) := s.filter (fun j => ∀ hj : j ∈ s, 0 < c ⟨j, hj⟩)
    obtain ⟨z, hz, hst⟩ := hs (t := t) (Finset.filter_subset _ _)
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    let f : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ).flip (Fin.cons 1 (x u))
    have heval (j : s) : f (v j) = b j + ∑ i, a j i * x u i := by
      simp [f, v, dotProduct, Fin.sum_univ_succ]
    have hsign (j : s) : 0 ≤ f (v j) ↔ 0 < c j := by
      have hmem : j.val ∈ trueIndices (affineCode a b (x u)) ↔ j.val ∈ t := by
        rw [← hst, Finset.mem_inter]
        exact ⟨fun hj => ⟨j.property, hj⟩, And.right⟩
      simpa [affineCode, t, j.property, heval j] using hmem
    have hneg (j : s) (hj : c j < 0) : f (v j) < 0 :=
      lt_of_not_ge ((hsign j).not.mpr (not_lt_of_ge hj.le))
    have hsum : (∑ j, c j * f (v j)) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg f hc
    have hpos : 0 < ∑ j, c j * f (v j) := by
      refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
      · rcases lt_trichotomy (c j) 0 with hn | hz | hp
        · exact mul_nonneg_of_nonpos_of_nonpos hn.le (hneg j hn).le
        · simp [hz]
        · exact mul_nonneg hp.le ((hsign j).mpr hp)
      · exact mul_pos_of_neg_of_neg hj₀ (hneg j₀ hj₀)
    exact (ne_of_gt hpos) hsum
  have hind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    -- Apply the same argument to the negated relation to force every coefficient to be zero.
    have hc' : (∑ i, (-c i) • v i) = 0 := by
      simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
    exact le_antisymm (nonpos_of_neg_nonneg (noNeg (fun i => -c i) hc' j)) (noNeg c hc j)
  simpa only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] using
    hind.fintype_card_le_finrank

private theorem choose_prefix_le (h n : ℕ) :
    (∑ k ∈ Finset.Iic n, h.choose k) ≤ (h + 1) ^ n := by
  rw [← Nat.range_succ_eq_Iic, add_pow]
  simp only [one_pow, mul_one, Nat.cast_id]
  refine Finset.sum_le_sum fun k hk => ?_
  exact (Nat.choose_le_pow h k).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))

/-- The number of distinct finite affine sign patterns is at most `(h + 1)^(2*d + 2)`. -/
theorem affineCounting : AffineCounting := by
  classical
  intro α h d _ S a b x
  let F := S.image (fun u => trueIndices (affineCode a b (x u)))
  have hvc : F.vcDim ≤ d + 1 :=
    Finset.sup_le_iff.mpr fun s hs => shattered_affine_card S a b x s (Finset.mem_shatterer.mp hs)
  calc
    _ = F.card := by
      have hF : (S.image (fun u => affineCode a b (x u))).image trueIndices = F :=
        Finset.image_image
      rw [← hF, Finset.card_image_of_injective _ trueIndices_injective]
    _ ≤ F.shatterer.card := Finset.card_le_card_shatterer F
    _ ≤ ∑ k ∈ Finset.Iic F.vcDim, h.choose k := by
      simpa only [Fintype.card_fin] using Finset.card_shatterer_le_sum_vcDim (𝒜 := F)
    _ ≤ (h + 1) ^ F.vcDim := choose_prefix_le h _
    _ ≤ (h + 1) ^ (2 * d + 2) := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by omega)

end Erdos138Construction
