import Submission.Plane

/-! # Transcendence ranks of vectors in subspaces defined over a subfield -/

namespace Erdos1083
open Module

variable {K I J : Type} [Field K] {F : Subfield K} {x : I → K} {A C : Plane I K}

/- Coordinatewise action of a linear map over the subfield. -/

private theorem map_sum_over (f : K →ₗ[F] K) (s : Finset J) (t : J → K) (v : J → I → K)
    (hv : ∀ j ∈ s, Over F (v j)) :
    f ∘ (∑ j ∈ s, t j • v j) = ∑ j ∈ s, f (t j) • v j := by
  funext i
  rw [Function.comp_apply, Finset.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  change f (t j * v j i) = f (t j) * v j i
  rw [mul_comm (t j), mul_comm (f (t j))]
  exact map_smul f (⟨v j i, hv j hj i⟩ : F) (t j)

private theorem map_mem_of_def (f : K →ₗ[F] K) (hc : DefOver F C) (hx : x ∈ C) :
    f ∘ x ∈ C := by
  unfold DefOver at hc
  obtain ⟨t, s, hs, -, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.mp (hc.ge hx)
  rw [map_sum_over f s t (fun y ↦ y) (fun _ hy ↦ (hs hy).2)]
  exact C.sum_mem fun _ hy ↦ C.smul_mem _ (hs hy).1

variable [Fintype J]

theorem Chart.mk_mem (p : Chart A J) (t : J → K) : (∑ j, t j • p.vec j) ∈ A :=
  A.sum_mem fun j _ ↦ A.smul_mem _ (p.mem j)

open scoped Classical in
theorem Chart.mk_piv (p : Chart A J) (t : J → K) : (∑ j, t j • p.vec j) ∘ p.piv = t := by
  funext i
  simp [Finset.sum_apply, p.coeff, mul_ite]

/-- Every assignment of new coefficients extends to an `F`-linear map on `K`.
Applying it coordinatewise preserves `C` and reaches every vector of `A`. -/
theorem Chart.linear_eq (p : Chart A J) (ha : ∀ j, Over F (p.vec j))
    {t : J → K} (ht : AlgebraicIndependent F t) (hc : DefOver F C)
    (hx : (∑ j, t j • p.vec j) ∈ C) : A ≤ C := by
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination F t).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ht.linearIndependent)
  intro y hy
  let f := (Finsupp.linearCombination F (y ∘ p.piv)).comp g
  have hf (j : J) : f (t j) = y (p.piv j) := by
    have hj := LinearMap.congr_fun hg (Finsupp.single j 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at hj
    simp only [f, LinearMap.comp_apply, hj, Finsupp.linearCombination_single, one_smul,
      Function.comp_apply]
  have h := map_mem_of_def f hc hx
  rw [map_sum_over f _ t p.vec (fun j _ ↦ ha j)] at h
  simp_rw [hf] at h
  rwa [p.reconstruct y hy] at h

private theorem generates_of_sum {v : J → I → K} {t : J → K} (hv : ∀ j, Over F (v j))
    (ht : ∑ j, t j • v j = x) (i : I) : x i ∈ adj F (vals t) := by
  rw [← ht, Finset.sum_apply]
  exact (adj F (vals t)).sum_mem fun j _ ↦
    (adj F _).mul_mem (adj_mem t j) (le_adj F _ (hv j i))

theorem Chart.generates (p : Chart A J) (ha : ∀ j, Over F (p.vec j)) (hx : x ∈ A)
    (i : I) : x i ∈ adj F (vals (x ∘ p.piv)) :=
  generates_of_sum ha (p.reconstruct x hx) i

variable [Fintype I]

private theorem rk_le_of_sum {v : J → I → K} {t : J → K} (hv : ∀ j, Over F (v j))
    (ht : ∑ j, t j • v j = x) : rk F (vals x) ≤ rk F (vals t) := by
  apply rk_le_adj
  intro y hy
  obtain ⟨i, rfl⟩ := (mem_vals x y).mp hy
  exact generates_of_sum hv ht i

theorem Chart.rk_eq (p : Chart A J) (ha : ∀ j, Over F (p.vec j)) (hx : x ∈ A) :
    rk F (vals x) = rk F (vals (x ∘ p.piv)) := by
  refine le_antisymm (rk_le_of_sum ha (p.reconstruct x hx)) (rk_mono ?_)
  intro y hy
  obtain ⟨j, rfl⟩ := (mem_vals _ _).mp hy
  exact (mem_vals _ _).mpr ⟨p.piv j, rfl⟩

/- Extract a basis from the defining set, with no assumption on the pivot indices. -/
private theorem exists_over_coords (ha : DefOver F A) :
    ∃ (T : Type) (_ : Fintype T) (v : T → I → K), Fintype.card T = finrank K A ∧
      (∀ j, Over F (v j)) ∧ ∀ y ∈ A, ∃ t : T → K, ∑ j, t j • v j = y := by
  obtain ⟨s, hs, he, hi⟩ := exists_linearIndependent K {y | y ∈ A ∧ Over F y}
  have := hi.finite
  let := Fintype.ofFinite s
  have hspan : Submodule.span K (Set.range (Subtype.val : s → I → K)) = A := by
    rw [Subtype.range_coe, he]
    exact ha
  refine ⟨s, inferInstance, Subtype.val, ?_, fun j ↦ (hs j.2).2, ?_⟩
  · rw [← hspan, finrank_span_eq_card hi]
  · exact fun _ hy ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hspan.ge hy)

/-- A vector in an `F`-defined plane has transcendence rank at most its dimension. -/
theorem rank_vec (ha : DefOver F A) (hx : x ∈ A) : rk F (vals x) ≤ finrank K A := by
  obtain ⟨T, _, v, hd, hv, h⟩ := exists_over_coords ha
  obtain ⟨t, ht⟩ := h x hx
  exact (rk_le_of_sum hv ht).trans ((rk_vals_le F t).trans_eq hd)

omit [Fintype I] in
open MvPolynomial in
/-- A quadratic relation on algebraically independent coefficients specializes
along every assignment of those coefficients in `K`. -/
private theorem quad_specialize {B : LinearMap.BilinForm K (I → K)} {v : J → I → K}
    {t : J → K} (hb : BOver F B) (hv : ∀ j, Over F (v j)) (ht : AlgebraicIndependent F t)
    (hq : B (∑ j, t j • v j) (∑ j, t j • v j) = 0) (u : J → K) :
    B (∑ j, u j • v j) (∑ j, u j • v j) = 0 := by
  let c : J → J → F := fun i j ↦ ⟨B (v i) (v j), hb _ _ (hv i) (hv j)⟩
  let P : MvPolynomial J F := ∑ i, X i * ∑ j, X j * MvPolynomial.C (c i j)
  have eval (a : J → K) : aeval a P = B (∑ i, a i • v i) (∑ j, a j • v j) := by
    rw [B.sum_left]
    simp_rw [LinearMap.BilinForm.smul_left]
    simp only [P, map_sum, map_mul, aeval_X, aeval_C, map_smul, smul_eq_mul]
    rfl
  have hp : P = 0 := (algebraicIndependent_iff_injective_aeval.mp ht) (by rw [eval, hq, map_zero])
  rw [← eval, hp, map_zero]

/-- A nontrivial symmetric quadratic constraint on the plane lowers the rank. -/
theorem rank_quad [CharZero K] {B : LinearMap.BilinForm K (I → K)} (ha : DefOver F A)
    (hb : BOver F B) (hs : B.IsSymm) (hx : x ∈ A) (hq : B x x = 0) (hn : ¬IsoPlane B A) :
    rk F (vals x) < finrank K A := by
  apply lt_of_not_ge
  intro hr
  obtain ⟨T, _, v, hd, hv, h⟩ := exists_over_coords ha
  obtain ⟨t, htx⟩ := h x hx
  have ht : AlgebraicIndependent F t := rk_vals_eq.mp <|
    (rk_vals_le F t).antisymm (hd.le.trans (hr.trans (rk_le_of_sum hv htx)))
  rw [← htx] at hq
  have diag (y : I → K) (hy : y ∈ A) : B y y = 0 := by
    obtain ⟨u, rfl⟩ := h _ hy
    exact quad_specialize hb hv ht hq u
  apply hn
  intro y hy z hz
  rw [hs.polarization, diag _ (A.add_mem hy hz), diag _ hy, diag _ hz]
  simp

end Erdos1083
