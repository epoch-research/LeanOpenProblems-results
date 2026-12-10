import Mathlib

/-! # The diagonal zero-count used by the sign bound
On a system `Xᵢ^m = qᵢ(X)`, `totalDegree qᵢ < m`, restrictions of the
box monomials span all functions on every finite set of distinct solutions.
This elementary substitute for affine Bézout also works for singular roots.
-/
namespace PacketBlock
noncomputable section
open MvPolynomial Finset Submodule
open scoped Classical
abbrev Pol (v : Type*) := MvPolynomial v ℝ
abbrev Pt (v : Type*) := v → ℝ

variable {v I : Type*} [Fintype v] [Fintype I]

/-- Separated real points admit polynomial Kronecker deltas. -/
theorem delta_poly (z : I → Pt v) (hz : Function.Injective z) (a : I) :
    ∃ p : Pol v, ∀ b, eval (z b) p = if a = b then 1 else 0 := by
  have h (j : I) (hj : j ≠ a) : ∃ k, z a k ≠ z j k := by
    by_contra! he; exact hj (hz (funext he)).symm
  let k (j : I) (hj : j ≠ a) := (h j hj).choose
  let f (j : I) : Pol v := if hj : j ≠ a then
    C ((z a (k j hj) - z j (k j hj))⁻¹) * (X (k j hj) - C (z j (k j hj))) else 1
  refine ⟨∏ j, f j, fun b => ?_⟩
  rw [map_prod]; split_ifs with he
  · subst b; apply prod_eq_one; intro j _
    by_cases hj : j ≠ a
    · simp [f,hj,sub_ne_zero.mpr (h j hj).choose_spec,k]
    · simp [f,not_not.mp hj]
  · apply prod_eq_zero (mem_univ b); simp [f,Ne.symm he]

/-- The number of *distinct* solutions, in finite-indexed-family form. -/
theorem diagonal_count {m : ℕ} (q : v → Pol v) (hd : ∀ i, (q i).totalDegree < m)
    (z : I → Pt v) (hz : Function.Injective z) (he : ∀ j i, z j i ^ m = eval (z j) (q i)) :
    Fintype.card I ≤ m ^ Fintype.card v := by
  let ev : Pol v →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun j => (aeval (z j)).toLinearMap
  have app (p : Pol v) (j : I) : ev p j = eval (z j) p := rfl
  let g (b : v → Fin m) := ev (monomial (Finsupp.equivFunOnFinite.symm (fun i => (b i).val)) 1)
  let S := span ℝ (Set.range g)
  have red (n : ℕ) (p : Pol v) (hp : p.totalDegree ≤ n) : ev p ∈ S := by
    induction n using Nat.strong_induction_on generalizing p with
    | h n ih =>
      rw [p.as_sum,map_sum]
      apply S.sum_mem; intro e henn
      have hdeg := (le_totalDegree henn).trans hp
      by_cases hb : ∀ i, e i < m
      · let b (i : v) : Fin m := ⟨e i,hb i⟩
        have H : g b ∈ S := subset_span ⟨b,rfl⟩
        have H' := S.smul_mem (coeff e p) H
        have hh : Finsupp.equivFunOnFinite.symm (fun i => (b i).val) = e := Finsupp.ext fun _ => rfl
        simpa [g,hh,← map_smul,smul_monomial] using H'
      · push Not at hb
        obtain ⟨i,hi⟩ := hb
        let b := e - Finsupp.single i m
        have hle : Finsupp.single i m ≤ e := Finsupp.single_le_iff.mpr hi
        have hbe : b + Finsupp.single i m = e := tsub_add_cancel_of_le hle
        have hsum : b.sum (fun _ k => k) + m = e.sum (fun _ k => k) := by
          rw [← hbe,Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)]
        let u : Pol v := monomial b (coeff e p)
        have hu : u.totalDegree ≤ b.sum (fun _ k => k) := totalDegree_monomial_le ..
        have hd' := totalDegree_mul u (q i)
        have hn := hd i
        have hlt : (u*q i).totalDegree < n := by omega
        have hid : ev (monomial e (coeff e p)) = ev (u*q i) := by
          have hm : monomial e (coeff e p) = u * X i ^ m := by simp [u,X_pow_eq_monomial,monomial_mul,hbe]
          funext j; simp only [hm,app,map_mul,map_pow,eval_X,he]
        rw [hid]; exact ih _ hlt _ le_rfl
  have hs : S = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ I).span_eq]
    apply span_le.mpr; rintro _ ⟨a,rfl⟩
    obtain ⟨p,hp⟩ := delta_poly z hz a
    have H : ev p = (Pi.basisFun ℝ I) a := by
      funext b; by_cases hab : a = b <;> simp [app,hp,Pi.basisFun_apply,hab,eq_comm]
    rw [← H]; exact red _ p le_rfl
  simpa [Module.finrank_pi,Fintype.card_fun] using finrank_le_of_span_eq_top (v := g) hs

end
end PacketBlock
