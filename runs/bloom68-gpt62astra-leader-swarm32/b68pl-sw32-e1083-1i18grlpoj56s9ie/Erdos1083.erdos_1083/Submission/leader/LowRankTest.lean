import Submission.LowLineEdges

/-! # From independent affine polynomial sections to low-multiplicity edges -/

namespace Erdos1083.LowLineEdges

/-- A hereditary family of independent degree-bounded tests on indexed real affine lines
bounds the number of ordered low-multiplicity edges. No condition on the labels or directions
is needed beyond independence of the displayed restrictions. -/
theorem low_edges_bound_of_affine_rank {α : Type*} (L : Finset α) (base dir : α → Fin 3 → ℝ)
    {m D r K : ℕ} (hm : 0 < m)
    (hrank : ∀ E ⊆ L, ∃ f : Fin m × E → MvPolynomial (Fin 3) ℂ,
      (∀ j, (f j).totalDegree ≤ D) ∧ LinearIndependent ℂ (fun j => fun e : E =>
        MvPolynomial.aeval (fun i => Polynomial.C (base e.val i : ℂ) +
          Polynomial.X * Polynomial.C (dir e.val i : ℂ)) (f j)))
    (hK : (D + 1) * (D * r + 1) ≤ m * K) :
    (lowEdges L (fun z t => base z + t • dir z) r).card ≤ 2 * K * L.card := by
  classical
  let V := MvPolynomial.restrictTotalDegree (Fin 3) ℂ D
  let P (z : α) (i : Fin 3) : Polynomial ℂ :=
    Polynomial.C (base z i : ℂ) + Polynomial.X * Polynomial.C (dir z i : ℂ)
  let l (z : α) : V →ₗ[ℂ] Polynomial ℂ :=
    (MvPolynomial.aeval (R := ℂ) (P z)).toLinearMap.domRestrict V
  let value (x : Fin 3 → ℝ) (f : V) : ℂ := MvPolynomial.aeval (fun i => (x i : ℂ)) f.val
  refine low_edges_bound L _ l value hm ?_ ?_ ?_ hK
  · intro z _ f
    have hd := (MvPolynomial.mem_restrictTotalDegree (Fin 3) D f.val).mp f.property
    have hP (i : Fin 3) : (P z i).natDegree ≤ 1 := by
      dsimp only [P]
      rw [Polynomial.natDegree_C_add]
      exact (Polynomial.natDegree_mul_C_le ..).trans Polynomial.natDegree_X_le
    change (MvPolynomial.aeval (P z) f.val).natDegree ≤ D
    simpa only [mul_one] using MvPolynomial.aeval_natDegree_le f.val hd (P z) hP
  · intro z _ t f
    change Polynomial.aeval (t : ℂ) (MvPolynomial.aeval (P z) f.val) =
      MvPolynomial.aeval (fun i => ((base z + t • dir z) i : ℂ)) f.val
    rw [MvPolynomial.comp_aeval_apply]
    simp only [P, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
  · intro E hE
    obtain ⟨f, hd, hli⟩ := hrank E hE
    let v (j : Fin m × E) : V :=
      ⟨f j, (MvPolynomial.mem_restrictTotalDegree (Fin 3) D _).mpr (hd j)⟩
    let J := RankForcing.joint l E
    have h : LinearIndependent ℂ (fun j => J.rangeRestrict (v j)) :=
      LinearIndependent.of_comp J.range.subtype hli
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using h.fintype_card_le_finrank

end Erdos1083.LowLineEdges
