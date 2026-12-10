import Submission.LowerAlgebra

/-! The finite atlas for ordered, distinct edge inputs. A chart chooses one
separating ground-field direction. Its square interpolation system eliminates
one whole block of coefficients for each output of the graph function. -/

namespace E571.Lower
set_option maxHeartbeats 1200000
open MvPolynomial Matrix

abbrev CoeffIndex (A K : Type) (l : ℕ) := A × K × Fin l

noncomputable def block {F : Type} [CommSemiring F] {l : ℕ} (c : Fin l → F) (u : F) : F :=
  ∑ j : Fin l, u ^ (j : ℕ) * c j

noncomputable def value {K A F : Type} [Field K] [Fintype K] [CommRing F] [Algebra K F]
    {l m : ℕ} (c : CoeffIndex A K l → F) (a : A) (z : Fin m → F) : F :=
  ∑ k : K, block (fun j => c (a,k,j)) (project k z)

private theorem eval_adjugate {K S F : Type} [Field K] [CommRing S] [Field F] [Algebra K S]
    [Algebra K F] {l : ℕ} (f : S →ₐ[K] F) (M : Matrix (Fin l) (Fin l) S) (b : Fin l → S)
    (c : Fin l → F) (h : f.mapMatrix M *ᵥ c = f ∘ b) (j : Fin l) :
    f ((M.adjugate *ᵥ b) j) = c j * f M.det := by
  calc
    _ = (f.mapMatrix M.adjugate *ᵥ (f ∘ b)) j := f.toRingHom.map_mulVec _ _ _
    _ = _ := by rw [f.map_adjugate, ← h, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
          f.map_det]; simp [mul_comm]

private theorem fixed_chart {K I A Y : Type} [Field K] [Fintype K]
    [Fintype I] [Fintype A] [Fintype Y] {l m : ℕ}
    (dim : Fintype.card I + Fintype.card A * ((Fintype.card K - 1) * l) <
      Fintype.card Y + Fintype.card A * (Fintype.card K * l))
    (k : K) (z : Fin l → Fin m → I) (head : Fin l → A → I) (recV : Y → I) :
    ∃ P : MvPolynomial (Y ⊕ CoeffIndex A K l) K, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (x : I → F) (c : CoeffIndex A K l → F),
        Function.Injective (fun i => project k (x ∘ z i)) →
        (∀ i a, x (head i a) = value c a (x ∘ z i)) →
        aeval (Sum.elim (x ∘ recV) c) P = 0 := by
  classical
  let D := I ⊕ A × {v : K // v ≠ k} × Fin l
  let S := MvPolynomial D K
  let zv (i : Fin l) (j : Fin m) : S := X (.inl (z i j))
  let cv (a : A) (v : {v : K // v ≠ k}) (j : Fin l) : S := X (.inr (a,v,j))
  let M := Matrix.vandermonde (fun i => project k (zv i))
  let b (a : A) (i : Fin l) : S := X (.inl (head i a)) -
    ∑ v : {v : K // v ≠ k}, block (cv a v) (project v.val (zv i))
  let N : Y ⊕ CoeffIndex A K l → S := Sum.elim (fun y => X (.inl (recV y)) * M.det)
    (fun ⟨a,v,j⟩ => if h : v = k then (M.adjugate *ᵥ b a) j else cv a ⟨v,h⟩ j * M.det)
  have hcard : Fintype.card {v : K // v ≠ k} = Fintype.card K - 1 := by
    rw [Fintype.card_subtype_compl (· = k), Fintype.card_subtype_eq]
  have hD : Fintype.card D < Fintype.card (Y ⊕ CoeffIndex A K l) := by simpa [D, CoeffIndex, hcard] using dim
  obtain ⟨P, hP, h⟩ := rational_relation hD M.det N
  refine ⟨P, hP, ?_⟩
  intro F _ _ x c hinj hc
  let par : D → F := Sum.elim x (fun ⟨a,v,j⟩ => c (a,v.val,j))
  let ev : S →ₐ[K] F := aeval par
  have hev (j : D) : ev (X j) = par j := aeval_X _ _
  have hz (i j) : ev (zv i j) = x (z i j) := hev _
  have hcv (a v j) : ev (cv a v j) = c (a,v.val,j) := hev _
  have hM : ev.mapMatrix M = Matrix.vandermonde (fun i => project k (x ∘ z i)) := by
    ext i j
    change ev (project k (zv i) ^ (j : ℕ)) = project k (x ∘ z i) ^ (j : ℕ)
    simp only [map_pow, map_project, hz, Function.comp_def]
  have hd : ev M.det ≠ 0 := by rw [ev.map_det, hM]; exact det_vandermonde_ne_zero_iff.mpr hinj
  have hb (a) : ev.mapMatrix M *ᵥ (fun j => c (a,k,j)) = ev ∘ b a := by
    funext i
    rw [hM]
    change block (fun j => c (a,k,j)) (project k (x ∘ z i)) = ev (b a i)
    simp only [b, map_sub, hev, par, Sum.elim_inl, map_sum, block, map_mul, map_pow,
      map_project, hz, hcv]
    rw [eq_sub_iff_add_eq, hc, value, Fintype.sum_eq_add_sum_subtype_ne _ k]
    rfl
  refine h F par (Sum.elim (x ∘ recV) c) hd ?_
  intro u
  change Sum.elim (x ∘ recV) c u * ev M.det = ev (N u)
  rcases u with y | ⟨a,v,j⟩
  · simp only [N, Sum.elim_inl, map_mul, hev, par, Function.comp_apply]
  · by_cases hv : v = k
    · subst v
      simp only [N, Sum.elim_inr]
      exact (eval_adjugate ev M (b a) _ (hb a) j).symm
    · simp only [N, Sum.elim_inr, dif_neg hv, map_mul, hcv]

/-- One relation works for all coordinate lookups (so also for every orientation
of the template in the bipartite host) and every separating direction. -/
theorem incidence_relation {K I A Y : Type} [Field K] [Fintype K]
    [Fintype I] [Fintype A] [Fintype Y] {l m : ℕ}
    (big : l*l*m < Fintype.card K)
    (dim : Fintype.card I + Fintype.card A * ((Fintype.card K - 1) * l) <
      Fintype.card Y + Fintype.card A * (Fintype.card K * l)) :
    ∃ P : MvPolynomial (Y ⊕ CoeffIndex A K l) K, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (x : I → F) (c : CoeffIndex A K l → F)
        (z : Fin l → Fin m → I) (head : Fin l → A → I) (recV : Y → I),
        Function.Injective (fun i => x ∘ z i) →
        (∀ i a, x (head i a) = value c a (x ∘ z i)) →
        aeval (Sum.elim (x ∘ recV) c) P = 0 := by
  classical
  let Ch := K × (Fin l → Fin m → I) × (Fin l → A → I) × (Y → I)
  have hch (u : Ch) := fixed_chart dim u.1 u.2.1 u.2.2.1 u.2.2.2
  choose P hP h using hch
  refine ⟨∏ u, P u, Finset.prod_ne_zero_iff.mpr (fun u _ => hP u), ?_⟩
  intro F _ _ x c z head recV hz hc
  obtain ⟨k, hk⟩ := exists_separating big (fun i => x ∘ z i) hz
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ((k,z,head,recV) : Ch)) (h _ F x c hk hc)

end E571.Lower
