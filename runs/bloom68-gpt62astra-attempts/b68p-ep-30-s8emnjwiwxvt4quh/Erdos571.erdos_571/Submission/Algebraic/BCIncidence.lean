import Submission.Algebraic.BCMatrix
import Submission.Algebraic.BCUniform

/-! # Polynomial pivot charts for an incidence matrix with many right-hand sides -/

namespace BC
open MvPolynomial Matrix Finset
open scoped Matrix

noncomputable section

variable {E H M A V : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype M]

/-- Split the columns into pivots `E` and free coordinates `H`. -/
def reconstruct {R : Type} [CommRing R] (split : E ⊕ H ≃ M) (B : Matrix E M R)
    (free : H → R) (level inv : R) (m : M) : R :=
  Sum.elim (solvePivot inv (B.submatrix id (split ∘ Sum.inl))
    (fun e ↦ level - ∑ h, B e (split (.inr h)) * free h)) free (split.symm m)

omit [Fintype M] in
/-- Reconstruction uses only polynomial operations in its arguments. -/
theorem reconstruct_map {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (split : E ⊕ H ≃ M) (B : Matrix E M R) (free : H → R) (l u : R) (m : M) :
    g (reconstruct split B free l u m) =
      reconstruct split (B.map g) (g ∘ free) (g l) (g u) m := by
  unfold reconstruct
  cases split.symm m with
  | inr h => rfl
  | inl e =>
    simp only [Sum.elim_inl, solvePivot_map]
    have hy : (g ∘ (fun e ↦ l - ∑ h, B e (split (.inr h)) * free h)) =
        (fun e ↦ g l - ∑ h, (B.map g) e (split (.inr h)) * (g ∘ free) h) := by
      funext j; simp
    rw [hy]; rfl

/-- On a nonsingular pivot block, the reconstructed vector is the original
coefficient vector from the level-set equations. -/
theorem reconstruct_spec {K : Type} [Field K] (split : E ⊕ H ≃ M) (B : Matrix E M K)
    (c : M → K) (l : K) (hc : ∀ e, (B *ᵥ c) e = l)
    (hn : (B.submatrix id (split ∘ Sum.inl)).det ≠ 0) (m : M) :
    reconstruct split B (fun h ↦ c (split (.inr h))) l
      (B.submatrix id (split ∘ Sum.inl)).det⁻¹ m = c m := by
  classical
  let B' := B.submatrix id (split ∘ Sum.inl)
  let c' := c ∘ split ∘ Sum.inl
  have hsum (e : E) : (B' *ᵥ c') e + ∑ h : H, B e (split (.inr h)) * c (split (.inr h)) = l := by
    calc
      _ = ∑ j : E ⊕ H, B e (split j) * c (split j) := (Fintype.sum_sum_type _).symm
      _ = ∑ m, B e m * c m := split.sum_comp (fun m ↦ B e m * c m)
      _ = l := hc e
  have hy : (fun e ↦ l - ∑ h : H, B e (split (.inr h)) * c (split (.inr h))) = B' *ᵥ c' := by
    funext e
    exact sub_eq_iff_eq_add.mpr (hsum e).symm
  obtain ⟨i,rfl⟩ := split.surjective m
  cases i with
  | inr h => simp [reconstruct]
  | inl j =>
    simp only [reconstruct, Equiv.symm_apply_apply, Sum.elim_inl, hy]
    exact congrFun (solvePivot_spec B' c' hn) j

/-- We count one inverse determinant, *not* one per equation, and do not
impose any equations on the input variables to the polynomial image. -/
abbrev ChartInput (V A H : Type) := V ⊕ ((A × H) ⊕ (A ⊕ Unit))

def chart {s : ℕ} (split : E ⊕ H ≃ M) (B : Matrix E M (MvPolynomial V ℤ))
    (marks : Fin s → MvPolynomial V ℤ) : (A × M) ⊕ Fin s → MvPolynomial (ChartInput V A H) ℤ :=
  Sum.elim (fun am ↦ reconstruct split (B.map (rename (R := ℤ) Sum.inl))
    (fun h ↦ X (.inr (.inl (am.1, h)))) (X (.inr (.inr (.inl am.1))))
    (X (.inr (.inr (.inr ())))) am.2) (fun i ↦ rename Sum.inl (marks i))

def chartPoint {K : Type} (split : E ⊕ H ≃ M) (v : V → K)
    (c : A × M → K) (l : A → K) (u : K) : ChartInput V A H → K :=
  Sum.elim v (Sum.elim (fun ah ↦ c (ah.1, split (.inr ah.2))) (Sum.elim l (fun _ ↦ u)))

/-- Every actual solution on this pivot chart has its coefficients and marked
coordinates in the specialized integral polynomial image. -/
theorem chart_covers {s : ℕ} {K : Type} [Field K] (split : E ⊕ H ≃ M)
    (B : Matrix E M (MvPolynomial V ℤ)) (marks : Fin s → MvPolynomial V ℤ)
    (v : V → K) (c : A × M → K) (l : A → K)
    (hc : ∀ a e, ((fun e m ↦ aeval v (B e m)) *ᵥ (fun m ↦ c (a,m))) e = l a)
    (hn : (Matrix.submatrix (B.map (aeval v)) id (split ∘ Sum.inl)).det ≠ 0) :
    ∃ x : ChartInput V A H → K, ∀ o, aeval x (chart split B marks o) =
      Sum.elim c (fun i ↦ aeval v (marks i)) o := by
  let Bv : Matrix E M K := fun e m ↦ aeval v (B e m)
  let u := (Bv.submatrix id (split ∘ Sum.inl)).det⁻¹
  let x := chartPoint split v c l u
  use x
  rintro (⟨a,m⟩|i)
  · simp only [chart, Sum.elim_inl]
    change (aeval x).toRingHom (reconstruct ..) = _
    rw [reconstruct_map]
    apply Eq.trans _ (reconstruct_spec split Bv (fun m ↦ c (a,m)) (l a) (hc a) hn m)
    congr 1
    · ext e m
      simp [Matrix.map_apply, aeval_rename, x, chartPoint, Bv, Function.comp_def]
    · funext h; simp [x, chartPoint]
    · simp [x, chartPoint]
    · simp [x, chartPoint, u]
  · simp [chart, aeval_rename, x, chartPoint, Function.comp_def]

end
end BC
