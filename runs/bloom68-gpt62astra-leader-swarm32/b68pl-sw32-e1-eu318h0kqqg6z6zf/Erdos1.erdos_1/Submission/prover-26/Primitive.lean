import FormalConjecturesUtil

/-! # Primitive perturbations of rectangular integer matrices -/

namespace Erdos1Construction

open Matrix Module

private theorem exists_basis_normal_pair {d : ℕ}
    (f : (Fin d → ℤ) →ₗ[ℤ] (Fin (d+1) → ℤ)) (hf : Function.Injective f) :
    ∃ (c : Basis (Fin d) ℤ (Fin d → ℤ))
      (b : Basis (Fin (d+1)) ℤ (Fin (d+1) → ℤ)) (a : Fin d → ℤ),
      ∀ i, f (c i) = a i • b i.castSucc := by
  classical
  let e := LinearEquiv.ofInjective f hf
  obtain ⟨n,s⟩ := f.range.smithNormalForm (Pi.basisFun ℤ (Fin (d+1)))
  have hn : n = d := by
    simpa using Fintype.card_congr ((s.bN.map e.symm).indexEquiv (Pi.basisFun ℤ _))
  subst n
  have hk : ∃ k, k ∉ Set.range s.f := by
    by_contra! h
    have hsur : Function.Surjective s.f := h
    simpa using Fintype.card_le_of_surjective _ hsur
  obtain ⟨k,hk⟩ := hk
  let p : Fin (d+1) ≃ Fin (d+1) := Equiv.ofBijective (Fin.snoc (s.f : _ → _) k)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Fin.snoc_injective_iff.mpr ⟨s.f.injective, hk⟩, rfl⟩)
  refine ⟨s.bN.map e.symm, s.bM.reindex p.symm, s.a, fun i => ?_⟩
  simp only [Basis.map_apply, Basis.reindex_apply, Equiv.symm_symm]
  have hfi : p i.castSucc = s.f i := by
    change Fin.snoc (α := fun _ => Fin (d+1)) (s.f : Fin d → Fin (d+1)) k i.castSucc = s.f i
    simp
  rw [hfi, ← s.snf]
  exact (congrArg Subtype.val (e.apply_symm_apply (s.bN i)))

/-- A fixed integral perturbation makes every dilation of a full-column-rank
integer matrix (with one spare row) split injective over the integers. -/
theorem exists_primitive_perturbation {d : ℕ} (A : Matrix (Fin (d+1)) (Fin d) ℤ)
    (hA : Function.Injective A.mulVec) :
    ∃ E : Matrix (Fin (d+1)) (Fin d) ℤ, ∀ t : ℤ,
      ∃ R : Matrix (Fin d) (Fin (d+1)) ℤ, R * (t • A + E) = 1 := by
  classical
  let f := Matrix.toLin' A
  obtain ⟨c,b,a,ha⟩ := exists_basis_normal_pair f hA
  let g := c.constr ℤ (fun i => b i.succ)
  refine ⟨LinearMap.toMatrix' g, fun t => ?_⟩
  let v : Fin (d+1) → (Fin d → ℤ) := Fin.induction 0 (fun i w => c i - (t * a i) • w)
  let r := b.constr ℤ v
  have hi : r ∘ₗ (t • f + g) = LinearMap.id := by
    apply c.ext
    intro i
    change r (t • f (c i) + g (c i)) = c i
    have hgi : g (c i) = b i.succ := c.constr_basis ..
    have hrj (j) : r (b j) = v j := b.constr_basis ..
    rw [ha, hgi, map_add, map_smul, map_smul, hrj, hrj, smul_smul]
    have hvi : v i.succ = c i - (t * a i) • v i.castSucc := by simp only [v, Fin.induction_succ]
    rw [hvi]
    abel
  refine ⟨LinearMap.toMatrix' r, ?_⟩
  simpa [f, LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hi

end Erdos1Construction
