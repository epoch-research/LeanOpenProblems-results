import Mathlib
/-! Paired circumcircles. -/
namespace Erdos104.TwinPacket
open MvPolynomial
private theorem box_finrank_le (k : Type*) [Field k] (H : ℕ) :
    Module.finrank k (restrictDegree (Fin 2) k H) ≤ (H + 1) ^ 2 := by
  let B : Set (Fin 2 →₀ ℕ) := {m | ∀ i, m i ≤ H}
  let code (m : B) (i : Fin 2) : Fin (H + 1) := ⟨m.val i, Nat.lt_succ_of_le (m.property i)⟩
  have hinj : Function.Injective code := fun a b h =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  calc
    Module.finrank k (restrictDegree (Fin 2) k H) = Nat.card B :=
      Module.finrank_eq_nat_card_basis (basisRestrictSupport k B)
    _ ≤ Nat.card (Fin 2 → Fin (H + 1)) := Nat.card_le_card_of_injective code hinj
    _ = (H + 1) ^ 2 := by simp
theorem exists_tester {I k : Type*} [Field k] (s : Finset I) (x : I → Fin 2 → k) (H : ℕ) :
    ∃ t : Finset I, t ⊆ s ∧ t.card ≤ (H + 1) ^ 2 ∧
      ∀ p : MvPolynomial (Fin 2) k, p.totalDegree ≤ H →
        (∀ i ∈ t, eval (x i) p = 0) → ∀ i ∈ s, eval (x i) p = 0 := by
  classical
  let V := restrictDegree (Fin 2) k H
  let v (i : I) : Module.Dual k V := (MvPolynomial.aeval (x i)).toLinearMap.domRestrict V
  obtain ⟨b, hbs, -, hspan, hind⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty k v) (Set.empty_subset (s : Set I))
  obtain ⟨t, rfl⟩ := (s.finite_toSet.subset hbs).exists_finset_coe
  refine ⟨t, hbs, ?_, ?_⟩
  · calc
      t.card ≤ Module.finrank k (Module.Dual k V) := by
        rw [← Fintype.card_coe t]
        exact LinearIndependent.fintype_card_le_finrank (b := fun j : t => v j) hind
      _ = Module.finrank k V := Subspace.dual_finrank_eq
      _ ≤ (H + 1) ^ 2 := box_finrank_le k H
  · intro p hp ht i hi
    let q : V := ⟨p, restrictTotalDegree_le_restrictDegree _ _ _
      ((mem_restrictTotalDegree _ _ _).2 hp)⟩
    have hker : Submodule.span k (v '' (t : Set I)) ≤ LinearMap.ker (Module.Dual.eval k V q) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact ht j hj
    exact hker (hspan (Set.mem_image_of_mem v hi))
end Erdos104.TwinPacket
