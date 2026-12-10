import Submission.Proof.RectangleIncidenceFreeze
import Submission.Proof.RectangleIncidenceRank

/-! # The four-corner multiplicative identity descends to the old base

Use a single algebraic specialization fixing the whole first corner field. We
do not use real branch continuation, nor assume a no-web theorem over an
enlarged field of constants. The factors themselves may be non-rational. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Set Filter IntermediateField Germs
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

omit [Field L] in
private theorem range_two (a b : L) : range ![a,b] = {a,b} := by
  ext c; constructor
  · rintro ⟨j,rfl⟩; fin_cases j <;> simp
  · rintro (rfl | hc); exact ⟨0,rfl⟩; exact ⟨1,(mem_singleton_iff.mp hc).symm⟩

/-- Rank-one slope table, with algebraicity at each *own* input pair, implies
separability at the first corner over the **original** field. -/
theorem rectangle_factor [IsAlgClosed L] [Infinite k] {x y : Fin 2 → L} {r : Fin 2 → Fin 2 → L}
    (hi : AlgebraicIndependent k (inputs x y)) (hr : ∀ i j, r i j ∈ acl k {x i,y j})
    (h0 : r 0 0 ≠ 0) (h1 : r 1 1 ≠ 0) (eq : r 0 0*r 1 1 = r 0 1*r 1 0) :
    ∃ u v : L, u ∈ acl k {x 0} ∧ v ∈ acl k {y 0} ∧ u ≠ 0 ∧ v ≠ 0 ∧ r 0 0 = u*v := by
  let E := acl k {x 0,y 0}
  have hi' : AlgebraicIndependent (adjoin k (range ![x 0,y 0])) ![x 1,y 1] :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [range_two] at hi'
  have hv : AlgebraicIndependent E ![x 1,y 1] := hi'.algebraicClosure
  obtain ⟨I,U,g,hfix,move⟩ := freeze E hv
  have hg (c : k) : g (algebraMap k L c) = fixed U L (algebraMap k L c) := hfix _ (E.algebraMap_mem _)
  let A := acl k {x 0}
  let B := acl k {y 0}
  have : IsAlgClosed A := (algebraicClosure.isAlgClosure k⟮x 0⟯ L).isAlgClosed
  have : IsAlgClosed B := (algebraicClosure.isAlgClosure k⟮y 0⟯ L).isAlgClosed
  let fits (F : IntermediateField k L) (a : L) := ∃ v : I → F, g a = seq U L (fun t ↦ (v t : L))
  have mo (F : IntermediateField k L) (j : Fin 2) : fits F (![x 1,y 1] j) := by
    obtain ⟨v,hv⟩ := move j
    exact ⟨fun t ↦ algebraMap k F (v t),hv⟩
  have old (F : IntermediateField k L) {a : L} (ha : a ∈ F) (he : a ∈ E) : fits F a :=
    ⟨fun _ ↦ ⟨a,ha⟩,hfix _ he⟩
  have ax : fits A (x 0) := old A (subset_acl _ (by simp)) (subset_acl _ (by simp))
  have by₀ : fits B (y 0) := old B (subset_acl _ (by simp)) (subset_acl _ (by simp))
  have carry (F : IntermediateField k L) [IsAlgClosed F] (i j : Fin 2)
      (ha : fits F (x i)) (hb : fits F (y j)) : fits F (r i j) :=
    freeze_lands U g hg F (s := {x i,y j}) (by simpa [fits] using And.intro ha hb) (hr i j)
  obtain ⟨a,ha⟩ := carry A 0 1 ax (mo A 1)
  obtain ⟨b,hb⟩ := carry B 1 0 (mo B 0) by₀
  obtain ⟨c,hc⟩ := carry A 1 1 (mo A 0) (mo A 1)
  have hh : r 0 0 = r 0 1 / r 1 1 * r 1 0 := by field_simp; exact eq
  have hcommon := congrArg g hh
  rw [hfix _ (hr 0 0),map_mul,map_div₀,ha,hb,hc] at hcommon
  obtain ⟨i,he⟩ := (Germ.coe_eq.mp hcommon).exists
  change r 0 0 = (a i : L) / (c i : L) * (b i : L) at he
  have n := mul_ne_zero_iff.mp (he ▸ h0)
  exact ⟨_,_,A.div_mem (a i).2 (c i).2,(b i).2,n.1,n.2,he⟩

end
end Audit104.RectangleIncidence
