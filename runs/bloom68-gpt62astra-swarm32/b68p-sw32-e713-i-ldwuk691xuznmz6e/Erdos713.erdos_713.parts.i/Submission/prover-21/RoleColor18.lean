import FormalConjecturesUtil

/-! Random palettes for arbitrary configurations of distinct labels, by finite counting. -/
namespace Erdos713.RoleColor
noncomputable section
open Function Finset Fintype
open scoped Classical

/-- `T` is a list of templates (with arbitrary finite multiplicity via the index type `A`);
each template has a list `p i` of distinct vertices requiring particular colors. -/
theorem role_color {I V C A : Type*} [Fintype I] [Fintype V] [Fintype C] [Nonempty C]
    (T : Finset A) (p : A → I → V) (col : A → I → C) (hi : ∀ t ∈ T, Injective (p t)) :
    ∃ φ : V → C, T.card ≤ (Fintype.card C)^(Fintype.card I) *
      (T.filter (fun t => ∀ i, φ (p t i) = col t i)).card := by
  let ok (φ : V → C) (t : A) := ∀ i, φ (p t i) = col t i
  let S (t : A) := univ.filter (ok · t)
  let U (φ : V → C) := T.filter (ok φ)
  let K := Fintype.card C ^ Fintype.card I
  have bound (t : A) (ht : t ∈ T) : Fintype.card (V → C) ≤ K*(S t).card := by
    let f (φ : V → C) : (I → C) × (S t) :=
      (φ ∘ p t, ⟨extend (p t) (col t) φ, mem_filter.mpr ⟨mem_univ _, fun i => (hi t ht).extend_apply _ _ i⟩⟩)
    have inj : Injective f := by
      intro φ₁ φ₂ h
      funext v
      by_cases hv : ∃ i, p t i = v
      · obtain ⟨i,rfl⟩ := hv; exact congrFun (congrArg Prod.fst h) i
      · have hh := congrFun (congrArg (fun e : (I → C) × (S t) => e.2.val) h) v
        simpa [f,extend_apply',hv] using hh
    simpa [Fintype.card_fun (α:=I),K] using Fintype.card_le_of_injective f inj
  obtain ⟨φ,_,hmax⟩ := exists_max_image (univ : Finset (V→C)) (fun φ => (U φ).card) univ_nonempty
  have hu : ∑ t ∈ T, (S t).card = ∑ ψ, (U ψ).card := by
    simp only [S,U,card_filter]
    apply sum_comm
  refine ⟨φ, Nat.le_of_mul_le_mul_right (c:=Fintype.card (V→C)) ?_ Fintype.card_pos⟩
  calc
    _ = ∑ _t ∈ T, Fintype.card (V→C) := by simp
    _ ≤ ∑ t ∈ T, K*(S t).card := sum_le_sum bound
    _ = K*∑ ψ, (U ψ).card := by rw [← mul_sum,hu]
    _ ≤ K * ∑ _ψ : V→C, (U φ).card := by exact Nat.mul_le_mul_left _ (sum_le_sum (fun ψ _ => hmax ψ (mem_univ ψ)))
    _ = _ := by simp; ring

end
end Erdos713.RoleColor
#print axioms Erdos713.RoleColor.role_color
