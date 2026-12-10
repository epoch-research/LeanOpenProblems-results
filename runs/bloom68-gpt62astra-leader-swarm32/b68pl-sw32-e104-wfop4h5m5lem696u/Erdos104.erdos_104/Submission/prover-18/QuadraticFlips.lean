import Mathlib

/-! Canonical quadratic involutions extend independently to an actual
biquadratic compositum, on which they have exactly the base as joint fixed
field. No algebraicity of the full ambient field is needed. -/
namespace Erdos104.QuadraticFlips
noncomputable section
open IntermediateField Module
open scoped IntermediateField

variable {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]

section Unary
variable (k L) [Algebra.IsQuadraticExtension k L]

private theorem unique_nonid : ∃! f : Gal(L/k), f ≠ 1 :=
  (Nat.card_eq_two_iff' 1).mp ((IsGalois.card_aut_eq_finrank k L).trans
    (Algebra.IsQuadraticExtension.finrank_eq_two k L))

def flip : Gal(L/k) := (unique_nonid k L).choose

theorem flip_ne_one : flip k L ≠ 1 := (unique_nonid k L).choose_spec.1

theorem cases_flip (f : Gal(L/k)) : f=1 ∨ f=flip k L := by
  by_cases h : f=1
  · exact Or.inl h
  · exact Or.inr ((unique_nonid k L).choose_spec.2 f h)

theorem flip_sq : flip k L*flip k L=1 := by
  rcases cases_flip k L (flip k L*flip k L) with h|h
  · exact h
  · exact False.elim <| flip_ne_one k L <| mul_right_cancel (h.trans (one_mul _).symm)

theorem flip_fixed (x : L) : flip k L x=x ↔ x ∈ Set.range (algebraMap k L) := by
  rw [← mem_bot,IsGalois.mem_bot_iff_fixed]
  refine ⟨fun h f => ?_,fun h=>h _⟩
  rcases cases_flip k L f with rfl|rfl
  · rfl
  · exact h
end Unary

variable (A B : IntermediateField k L)
abbrev SupField := ↥(A ⊔ B)
abbrev inl : A →ₐ[k] SupField A B := inclusion le_sup_left
abbrev inr : B →ₐ[k] SupField A B := inclusion le_sup_right

structure Independent [Algebra.IsQuadraticExtension k A] [Algebra.IsQuadraticExtension k B] where
  s : Gal((SupField A B)/k)
  t : Gal((SupField A B)/k)
  left  : ∀x:A,s (inl A B x) = inl A B (flip k A x)
  left' : ∀y:B,s (inr A B y) = inr A B y
  right : ∀x:A,t (inl A B x) = inl A B x
  right' : ∀y:B,t (inr A B y) = inr A B (flip k B y)
  s_sq : s*s=1
  t_sq : t*t=1
  comm : s*t=t*s
  fixed : ∀u:SupField A B,s u=u → t u=u → u ∈ Set.range (algebraMap k _)

theorem independent_fields [Algebra.IsQuadraticExtension k A] [Algebra.IsQuadraticExtension k B]
    (hne : A≠B) : A.LinearDisjoint B := by
  apply LinearDisjoint.of_inf_eq_bot
  have hA := Algebra.IsQuadraticExtension.finrank_eq_two k A
  have hB := Algebra.IsQuadraticExtension.finrank_eq_two k B
  have hw := finrank_dvd_of_le_right (show A⊓B ≤ A from inf_le_left)
  rw [hA] at hw
  rcases (Nat.dvd_prime Nat.prime_two).mp hw with h|h
  · exact finrank_eq_one_iff.mp h
  · exact (hne <| (eq_of_le_of_finrank_eq (show A⊓B ≤ A from inf_le_left) (h.trans hA.symm)).symm.trans
      (eq_of_le_of_finrank_eq inf_le_right (h.trans hB.symm))).elim

/-- Two actual independent actions, not merely the existence of conjugate
points somewhere in an algebraic closure. The nontrivial flip on each label
is chosen solely from its own quadratic field. -/
theorem exists_independent [Algebra.IsQuadraticExtension k A] [Algebra.IsQuadraticExtension k B]
    (hne : A≠B) : Nonempty (Independent A B) := by
  classical
  let C : IntermediateField k L := A ⊔ B
  have hAC : A≤C := le_sup_left
  have hBC : B≤C := le_sup_right
  let _ : Algebra A C := (inl A B).toAlgebra
  let _ : Algebra B C := (inr A B).toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq fun x => rfl
  have : IsScalarTower k B C := .of_algebraMap_eq fun x => rfl
  let G := Gal(C/k)
  let m : Gal(C/k) →* (Gal(A/k)×Gal(B/k)) := (AlgEquiv.restrictNormalHom A).prod
    (AlgEquiv.restrictNormalHom B)
  have lres (f:Gal(C/k)) (x:A) : f (inl A B x)=inl A B ((m f).1 x) :=
    (f.restrictNormal_commutes A x).symm
  have rres (f:Gal(C/k)) (y:B) : f (inr A B y)=inr A B ((m f).2 y) :=
    (f.restrictNormal_commutes B y).symm
  have hsup : restrict hAC ⊔ restrict hBC = ⊤ := by
    rw [← lift_inj,lift_sup,lift_restrict,lift_restrict,lift_top]
  have hinj : Function.Injective m := by
    apply (injective_iff_map_eq_one _).mpr
    intro f hf
    rw [← Subgroup.mem_bot,← fixingSubgroup_top,←hsup,fixingSubgroup_sup]
    refine ⟨(mem_fixingSubgroup_iff _ _).mpr fun x hx => ?_,
      (mem_fixingSubgroup_iff _ _).mpr fun y hy => ?_⟩
    · have h := lres f ⟨x.1,(mem_restrict _ _).mp hx⟩
      rwa [hf] at h
    · have h := rres f ⟨y.1,(mem_restrict _ _).mp hy⟩
      rwa [hf] at h
  have : IsGalois k C := ⟨⟩
  have hsur : Function.Surjective m :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj,by
       rw [Nat.card_prod,IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,
           IsGalois.card_aut_eq_finrank]
       exact (independent_fields A B hne).finrank_sup⟩).2
  obtain ⟨s,hs⟩ := hsur (flip k A,1)
  obtain ⟨t,ht⟩ := hsur (1,flip k B)
  refine ⟨s,t,(fun x => (lres s x).trans (by rw [hs])),
    (fun y => (rres s y).trans (by rw [hs];rfl)),
    (fun x => (lres t x).trans (by rw [ht];rfl)),
    (fun y => (rres t y).trans (by rw [ht])),hinj ?_,hinj ?_,hinj ?_,?_⟩
  · ext <;> simp [hs,flip_sq]
  · ext <;> simp [ht,flip_sq]
  · simp [hs,ht]
  · intro x hsx htx
    apply IntermediateField.mem_bot.mp <| (IsGalois.mem_bot_iff_fixed _).mpr ?_
    intro f
    rcases cases_flip k A (m f).1 with h|h <;> rcases cases_flip k B (m f).2 with g|g
    · rw [show f=1 from hinj <| (Prod.ext h g).trans m.map_one.symm];rfl
    · rw [show f=t from hinj <| (Prod.ext h g).trans ht.symm];exact htx
    · rw [show f=s from hinj <| (Prod.ext h g).trans hs.symm];exact hsx
    · have eq : m (s*t) = (flip k A,flip k B) := by simp [hs,ht]
      rw [show f=s*t from hinj <| (Prod.ext h g).trans eq.symm,AlgEquiv.mul_apply,htx,hsx]

end
end Erdos104.QuadraticFlips
